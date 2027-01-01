import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 19

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-+-+-+ of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub1014654 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : s 9 + q = (s 1 + 1 * K))
    (hs1014651 : s 1 - q = (s 9 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014645 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - m1 hs1014644; omega)
  have l1014646 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014644; omega) (by clear * - hs1014644; omega)
  have w1014649 := Wc (s 1 - q) (s 1) (by ring)
  have w1014650 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l1014652 := L9 (-1) (s 1 - q) (by clear * - hs1014651; omega) (by clear * - m9 hlast hs1014644; omega)
  have l1014653 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1014651; omega) (by clear * - hs1014644; omega)
  have A1014655 := loc2t (s 8 + q)
  have w1014656 := Wc (s 8) (s 8 + q) (by ring)
  have w1014657 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1014658 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 9 + 0 * K)) ∨ s 8 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014655 (by clear * - hq1 hq2; omega) (by clear * - m8 hs1014651; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1014656 hR; omega); (next => clear * - j9 p9 g9 w1014656 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1014655
  rcases hs1014658 with hs1014658 | hs1014658 | hs1014658
  ·
    have l1014659 := L8 (0) (s 8 + q) (by clear * - hs1014658; omega) (by clear * - hs1014658; omega)
    have l1014660 := L8 (0) (s 8 + q - 1) (by clear * - hs1014658; omega) (by clear * - hs1014658; omega)
    have A1014661 := loc2t (s 1 + q)
    have w1014662 := Wc (s 1) (s 1 + q) (by ring)
    have w1014663 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1014664 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 hs1014644 hs1014658; omega
    clear A1014661
    have l1014665 := L8 (0) (s 1 + q) (by clear * - hs1014664; omega) (by clear * - hs1014664; omega)
    have l1014666 := L8 (0) (s 1 + q - 1) (by clear * - hs1014664; omega) (by clear * - hs1014664; omega)
    have A1014667 := loc2t (s 2 + q)
    have w1014668 := Wc (s 2) (s 2 + q) (by ring)
    have w1014669 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1014670 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1014658 hs1014664; omega
    clear A1014667
    have l1014671 := L8 (0) (s 2 + q) (by clear * - hs1014670; omega) (by clear * - hs1014670; omega)
    have l1014672 := L8 (0) (s 2 + q - 1) (by clear * - hs1014670; omega) (by clear * - hs1014670; omega)
    have A1014673 := loc2t (s 3 + q)
    have w1014674 := Wc (s 3) (s 3 + q) (by ring)
    have w1014675 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1014676 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 hs1014644 hs1014658; omega
    clear A1014673
    have l1014677 := L8 (0) (s 3 + q) (by clear * - hs1014676; omega) (by clear * - hs1014676; omega)
    have l1014678 := L8 (0) (s 3 + q - 1) (by clear * - hs1014676; omega) (by clear * - hs1014676; omega)
    have A1014679 := loc2t (s 4 + q)
    have w1014680 := Wc (s 4) (s 4 + q) (by ring)
    have w1014681 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1014682 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 hs1014651 hs1014658; omega
    clear A1014679
    have l1014683 := L8 (0) (s 4 + q) (by clear * - hs1014682; omega) (by clear * - hs1014682; omega)
    have l1014684 := L8 (0) (s 4 + q - 1) (by clear * - hs1014682; omega) (by clear * - hs1014682; omega)
    have A1014685 := loc2t (s 5 + q)
    have w1014686 := Wc (s 5) (s 5 + q) (by ring)
    have w1014687 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1014688 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 hs1014644 hs1014658; omega
    clear A1014685
    have l1014689 := L8 (0) (s 5 + q) (by clear * - hs1014688; omega) (by clear * - hs1014688; omega)
    have l1014690 := L8 (0) (s 5 + q - 1) (by clear * - hs1014688; omega) (by clear * - hs1014688; omega)
    rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p9 g6 w1014629 l1014632 w1014643 l1014646 w1014662 l1014665; omega) with h1014691 | h1014691
    ·
      have e0 : v 0 = -2 := by clear * - j0 k6 p9 w1014629 l1014632 w1014643 l1014646 w1014662 l1014665 h1014691; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w1014643 l1014646 w1014662 l1014665; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1014662 l1014665 w1014668 l1014671; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1014668 l1014671 w1014674 l1014677; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1014674 l1014677 w1014680 l1014683; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1014680 l1014683 w1014686 l1014689; omega
      have e6 : v 6 = -2 := by clear * - h1014691; omega
      have e7 : v 7 = 2 := by clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g8 w1014657 l1014660 w1014680 l1014683 w1014686 l1014689 h1014691; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1014657 l1014660; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1014629 l1014632 w1014662 l1014665; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
    ·
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p9 p0 g1 g9 w1014629 l1014632 w1014643 l1014646 w1014662 l1014665; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w1014643 l1014646 w1014662 l1014665; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1014662 l1014665 w1014668 l1014671; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1014668 l1014671 w1014674 l1014677; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1014674 l1014677 w1014680 l1014683; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1014680 l1014683 w1014686 l1014689; omega
      have e6 : v 6 = -1 := by clear * - h1014691; omega
      have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1014657 l1014660 w1014680 l1014683 h1014691; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1014657 l1014660; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1014629 l1014632 w1014662 l1014665; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1014692 := L0 (1) (s 8 + q) (by clear * - hs1014658; omega) (by clear * - m8 hs1014644; omega)
    have l1014693 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1014658; omega) (by clear * - hs1014658; omega)
    have A1014694 := loc2t (s 2 + q)
    have w1014695 := Wc (s 2) (s 2 + q) (by ring)
    have w1014696 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1014697 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014694 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1014630 hs1014658; omega) (by clear * - m2 m3 m4 m5 m6 m7 hs1014658; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p2 p9 g1 g9 w1014628 l1014631 w1014695 w1014696 hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g9 w1014628 l1014631 w1014695 hR; omega)
    clear A1014694
    have l1014698 := L8 (0) (s 2 + q) (by clear * - hs1014697; omega) (by clear * - hs1014697; omega)
    have l1014699 := L8 (0) (s 2 + q - 1) (by clear * - hs1014697; omega) (by clear * - hs1014697; omega)
    have A1014700 := loc2t (s 1 + q)
    have w1014701 := Wc (s 1) (s 1 + q) (by ring)
    have w1014702 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1014703 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by have hR := rT_17_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014700 (by clear * - hA hs1014630 hs1014644 hs1014658 hs1014697; omega) (by clear * - m1 hs1014697; omega); rcases hR with hR | hR; (next => clear * - j0 j1 j3 j4 j5 j6 j7 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w1014657 l1014693 w1014695 w1014696 l1014698 l1014699 w1014702 hR; omega); (next => clear * - hR; omega)
    clear A1014700
    have l1014704 := L8 (0) (s 1 + q) (by clear * - hs1014703; omega) (by clear * - hs1014703; omega)
    have l1014705 := L8 (0) (s 1 + q - 1) (by clear * - hs1014703; omega) (by clear * - hs1014703; omega)
    have A1014706 := loc2u (s 0 - q)
    have w1014707 := Wc (s 0 - q) (s 0) (by ring)
    have w1014708 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1014709 : s 0 - q = (s 8 - 1 * K) := by clear * - hs1014658; omega
    clear A1014706
    have l1014710 := L8 (-1) (s 0 - q) (by clear * - hs1014658; omega) (by clear * - m8 hs1014709; omega)
    have l1014711 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1014709; omega) (by clear * - hs1014658; omega)
    have A1014712 := loc2u (s 3 - q)
    have w1014713 := Wc (s 3 - q) (s 3) (by ring)
    have w1014714 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (have hR := rU_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014712 (by clear * - m2 hs1014630; omega) (by clear * - m3 m4 m5 m6 m7 hs1014703; omega); clear * - j1 j3 p1 p2 p3 g1 g3 w1014695 w1014696 l1014698 l1014699 w1014713 hR; omega)
  ·
    have l1014715 := L0 (1) (s 8 + q) (by clear * - hs1014658; omega) (by clear * - hs1014658; omega)
    have l1014716 := L0 (1) (s 8 + q - 1) (by clear * - hs1014658; omega) (by clear * - hs1014658; omega)
    have A1014717 := loc2t (s 7 + q)
    have w1014718 := Wc (s 7) (s 7 + q) (by ring)
    have w1014719 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1014720 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014717 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 hs1014644; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w1014719 hR; omega); (next => clear * - j7 g7 w1014719 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w1014657 l1014716 w1014718 hR; omega); (next => clear * - j1 j7 p1 p8 p0 g1 g7 w1014629 l1014632 w1014657 l1014716 w1014719 hR; omega); (next => clear * - j1 j7 p1 p8 p0 g1 g7 w1014629 l1014632 w1014657 l1014716 w1014719 hR; omega); (next => clear * - hR; omega)
    clear A1014717
    rcases hs1014720 with hs1014720 | hs1014720
    ·
      have l1014721 := L8 (0) (s 7 + q) (by clear * - hs1014720; omega) (by clear * - hs1014720; omega)
      have l1014722 := L8 (0) (s 7 + q - 1) (by clear * - hs1014720; omega) (by clear * - hs1014720; omega)
      have A1014723 := loc2t (s 1 + q)
      have w1014724 := Wc (s 1) (s 1 + q) (by ring)
      have w1014725 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1014726 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014723 (by clear * - hA m1 m2 m3 m4 m5 m6 hs1014644 hs1014720; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs1014720; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p8 g1 g7 w1014657 l1014716 w1014719 l1014722 w1014724 hR; omega); (next => clear * - j1 j7 p1 p8 g1 g7 w1014657 l1014716 w1014719 l1014722 w1014724 hR; omega)
      clear A1014723
      have l1014727 := L7 (0) (s 1 + q) (by clear * - hs1014726; omega) (by clear * - hs1014726; omega)
      have l1014728 := L7 (0) (s 1 + q - 1) (by clear * - hs1014726; omega) (by clear * - hs1014726; omega)
      have A1014729 := loc2u (s 0 - q)
      have w1014730 := Wc (s 0 - q) (s 0) (by ring)
      have w1014731 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014729 (by clear * - m9 hlast hs1014720; omega) (by clear * - hs1014658; omega); clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g3 g5 g7 w1014657 l1014716 w1014731 hR; omega)
    ·
      have l1014732 := L0 (1) (s 7 + q) (by clear * - hs1014720; omega) (by clear * - hs1014720; omega)
      have l1014733 := L0 (1) (s 7 + q - 1) (by clear * - hs1014720; omega) (by clear * - hs1014720; omega)
      have A1014734 := loc2u (s 0 - q)
      have w1014735 := Wc (s 0 - q) (s 0) (by ring)
      have w1014736 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs1014737 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by have hR := rU_6_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014734 (by clear * - hq1 hs1014630; omega) (by clear * - hs1014720; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 g3 g5 g7 w1014628 l1014631 w1014657 l1014716 w1014736 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1014629 l1014632 w1014735 w1014736 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014735 w1014736 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 k6 p5 p6 p7 p8 g5 g7 w1014657 l1014716 w1014736 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1014629 l1014632 w1014735 w1014736 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1014735 w1014736 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w1014629 l1014632 w1014657 l1014716 w1014736 hR; omega)
      clear A1014734
      rcases hs1014737 with hs1014737 | hs1014737
      ·
        have l1014738 := L4 (-1) (s 0 - q) (by clear * - hs1014737; omega) (by clear * - m4 hs1014737; omega)
        have l1014739 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs1014737; omega) (by clear * - hs1014737; omega)
        have A1014740 := loc2t (s 4 + q)
        have w1014741 := Wc (s 4) (s 4 + q) (by ring)
        have w1014742 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs1014743 : s 4 + q = (s 0 + 1 * K) := by clear * - hs1014737; omega
        clear A1014740
        have l1014744 := L0 (1) (s 4 + q) (by clear * - hs1014737; omega) (by clear * - m4 m5 m6 m7 m8 hs1014644; omega)
        have l1014745 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs1014737; omega) (by clear * - hs1014737; omega)
        have A1014746 := loc2t (s 5 + q)
        have w1014747 := Wc (s 5) (s 5 + q) (by ring)
        have w1014748 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs1014749 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 hs1014651 hs1014737; omega
        clear A1014746
        have l1014750 := L0 (1) (s 5 + q) (by clear * - hs1014749; omega) (by clear * - hs1014749; omega)
        have l1014751 := L0 (1) (s 5 + q - 1) (by clear * - hs1014749; omega) (by clear * - hs1014749; omega)
        have A1014752 := loc2t (s 6 + q)
        have w1014753 := Wc (s 6) (s 6 + q) (by ring)
        have w1014754 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs1014755 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 hs1014644 hs1014737; omega
        clear A1014752
        have l1014756 := L0 (1) (s 6 + q) (by clear * - hs1014755; omega) (by clear * - hs1014755; omega)
        have l1014757 := L0 (1) (s 6 + q - 1) (by clear * - hs1014755; omega) (by clear * - hs1014755; omega)
        have A1014758 := loc2u (s 4 - q)
        have w1014759 := Wc (s 4 - q) (s 4) (by ring)
        have w1014760 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014758 (by clear * - hq1 hs1014743; omega) (by clear * - hA m1 m4 m5 m6 m7 m8 hs1014630 hs1014644 hs1014743; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014736 l1014739 w1014760 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014736 l1014739 w1014760 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1014747 l1014750 w1014759 hR; omega))
      ·
        have l1014761 := L6 (-1) (s 0 - q) (by clear * - hs1014737; omega) (by clear * - hs1014720; omega)
        have l1014762 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1014737; omega) (by clear * - hs1014737; omega)
        have A1014763 := loc2t (s 6 + q)
        have w1014764 := Wc (s 6) (s 6 + q) (by ring)
        have w1014765 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs1014766 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1014737; omega
        clear A1014763
        have l1014767 := L0 (1) (s 6 + q) (by clear * - hs1014737; omega) (by clear * - m6 m7 m8 hs1014644; omega)
        have l1014768 := L9 (0) (s 6 + q - 1) (by clear * - m1 hs1014630 hs1014644 hs1014737; omega) (by clear * - hs1014737; omega)
        have A1014769 := loc2u (s 6 - q)
        have w1014770 := Wc (s 6 - q) (s 6) (by ring)
        have w1014771 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        exfalso; (have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014769 (by clear * - hq1 hs1014737; omega) (by clear * - hA m1 m6 m7 m8 hs1014630 hs1014644 hs1014737; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1014736 l1014762 w1014771 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1014736 l1014762 w1014771 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w1014657 l1014716 w1014770 hR; omega))

theorem sub1014647 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : s 9 + q = (s 1 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014645 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - m1 hs1014644; omega)
  have l1014646 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014644; omega) (by clear * - hs1014644; omega)
  have A1014648 := loc2u (s 1 - q)
  have w1014649 := Wc (s 1 - q) (s 1) (by ring)
  have w1014650 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1014651 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1014644; omega
  clear A1014648
  have l1014652 := L9 (-1) (s 1 - q) (by clear * - hs1014651; omega) (by clear * - m9 hlast hs1014644; omega)
  have l1014653 := L8 (-1) (s 1 - q - 1) (by clear * - m8 hs1014651; omega) (by clear * - hs1014644; omega)
  exact sub1014654 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644 hs1014651

theorem sub1014808 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs1014778 : s 8 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014772 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have l1014773 := L1 (1) (s 9 + q - 1) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have w1014776 := Wc (s 8) (s 8 + q) (by ring)
  have w1014777 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1014806 := L0 (1) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - m0 hs1014778; omega)
  have l1014807 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1014778; omega) (by clear * - hs1014778; omega)
  have A1014809 := loc2t (s 2 + q)
  have w1014810 := Wc (s 2) (s 2 + q) (by ring)
  have w1014811 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1014812 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014809 (by clear * - hA m2 m3 m4 m5 m6 m7 hs1014630 hs1014778; omega) (by clear * - m2 m3 m4 m5 m6 m7 hs1014778; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1014810 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1014810 hR; omega)
  clear A1014809
  have l1014813 := L8 (0) (s 2 + q) (by clear * - hs1014812; omega) (by clear * - hs1014812; omega)
  have l1014814 := L8 (0) (s 2 + q - 1) (by clear * - hs1014812; omega) (by clear * - hs1014812; omega)
  have A1014815 := loc2u (s 0 - q)
  have w1014816 := Wc (s 0 - q) (s 0) (by ring)
  have w1014817 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1014818 : s 0 - q = (s 8 - 1 * K) := by clear * - hs1014778; omega
  clear A1014815
  have l1014819 := L8 (-1) (s 0 - q) (by clear * - hs1014778; omega) (by clear * - m0 hs1014644; omega)
  have l1014820 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1014818; omega) (by clear * - hs1014778; omega)
  have A1014821 := loc2u (s 1 - q)
  have w1014822 := Wc (s 1 - q) (s 1) (by ring)
  have w1014823 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1014824 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - m0 hs1014644 hs1014778; omega
  clear A1014821
  have l1014825 := L8 (-1) (s 1 - q) (by clear * - hs1014824; omega) (by clear * - hs1014644; omega)
  have l1014826 := L8 (-1) (s 1 - q - 1) (by clear * - hs1014824; omega) (by clear * - hs1014644; omega)
  have A1014827 := loc2u (s 4 - q)
  have w1014828 := Wc (s 4 - q) (s 4) (by ring)
  have w1014829 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1014830 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014827 (by clear * - m2 m3 hs1014630; omega) (by clear * - m4 m5 m6 m7 hs1014812; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w1014643 l1014773 w1014810 l1014813 w1014829 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w1014643 l1014773 w1014810 l1014813 w1014829 hR; omega); (next => clear * - hR; omega)
  clear A1014827
  have l1014831 := L1 (0) (s 4 - q) (by clear * - hs1014830; omega) (by clear * - hs1014830; omega)
  have l1014832 := L1 (0) (s 4 - q - 1) (by clear * - hs1014830; omega) (by clear * - hs1014830; omega)
  have A1014833 := loc2t (s 4 + q)
  have w1014834 := Wc (s 4) (s 4 + q) (by ring)
  have w1014835 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1014836 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014833 (by clear * - hA m0 m4 m5 m6 m7 hs1014778 hs1014830; omega) (by clear * - m4 m5 m6 m7 hs1014778; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 g4 g9 w1014643 l1014773 w1014829 l1014832 w1014834 hR; omega); (next => clear * - j4 j9 g4 g9 w1014643 l1014773 w1014829 l1014832 w1014834 hR; omega)
  clear A1014833
  have l1014837 := L8 (0) (s 4 + q) (by clear * - hs1014836; omega) (by clear * - hs1014836; omega)
  have l1014838 := L8 (0) (s 4 + q - 1) (by clear * - hs1014836; omega) (by clear * - hs1014836; omega)
  have A1014839 := loc2t (s 3 + q)
  have w1014840 := Wc (s 3) (s 3 + q) (by ring)
  have w1014841 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1014842 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hA m0 m2 m3 hs1014644 hs1014778 hs1014830 hs1014836; omega
  clear A1014839
  have l1014843 := L8 (0) (s 3 + q) (by clear * - hs1014842; omega) (by clear * - hs1014842; omega)
  have l1014844 := L8 (0) (s 3 + q - 1) (by clear * - hs1014842; omega) (by clear * - hs1014842; omega)
  have A1014845 := loc2u (s 5 - q)
  have w1014846 := Wc (s 5 - q) (s 5) (by ring)
  have w1014847 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have hs1014848 : ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - hA m0 m4 m5 m6 m7 hs1014644 hs1014818 hs1014830 hs1014836; omega
  clear A1014845
  have l1014849 := L1 (0) (s 5 - q) (by clear * - hs1014848; omega) (by clear * - hs1014848; omega)
  have l1014850 := L1 (0) (s 5 - q - 1) (by clear * - hs1014848; omega) (by clear * - hs1014848; omega)
  have A1014851 := loc2t (s 6 + q)
  have w1014852 := Wc (s 6) (s 6 + q) (by ring)
  have w1014853 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1014854 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014851 (by clear * - hA m0 m4 m5 m6 m7 hs1014778 hs1014830; omega) (by clear * - m6 m7 hs1014778; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j9 p6 g6 g9 w1014643 l1014773 w1014846 l1014849 w1014852 hR; omega); (next => clear * - j6 j9 p6 g6 g9 w1014643 l1014773 w1014846 l1014849 w1014852 hR; omega)
  clear A1014851
  have l1014855 := L8 (0) (s 6 + q) (by clear * - hs1014854; omega) (by clear * - hs1014854; omega)
  have l1014856 := L8 (0) (s 6 + q - 1) (by clear * - hs1014854; omega) (by clear * - hs1014854; omega)
  have A1014857 := loc2t (s 5 + q)
  have w1014858 := Wc (s 5) (s 5 + q) (by ring)
  have w1014859 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1014860 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - hA m0 m4 m5 m6 m7 hs1014778 hs1014830 hs1014854; omega
  clear A1014857
  have l1014861 := L8 (0) (s 5 + q) (by clear * - hs1014860; omega) (by clear * - hs1014860; omega)
  have l1014862 := L8 (0) (s 5 + q - 1) (by clear * - hs1014860; omega) (by clear * - hs1014860; omega)
  have A1014863 := loc2t (s 7 + q)
  have w1014864 := Wc (s 7) (s 7 + q) (by ring)
  have w1014865 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1014866 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014863 (by clear * - hA m0 m4 m5 m6 m7 hs1014818 hs1014830; omega) (by clear * - m7 hs1014818; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j9 p6 p7 g6 g9 w1014643 l1014773 w1014846 l1014849 w1014865 hR; omega)
  clear A1014863
  rcases hs1014866 with hs1014866 | hs1014866
  ·
    have l1014867 := L8 (0) (s 7 + q) (by clear * - hs1014866; omega) (by clear * - hs1014866; omega)
    have l1014868 := L8 (0) (s 7 + q - 1) (by clear * - hs1014866; omega) (by clear * - hs1014866; omega)
    have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p9 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014776 l1014806; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w1014643 l1014773 w1014776 l1014806; omega
    have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014810 l1014813; omega
    have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1014643 l1014773 w1014810 l1014813 w1014829 l1014832; omega
    have e4 : v 4 = -1 := by clear * - j4 g4 w1014828 w1014829 l1014831 l1014832; omega
    have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1014828 l1014831 w1014846 l1014849; omega
    have e6 : v 6 = -1 := by clear * - j6 p6 p9 g6 w1014643 l1014773 w1014846 l1014849 w1014852 l1014855; omega
    have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1014852 l1014855 w1014864 l1014867; omega
    have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1014864 l1014867; omega
    have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1014869 := L9 (0) (s 7 + q) (by clear * - hs1014866; omega) (by clear * - m7 hs1014818; omega)
    have l1014870 := L8 (0) (s 7 + q - 1) (by clear * - hA m4 m5 m6 m7 hs1014824 hs1014830; omega) (by clear * - hs1014866; omega)
    have A1014871 := loc2u (s 6 - q)
    have w1014872 := Wc (s 6 - q) (s 6) (by ring)
    have w1014873 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1014874 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by clear * - hA m4 m5 m6 m7 hs1014644 hs1014830 hs1014854; omega
    clear A1014871
    have l1014875 := L1 (0) (s 6 - q) (by clear * - hs1014874; omega) (by clear * - hs1014874; omega)
    have l1014876 := L1 (0) (s 6 - q - 1) (by clear * - hs1014874; omega) (by clear * - hs1014874; omega)
    have A1014877 := loc2u (s 7 - q)
    have w1014878 := Wc (s 7 - q) (s 7) (by ring)
    have w1014879 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs1014880 : ((s 1 + 0 * K) < s 7 - q ∧ s 7 - q < (s 2 + 0 * K)) := by clear * - hA m0 m4 m5 m6 m7 hs1014644 hs1014778 hs1014830 hs1014854; omega
    clear A1014877
    have l1014881 := L1 (0) (s 7 - q) (by clear * - hs1014880; omega) (by clear * - hs1014880; omega)
    have l1014882 := L1 (0) (s 7 - q - 1) (by clear * - hs1014880; omega) (by clear * - hs1014880; omega)
    have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p9 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014776 l1014806; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w1014643 l1014773 w1014776 l1014806; omega
    have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014810 l1014813; omega
    have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1014643 l1014773 w1014810 l1014813 w1014829 l1014832; omega
    have e4 : v 4 = -1 := by clear * - j4 g4 w1014828 w1014829 l1014831 l1014832; omega
    have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1014828 l1014831 w1014846 l1014849; omega
    have e6 : v 6 = -1 := by clear * - j6 p6 p9 g6 w1014643 l1014773 w1014846 l1014849 w1014852 l1014855; omega
    have e7 : v 7 = 1 := by clear * - j7 p7 p9 g7 w1014643 l1014773 w1014852 l1014855 w1014878 l1014881; omega
    have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1014643 l1014773 w1014878 l1014881; omega
    have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11

theorem sub1014948 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs1014778 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    (hs1014889 : s 0 - q = (s 6 - 1 * K))
    (hs1014938 : s 6 + q = (s 0 + 1 * K))
    (hs1014945 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014772 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have l1014773 := L1 (1) (s 9 + q - 1) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have w1014776 := Wc (s 8) (s 8 + q) (by ring)
  have w1014777 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1014883 := L1 (1) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have l1014884 := L1 (1) (s 8 + q - 1) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have w1014887 := Wc (s 0 - q) (s 0) (by ring)
  have w1014888 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1014932 := L6 (-1) (s 0 - q) (by clear * - hs1014889; omega) (by clear * - m6 hs1014889; omega)
  have l1014933 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1014889; omega) (by clear * - hs1014889; omega)
  have w1014936 := Wc (s 6) (s 6 + q) (by ring)
  have w1014937 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1014939 := L0 (1) (s 6 + q) (by clear * - hs1014938; omega) (by clear * - m0 hs1014889; omega)
  have l1014940 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1014938; omega) (by clear * - hs1014889; omega)
  have w1014943 := Wc (s 6 - q) (s 6) (by ring)
  have w1014944 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l1014946 := L1 (0) (s 6 - q) (by clear * - hs1014945; omega) (by clear * - hs1014945; omega)
  have l1014947 := L1 (0) (s 6 - q - 1) (by clear * - hs1014945; omega) (by clear * - hs1014945; omega)
  have A1014949 := loc2t (s 7 + q)
  have w1014950 := Wc (s 7) (s 7 + q) (by ring)
  have w1014951 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1014952 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014949 (by clear * - m6 hs1014889; omega) (by clear * - m7 m8 hs1014644; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 g1 g7 w1014943 l1014946 w1014950 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1014949
  rcases hs1014952 with hs1014952 | hs1014952
  ·
    have l1014953 := L1 (1) (s 7 + q) (by clear * - hs1014952; omega) (by clear * - m7 m8 hs1014644; omega)
    have l1014954 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1014889; omega) (by clear * - hs1014952; omega)
    have A1014955 := loc2u (s 1 - q)
    have w1014956 := Wc (s 1 - q) (s 1) (by ring)
    have w1014957 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014958 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1014952; omega
    clear A1014955
    have l1014959 := L7 (-1) (s 1 - q) (by clear * - hs1014952; omega) (by clear * - hs1014778; omega)
    have l1014960 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1014889; omega) (by clear * - hs1014952; omega)
    have A1014961 := loc2u (s 7 - q)
    have w1014962 := Wc (s 7 - q) (s 7) (by ring)
    have w1014963 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs1014964 : ((s 1 + 0 * K) < s 7 - q ∧ s 7 - q < (s 2 + 0 * K)) := by have hR := rU_24_25 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014961 (by clear * - m6 hs1014945; omega) (by clear * - hA hs1014630 hs1014938 hs1014945 hs1014952; omega); rcases hR with hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1014628 l1014631 w1014943 l1014946 w1014962 hR; omega)
    clear A1014961
    have l1014965 := L1 (0) (s 7 - q) (by clear * - hs1014964; omega) (by clear * - hs1014964; omega)
    have l1014966 := L1 (0) (s 7 - q - 1) (by clear * - hs1014964; omega) (by clear * - hs1014964; omega)
    have A1014967 := loc2t (s 2 + q)
    have w1014968 := Wc (s 2) (s 2 + q) (by ring)
    have w1014969 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1014970 : s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014967 (by clear * - hs1014964; omega) (by clear * - m2 m3 m4 m5 hs1014889; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p7 g1 g7 w1014628 l1014631 w1014943 l1014946 w1014968 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1014968 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1014968 hR; omega)
    clear A1014967
    rcases hs1014970 with hs1014970 | hs1014970
    ·
      have l1014971 := L8 (0) (s 2 + q) (by clear * - hs1014970; omega) (by clear * - m8 hs1014970; omega)
      have l1014972 := L7 (0) (s 2 + q - 1) (by clear * - hs1014964; omega) (by clear * - hs1014970; omega)
      have A1014973 := loc2t (s 4 + q)
      have w1014974 := Wc (s 4) (s 4 + q) (by ring)
      have w1014975 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1014976 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014973 (by clear * - m2 m3 hs1014970; omega) (by clear * - m4 m5 hs1014889; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 p9 g4 g9 w1014974 w1014975 hR; omega); (next => clear * - j5 j9 p5 p6 g5 g9 w1014643 l1014773 w1014944 l1014947 w1014974 hR; omega)
      clear A1014973
      have l1014977 := L8 (0) (s 4 + q) (by clear * - hs1014976; omega) (by clear * - hs1014976; omega)
      have l1014978 := L8 (0) (s 4 + q - 1) (by clear * - hs1014976; omega) (by clear * - hs1014976; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014932 w1014943 l1014946; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014932 w1014943 l1014946; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014968 l1014971; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014968 l1014971 w1014975 l1014978; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1014974 w1014975 l1014977 l1014978; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 p9 g5 w1014643 l1014773 w1014944 l1014947 w1014974 l1014977; omega
      have e6 : v 6 = -1 := by clear * - j6 g6 w1014943 w1014944 l1014946 l1014947; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014943 l1014946; omega
      have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1014979 := L8 (0) (s 2 + q) (by clear * - hs1014970; omega) (by clear * - hs1014970; omega)
      have l1014980 := L8 (0) (s 2 + q - 1) (by clear * - hs1014970; omega) (by clear * - hs1014970; omega)
      have A1014981 := loc2t (s 4 + q)
      have w1014982 := Wc (s 4) (s 4 + q) (by ring)
      have w1014983 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1014984 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014981 (by clear * - m2 m3 hs1014970; omega) (by clear * - m4 m5 hs1014889; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 p9 g4 g9 w1014982 w1014983 hR; omega); (next => clear * - j5 j9 p5 p6 g5 g9 w1014643 l1014773 w1014944 l1014947 w1014982 hR; omega)
      clear A1014981
      have l1014985 := L8 (0) (s 4 + q) (by clear * - hs1014984; omega) (by clear * - hs1014984; omega)
      have l1014986 := L8 (0) (s 4 + q - 1) (by clear * - hs1014984; omega) (by clear * - hs1014984; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014932 w1014943 l1014946; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014932 w1014943 l1014946; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014968 l1014979; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014968 l1014979 w1014983 l1014986; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1014982 w1014983 l1014985 l1014986; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 p9 g5 w1014643 l1014773 w1014944 l1014947 w1014982 l1014985; omega
      have e6 : v 6 = -1 := by clear * - j6 g6 w1014943 w1014944 l1014946 l1014947; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014943 l1014946; omega
      have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1014987 := L1 (1) (s 7 + q) (by clear * - hs1014952; omega) (by clear * - hs1014952; omega)
    have l1014988 := L1 (1) (s 7 + q - 1) (by clear * - hs1014952; omega) (by clear * - hs1014952; omega)
    have A1014989 := loc2u (s 1 - q)
    have w1014990 := Wc (s 1 - q) (s 1) (by ring)
    have w1014991 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1014992 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 hs1014938 hs1014952; omega
    clear A1014989
    have l1014993 := L6 (-1) (s 1 - q) (by clear * - hs1014992; omega) (by clear * - hs1014952; omega)
    have l1014994 := L6 (-1) (s 1 - q - 1) (by clear * - hs1014992; omega) (by clear * - hs1014952; omega)
    have A1014995 := loc2u (s 4 - q)
    have w1014996 := Wc (s 4 - q) (s 4) (by ring)
    have w1014997 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1014998 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) ∨ ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014995 (by clear * - m2 m3 hs1014630; omega) (by clear * - m4 m5 hs1014945; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j4 p1 g1 g4 w1014996 w1014997 hR; omega); (next => clear * - hR; omega)
    clear A1014995
    rcases hs1014998 with hs1014998 | hs1014998
    ·
      have l1014999 := L0 (0) (s 4 - q) (by clear * - hs1014998; omega) (by clear * - hs1014998; omega)
      have l1015000 := L0 (0) (s 4 - q - 1) (by clear * - hs1014998; omega) (by clear * - hs1014998; omega)
      have A1015001 := loc2t (s 1 + q)
      have w1015002 := Wc (s 1) (s 1 + q) (by ring)
      have w1015003 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1015004 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015001 (by clear * - hs1014998; omega) (by clear * - hs1014945; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j4 p1 g1 g4 w1014997 l1015000 w1015002 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p2 p3 p4 g1 g3 w1014888 l1014933 w1014997 l1015000 w1015003 hR; omega)
      clear A1015001
      have l1015005 := L5 (0) (s 1 + q) (by clear * - hs1015004; omega) (by clear * - hs1014945; omega)
      have l1015006 := L4 (0) (s 1 + q - 1) (by clear * - hs1014998; omega) (by clear * - hs1015004; omega)
      have A1015007 := loc2t (s 2 + q)
      have w1015008 := Wc (s 2) (s 2 + q) (by ring)
      have w1015009 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015007 (by clear * - hs1014945; omega) (by clear * - m2 m3 m4 m5 hs1014889; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 p1 p3 p4 g1 g3 w1014943 l1014946 w1014997 l1015000 w1015008 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p8 g1 g3 w1014777 l1014884 w1014997 l1015000 w1015008 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p8 g1 g3 w1014777 l1014884 w1014997 l1015000 w1015008 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w1014643 l1014773 w1014997 l1015000 w1015008 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p9 g1 g3 w1014643 l1014773 w1014997 l1015000 w1015008 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w1014629 l1014632 w1014997 l1015000 w1015008 hR; omega); (next => clear * - j1 j3 p1 p3 p4 p0 g1 g3 w1014629 l1014632 w1014997 l1015000 w1015008 hR; omega))
    ·
      have l1015010 := L1 (0) (s 4 - q) (by clear * - hs1014998; omega) (by clear * - hs1014998; omega)
      have l1015011 := L1 (0) (s 4 - q - 1) (by clear * - hs1014998; omega) (by clear * - hs1014998; omega)
      have A1015012 := loc2t (s 1 + q)
      have w1015013 := Wc (s 1) (s 1 + q) (by ring)
      have w1015014 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1015015 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015012 (by clear * - m0 hs1014630; omega) (by clear * - hs1014998; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p4 g1 g4 w1014996 l1015010 w1015014 hR; omega)
      clear A1015012
      rcases hs1015015 with hs1015015 | hs1015015
      ·
        have l1015016 := L2 (0) (s 1 + q) (by clear * - hs1015015; omega) (by clear * - hs1015015; omega)
        have l1015017 := L2 (0) (s 1 + q - 1) (by clear * - hs1015015; omega) (by clear * - hs1015015; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014932 w1014943 l1014946; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014932 w1014943 l1014946; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015013 l1015016; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014997 l1015011 w1015013 l1015016; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1014996 w1014997 l1015010 l1015011; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014944 l1014947 w1014996 l1015010; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1014943 w1014944 l1014946 l1014947; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014943 l1014946; omega
        have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015018 := L3 (0) (s 1 + q) (by clear * - hs1015015; omega) (by clear * - hs1014998; omega)
        have l1015019 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs1014630; omega) (by clear * - hs1015015; omega)
        have A1015020 := loc2t (s 2 + q)
        have w1015021 := Wc (s 2) (s 2 + q) (by ring)
        have w1015022 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs1015023 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015020 (by clear * - hs1014945; omega) (by clear * - m2 m3 m4 m5 hs1014938; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1014628 l1014631 w1014943 l1014946 w1015021 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1014628 l1014631 w1014943 l1014946 w1015021 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1015021 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1015021 hR; omega)
        clear A1015020
        rcases hs1015023 with hs1015023 | hs1015023 | hs1015023
        ·
          have l1015024 := L6 (0) (s 2 + q) (by clear * - hs1014945; omega) (by clear * - hs1015023; omega)
          have l1015025 := L6 (0) (s 2 + q - 1) (by clear * - hs1014945; omega) (by clear * - hs1015023; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014932 w1014943 l1014946; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014932 w1014943 l1014946; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1014943 l1014946 w1015021 l1015024; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014943 l1014946 w1014997 l1015011 w1015021 l1015024; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1014996 w1014997 l1015010 l1015011; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014944 l1014947 w1014996 l1015010; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1014943 w1014944 l1014946 l1014947; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014943 l1014946; omega
          have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1015026 := L8 (0) (s 2 + q) (by clear * - hs1015023; omega) (by clear * - m8 hs1015023; omega)
          have l1015027 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1015023; omega) (by clear * - hs1015023; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014932 w1014943 l1014946; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014932 w1014943 l1014946; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1015021 l1015026; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1014643 l1014773 w1014997 l1015011 w1015021 l1015026; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1014996 w1014997 l1015010 l1015011; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014944 l1014947 w1014996 l1015010; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1014943 w1014944 l1014946 l1014947; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014943 l1014946; omega
          have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1015028 := L8 (0) (s 2 + q) (by clear * - hs1015023; omega) (by clear * - hs1015023; omega)
          have l1015029 := L8 (0) (s 2 + q - 1) (by clear * - hs1015023; omega) (by clear * - hs1015023; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014932 w1014943 l1014946; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014932 w1014943 l1014946; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1015021 l1015028; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1014643 l1014773 w1014997 l1015011 w1015021 l1015028; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1014996 w1014997 l1015010 l1015011; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014944 l1014947 w1014996 l1015010; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1014943 w1014944 l1014946 l1014947; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014943 l1014946; omega
          have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
          have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11

theorem sub1014941 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs1014778 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    (hs1014889 : s 0 - q = (s 6 - 1 * K))
    (hs1014938 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014772 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have l1014773 := L1 (1) (s 9 + q - 1) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have w1014776 := Wc (s 8) (s 8 + q) (by ring)
  have w1014777 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1014883 := L1 (1) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have l1014884 := L1 (1) (s 8 + q - 1) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have w1014887 := Wc (s 0 - q) (s 0) (by ring)
  have w1014888 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1014932 := L6 (-1) (s 0 - q) (by clear * - hs1014889; omega) (by clear * - m6 hs1014889; omega)
  have l1014933 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1014889; omega) (by clear * - hs1014889; omega)
  have w1014936 := Wc (s 6) (s 6 + q) (by ring)
  have w1014937 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1014939 := L0 (1) (s 6 + q) (by clear * - hs1014938; omega) (by clear * - m0 hs1014889; omega)
  have l1014940 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1014938; omega) (by clear * - hs1014889; omega)
  have A1014942 := loc2u (s 6 - q)
  have w1014943 := Wc (s 6 - q) (s 6) (by ring)
  have w1014944 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have hs1014945 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014942 (by clear * - m2 m3 m4 m5 hs1014630; omega) (by clear * - hA m6 m7 m8 hs1014630 hs1014644 hs1014889; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1014888 l1014933 w1014944 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1014888 l1014933 w1014944 hR; omega); (next => clear * - hR; omega)
  clear A1014942
  have l1014946 := L1 (0) (s 6 - q) (by clear * - hs1014945; omega) (by clear * - hs1014945; omega)
  have l1014947 := L1 (0) (s 6 - q - 1) (by clear * - hs1014945; omega) (by clear * - hs1014945; omega)
  exact sub1014948 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644 hs1014778 hs1014889 hs1014938 hs1014945

theorem sub1014934 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs1014778 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    (hs1014889 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014772 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have l1014773 := L1 (1) (s 9 + q - 1) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have w1014776 := Wc (s 8) (s 8 + q) (by ring)
  have w1014777 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1014883 := L1 (1) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have l1014884 := L1 (1) (s 8 + q - 1) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have w1014887 := Wc (s 0 - q) (s 0) (by ring)
  have w1014888 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1014932 := L6 (-1) (s 0 - q) (by clear * - hs1014889; omega) (by clear * - m6 hs1014889; omega)
  have l1014933 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1014889; omega) (by clear * - hs1014889; omega)
  have A1014935 := loc2t (s 6 + q)
  have w1014936 := Wc (s 6) (s 6 + q) (by ring)
  have w1014937 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1014938 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1014889; omega
  clear A1014935
  have l1014939 := L0 (1) (s 6 + q) (by clear * - hs1014938; omega) (by clear * - m0 hs1014889; omega)
  have l1014940 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1014938; omega) (by clear * - hs1014889; omega)
  exact sub1014941 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644 hs1014778 hs1014889 hs1014938

theorem sub1014885 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    (hs1014778 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014772 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have l1014773 := L1 (1) (s 9 + q - 1) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have w1014776 := Wc (s 8) (s 8 + q) (by ring)
  have w1014777 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1014883 := L1 (1) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have l1014884 := L1 (1) (s 8 + q - 1) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
  have A1014886 := loc2u (s 0 - q)
  have w1014887 := Wc (s 0 - q) (s 0) (by ring)
  have w1014888 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1014889 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by have hR := rU_6_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014886 (by clear * - hq1 hs1014630; omega) (by clear * - m0 hs1014778; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j9 p1 p0 g1 g9 w1014628 l1014631 w1014643 l1014773 w1014888 hR; omega); (next => clear * - j1 j3 p1 p3 g1 g3 w1014629 l1014632 w1014887 w1014888 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014887 w1014888 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1014643 l1014773 w1014887 w1014888 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1014887 w1014888 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1014887 w1014888 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p0 g1 g9 w1014643 l1014773 w1014887 w1014888 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1014887 w1014888 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w1014887 w1014888 hR; omega)
  clear A1014886
  rcases hs1014889 with hs1014889 | hs1014889
  ·
    have l1014890 := L4 (-1) (s 0 - q) (by clear * - hs1014889; omega) (by clear * - m4 hs1014889; omega)
    have l1014891 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs1014889; omega) (by clear * - hs1014889; omega)
    have A1014892 := loc2t (s 4 + q)
    have w1014893 := Wc (s 4) (s 4 + q) (by ring)
    have w1014894 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1014895 : s 4 + q = (s 0 + 1 * K) := by clear * - hs1014889; omega
    clear A1014892
    have l1014896 := L0 (1) (s 4 + q) (by clear * - hs1014889; omega) (by clear * - m0 hs1014889; omega)
    have l1014897 := L9 (0) (s 4 + q - 1) (by clear * - m9 hlast hs1014889; omega) (by clear * - hs1014889; omega)
    have A1014898 := loc2u (s 4 - q)
    have w1014899 := Wc (s 4 - q) (s 4) (by ring)
    have w1014900 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs1014901 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014898 (by clear * - hq1 hs1014889; omega) (by clear * - hA m4 m5 m6 m7 m8 hs1014630 hs1014644 hs1014889; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014888 l1014891 w1014900 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014888 l1014891 w1014900 hR; omega); (next => clear * - hR; omega)
    clear A1014898
    have l1014902 := L1 (0) (s 4 - q) (by clear * - hs1014901; omega) (by clear * - hs1014901; omega)
    have l1014903 := L1 (0) (s 4 - q - 1) (by clear * - hs1014901; omega) (by clear * - hs1014901; omega)
    have A1014904 := loc2t (s 6 + q)
    have w1014905 := Wc (s 6) (s 6 + q) (by ring)
    have w1014906 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1014907 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014904 (by clear * - m4 m5 hs1014895; omega) (by clear * - m6 m7 m8 hs1014644; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j5 p1 p5 p6 g1 g5 w1014899 l1014902 w1014906 hR; omega); (next => clear * - j1 j5 p1 p5 p6 g1 g5 w1014899 l1014902 w1014906 hR; omega); (next => clear * - hR; omega)
    clear A1014904
    have l1014908 := L1 (1) (s 6 + q) (by clear * - hs1014907; omega) (by clear * - hs1014907; omega)
    have l1014909 := L1 (1) (s 6 + q - 1) (by clear * - hs1014907; omega) (by clear * - hs1014907; omega)
    have A1014910 := loc2t (s 1 + q)
    have w1014911 := Wc (s 1) (s 1 + q) (by ring)
    have w1014912 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1014913 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014910 (by clear * - m0 hs1014630; omega) (by clear * - hs1014901; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014888 l1014891 w1014912 hR; omega)
    clear A1014910
    rcases hs1014913 with hs1014913 | hs1014913
    ·
      have l1014914 := L2 (0) (s 1 + q) (by clear * - hs1014913; omega) (by clear * - hs1014913; omega)
      have l1014915 := L2 (0) (s 1 + q - 1) (by clear * - hs1014913; omega) (by clear * - hs1014913; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014890 w1014899 l1014902; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014890 w1014899 l1014902; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1014911 l1014914; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014900 l1014903 w1014911 l1014914; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1014899 w1014900 l1014902 l1014903; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014899 l1014902 w1014906 l1014909; omega
      have e6 : v 6 = -1 := by clear * - j6 g6 w1014905 w1014906 l1014908 l1014909; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014905 l1014908; omega
      have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1014916 := L3 (0) (s 1 + q) (by clear * - hs1014913; omega) (by clear * - hs1014901; omega)
      have l1014917 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs1014913; omega) (by clear * - hs1014913; omega)
      have A1014918 := loc2t (s 2 + q)
      have w1014919 := Wc (s 2) (s 2 + q) (by ring)
      have w1014920 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1014921 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014918 (by clear * - hs1014901; omega) (by clear * - m2 m3 hs1014895; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1014628 l1014631 w1014899 l1014902 w1014919 hR; omega); (next => clear * - j1 j5 p1 p5 g1 g5 w1014628 l1014631 w1014899 l1014902 w1014919 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1014628 l1014631 w1014905 l1014908 w1014919 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1014628 l1014631 w1014905 l1014908 w1014919 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1014919 hR; omega); (next => clear * - j1 j9 p1 g1 g9 w1014628 l1014631 w1014643 l1014773 w1014919 hR; omega)
      clear A1014918
      rcases hs1014921 with hs1014921 | hs1014921 | hs1014921 | hs1014921 | hs1014921
      ·
        have l1014922 := L4 (0) (s 2 + q) (by clear * - hs1014901; omega) (by clear * - hs1014921; omega)
        have l1014923 := L4 (0) (s 2 + q - 1) (by clear * - hs1014901; omega) (by clear * - hs1014921; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014890 w1014899 l1014902; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014890 w1014899 l1014902; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1014899 l1014902 w1014919 l1014922; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014899 w1014900 l1014902 l1014903 w1014919 l1014922; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1014899 w1014900 l1014902 l1014903; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014899 l1014902 w1014906 l1014909; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1014905 w1014906 l1014908 l1014909; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014905 l1014908; omega
        have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1014924 := L6 (0) (s 2 + q) (by clear * - hs1014921; omega) (by clear * - m6 hs1014921; omega)
        have l1014925 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1014921; omega) (by clear * - hs1014921; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014890 w1014899 l1014902; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014890 w1014899 l1014902; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1014905 l1014908 w1014919 l1014924; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014900 l1014903 w1014905 l1014908 w1014919 l1014924; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1014899 w1014900 l1014902 l1014903; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014899 l1014902 w1014906 l1014909; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1014905 w1014906 l1014908 l1014909; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014905 l1014908; omega
        have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1014926 := L6 (0) (s 2 + q) (by clear * - hs1014921; omega) (by clear * - hs1014921; omega)
        have l1014927 := L6 (0) (s 2 + q - 1) (by clear * - hs1014921; omega) (by clear * - hs1014921; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014890 w1014899 l1014902; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014890 w1014899 l1014902; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1014905 l1014908 w1014919 l1014926; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1014900 l1014903 w1014905 l1014908 w1014919 l1014926; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1014899 w1014900 l1014902 l1014903; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014899 l1014902 w1014906 l1014909; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1014905 w1014906 l1014908 l1014909; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014905 l1014908; omega
        have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1014928 := L8 (0) (s 2 + q) (by clear * - hs1014921; omega) (by clear * - m8 hs1014921; omega)
        have l1014929 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1014921; omega) (by clear * - hs1014921; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014890 w1014899 l1014902; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014890 w1014899 l1014902; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014919 l1014928; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1014643 l1014773 w1014900 l1014903 w1014919 l1014928; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1014899 w1014900 l1014902 l1014903; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014899 l1014902 w1014906 l1014909; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1014905 w1014906 l1014908 l1014909; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014905 l1014908; omega
        have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1014930 := L8 (0) (s 2 + q) (by clear * - hs1014921; omega) (by clear * - hs1014921; omega)
        have l1014931 := L8 (0) (s 2 + q - 1) (by clear * - hs1014921; omega) (by clear * - hs1014921; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p0 g1 g9 w1014629 l1014632 w1014643 l1014773 w1014887 l1014890 w1014899 l1014902; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014887 l1014890 w1014899 l1014902; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014919 l1014930; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1014643 l1014773 w1014900 l1014903 w1014919 l1014930; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1014899 w1014900 l1014902 l1014903; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1014899 l1014902 w1014906 l1014909; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1014905 w1014906 l1014908 l1014909; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1014777 l1014884 w1014905 l1014908; omega
        have e8 : v 8 = -1 := by clear * - j8 p9 g8 w1014643 l1014773 w1014777 l1014884; omega
        have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1014932 := L6 (-1) (s 0 - q) (by clear * - hs1014889; omega) (by clear * - m6 hs1014889; omega)
    have l1014933 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1014889; omega) (by clear * - hs1014889; omega)
    exact sub1014934 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644 hs1014778 hs1014889

theorem sub1014774 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    (hs1014644 : ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1014772 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have l1014773 := L1 (1) (s 9 + q - 1) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
  have A1014775 := loc2t (s 8 + q)
  have w1014776 := Wc (s 8) (s 8 + q) (by ring)
  have w1014777 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1014778 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 9 + 0 * K)) ∨ s 8 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014775 (by clear * - hq1 hq2; omega) (by clear * - m8 hs1014644; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1014776 hR; omega); (next => clear * - j9 p9 g9 w1014776 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w1014643 l1014773 w1014777 hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w1014643 l1014773 w1014777 hR; omega); (next => clear * - hR; omega)
  clear A1014775
  rcases hs1014778 with hs1014778 | hs1014778 | hs1014778
  ·
    have l1014779 := L8 (0) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
    have l1014780 := L8 (0) (s 8 + q - 1) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
    have A1014781 := loc2t (s 2 + q)
    have w1014782 := Wc (s 2) (s 2 + q) (by ring)
    have w1014783 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1014784 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs1014644 hs1014778; omega
    clear A1014781
    have l1014785 := L8 (0) (s 2 + q) (by clear * - hs1014784; omega) (by clear * - hs1014784; omega)
    have l1014786 := L8 (0) (s 2 + q - 1) (by clear * - hs1014784; omega) (by clear * - hs1014784; omega)
    have A1014787 := loc2t (s 3 + q)
    have w1014788 := Wc (s 3) (s 3 + q) (by ring)
    have w1014789 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1014790 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs1014644 hs1014778; omega
    clear A1014787
    have l1014791 := L8 (0) (s 3 + q) (by clear * - hs1014790; omega) (by clear * - hs1014790; omega)
    have l1014792 := L8 (0) (s 3 + q - 1) (by clear * - hs1014790; omega) (by clear * - hs1014790; omega)
    have A1014793 := loc2t (s 4 + q)
    have w1014794 := Wc (s 4) (s 4 + q) (by ring)
    have w1014795 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1014796 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs1014644 hs1014778; omega
    clear A1014793
    have l1014797 := L8 (0) (s 4 + q) (by clear * - hs1014796; omega) (by clear * - hs1014796; omega)
    have l1014798 := L8 (0) (s 4 + q - 1) (by clear * - hs1014796; omega) (by clear * - hs1014796; omega)
    have A1014799 := loc2t (s 5 + q)
    have w1014800 := Wc (s 5) (s 5 + q) (by ring)
    have w1014801 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1014802 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs1014644 hs1014778; omega
    clear A1014799
    have l1014803 := L8 (0) (s 5 + q) (by clear * - hs1014802; omega) (by clear * - hs1014802; omega)
    have l1014804 := L8 (0) (s 5 + q - 1) (by clear * - hs1014802; omega) (by clear * - hs1014802; omega)
    rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p9 g6 w1014628 w1014629 l1014631 l1014632 w1014643 l1014773 w1014782 l1014785; omega) with h1014805 | h1014805
    ·
      have e0 : v 0 = -2 := by clear * - j0 k6 p9 w1014628 w1014629 l1014631 l1014632 w1014643 l1014773 w1014782 l1014785 h1014805; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w1014628 l1014631 w1014643 l1014773 w1014782 l1014785; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014782 l1014785; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1014782 l1014785 w1014788 l1014791; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1014788 l1014791 w1014794 l1014797; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1014794 l1014797 w1014800 l1014803; omega
      have e6 : v 6 = -2 := by clear * - h1014805; omega
      have e7 : v 7 = 2 := by clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g8 w1014777 l1014780 w1014794 l1014797 w1014800 l1014803 h1014805; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1014777 l1014780; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
    ·
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p9 p0 g1 g9 w1014628 w1014629 l1014631 l1014632 w1014643 l1014773 w1014782 l1014785; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p9 g1 w1014628 l1014631 w1014643 l1014773 w1014782 l1014785; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1014643 l1014773 w1014782 l1014785; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1014782 l1014785 w1014788 l1014791; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1014788 l1014791 w1014794 l1014797; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1014794 l1014797 w1014800 l1014803; omega
      have e6 : v 6 = -1 := by clear * - h1014805; omega
      have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1014777 l1014780 w1014794 l1014797 h1014805; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1014777 l1014780; omega
      have e9 : v 9 = 1 := by clear * - j9 p0 g9 w1014629 l1014632 w1014643 l1014773; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1014806 := L0 (1) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - m0 hs1014778; omega)
    have l1014807 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1014778; omega) (by clear * - hs1014778; omega)
    exact sub1014808 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644 hs1014778
  ·
    have l1014883 := L1 (1) (s 8 + q) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
    have l1014884 := L1 (1) (s 8 + q - 1) (by clear * - hs1014778; omega) (by clear * - hs1014778; omega)
    exact sub1014885 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644 hs1014778

theorem sub1014640 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    (hs1014637 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have A1014641 := loc2t (s 9 + q)
  have w1014642 := Wc (s 9) (s 9 + q) (by ring)
  have w1014643 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1014644 : s 9 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 9 + q ∧ s 9 + q < (s 2 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014641 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs1014630; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j9 g9 w1014643 hR; omega); (next => clear * - j9 g9 w1014643 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g9 w1014642 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A1014641
  rcases hs1014644 with hs1014644 | hs1014644
  ·
    have l1014645 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - m1 hs1014644; omega)
    have l1014646 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1014644; omega) (by clear * - hs1014644; omega)
    exact sub1014647 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644
  ·
    have l1014772 := L1 (1) (s 9 + q) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
    have l1014773 := L1 (1) (s 9 + q - 1) (by clear * - hs1014644; omega) (by clear * - hs1014644; omega)
    exact sub1014774 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637 hs1014644

theorem sub1014633 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
  have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
  have A1014634 := loc2u (s 2 - q)
  have w1014635 := Wc (s 2 - q) (s 2) (by ring)
  have w1014636 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs1014637 : s 2 - q = (s 0 + 0 * K) := by clear * - hs1014630; omega
  clear A1014634
  have l1014638 := L0 (0) (s 2 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1014639 := L9 (-1) (s 2 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  exact sub1014640 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1014637

theorem sub1015143 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    (hs1015140 : ((s 5 + 0 * K) < s 9 - q ∧ s 9 - q < (s 6 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015134 := L8 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - hs1015133; omega)
  have l1015135 := L8 (0) (s 5 + q - 1) (by clear * - hs1015133; omega) (by clear * - hs1015133; omega)
  have w1015138 := Wc (s 9 - q) (s 9) (by ring)
  have w1015139 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1015141 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - hs1015140; omega)
  have l1015142 := L5 (0) (s 9 - q - 1) (by clear * - hs1015133; omega) (by clear * - hs1015140; omega)
  have A1015144 := loc2t (s 1 + q)
  have w1015145 := Wc (s 1) (s 1 + q) (by ring)
  have w1015146 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1015147 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015144 (by clear * - m0 hs1014630; omega) (by clear * - m1 m2 m3 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1015042 l1015045 w1015146 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1015042 l1015045 w1015146 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p8 g1 g3 g5 g8 w1015042 l1015045 w1015131 l1015134 w1015146 hR; omega)
  clear A1015144
  rcases hs1015147 with hs1015147 | hs1015147 | hs1015147 | hs1015147
  ·
    have l1015148 := L4 (0) (s 1 + q) (by clear * - hs1015147; omega) (by clear * - hs1015147; omega)
    have l1015149 := L4 (0) (s 1 + q - 1) (by clear * - hs1015147; omega) (by clear * - hs1015147; omega)
    have A1015150 := loc2t (s 3 + q)
    have w1015151 := Wc (s 3) (s 3 + q) (by ring)
    have w1015152 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1015153 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015150 (by clear * - m1 m2 hs1015147; omega) (by clear * - m3 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w1015145 l1015148 w1015152 hR; omega); (next => clear * - j1 j3 j5 p1 p5 g1 g3 g5 w1015041 l1015044 w1015145 l1015148 w1015151 w1015152 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 j8 p2 p3 p5 p8 g2 g5 g8 w1015131 l1015134 w1015145 l1015148 w1015152 hR; omega)
    clear A1015150
    rcases hs1015153 with hs1015153 | hs1015153 | hs1015153 | hs1015153
    ·
      have l1015154 := L4 (0) (s 3 + q) (by clear * - hs1015153; omega) (by clear * - hs1015153; omega)
      have l1015155 := L4 (0) (s 3 + q - 1) (by clear * - hs1015153; omega) (by clear * - hs1015153; omega)
      rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015156 | h1015156
      ·
        have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015156; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015155; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w1015151 w1015152 l1015154 l1015155; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1015151 l1015154; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
        have e6 : v 6 = -2 := by clear * - h1015156; omega
        have e7 : v 7 = 2 := by clear * - j6 j7 j8 p4 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015056 l1015121 w1015131 l1015134 w1015151 l1015154 h1015156; omega
        have e8 : v 8 = -1 := by clear * - j6 j8 p4 p6 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015056 l1015121 w1015131 l1015134 w1015151 l1015154 h1015156; omega
        have e9 : v 9 = 1 := by clear * - j6 j9 p6 p9 p0 g9 w1014628 w1014629 l1015030 l1015031 w1015041 l1015044 w1015131 l1015134 w1015151 l1015154 h1015156; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p5 p9 p0 g1 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015148; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015155; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w1015151 w1015152 l1015154 l1015155; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1015151 l1015154; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
        have e6 : v 6 = -1 := by clear * - h1015156; omega
        have e7 : v 7 = 1 := by clear * - j5 j6 j7 p4 p5 p6 p7 g5 g7 w1015056 l1015121 w1015151 l1015154 h1015156; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015056 l1015121 w1015131 l1015134 w1015151 l1015154; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015157 := L5 (0) (s 3 + q) (by clear * - hs1015153; omega) (by clear * - m9 hlast hs1015043 hs1015133 hs1015153; omega)
      have l1015158 := L4 (0) (s 3 + q - 1) (by clear * - m1 m2 hs1015147; omega) (by clear * - hs1015153; omega)
      have A1015159 := loc2t (s 2 + q)
      have w1015160 := Wc (s 2) (s 2 + q) (by ring)
      have w1015161 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1015162 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 hs1014630 hs1015153; omega
      clear A1015159
      have l1015163 := L4 (0) (s 2 + q) (by clear * - hs1015162; omega) (by clear * - hs1015162; omega)
      have l1015164 := L4 (0) (s 2 + q - 1) (by clear * - hs1015162; omega) (by clear * - hs1015162; omega)
      have A1015165 := loc2t (s 7 + q)
      have w1015166 := Wc (s 7) (s 7 + q) (by ring)
      have w1015167 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015168 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015165 (by clear * - m6 hs1015043; omega) (by clear * - m7 m9 hlast hs1014630 hs1015133; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 j8 p1 p5 p8 g1 g5 g8 w1015131 l1015134 w1015145 l1015148 w1015166 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w1015166 w1015167 hR; omega); (next => clear * - j2 j5 j8 p2 p5 p8 g2 g5 g8 w1015131 l1015134 w1015145 l1015148 w1015166 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1015165
      rcases hs1015168 with hs1015168 | hs1015168 | hs1015168 | hs1015168
      ·
        have l1015169 := L1 (1) (s 7 + q) (by clear * - hs1015168; omega) (by clear * - m1 hs1015168; omega)
        have l1015170 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015050; omega) (by clear * - hs1015168; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 g3 w1014629 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158; omega) with h1015171 | h1015171
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015172 | h1015172
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015172; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
            have e3 : v 3 = 1 := by clear * - h1015171; omega
            have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015145 l1015148 h1015171; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -2 := by clear * - h1015172; omega
            have e7 : v 7 = 2 := by clear * - j2 j3 j6 j7 j8 p2 p3 p4 p6 p7 p8 g2 g8 w1014628 l1015030 w1015041 l1015044 w1015056 l1015121 w1015131 l1015134 w1015145 l1015148 h1015171 h1015172; omega
            have e8 : v 8 = -1 := by clear * - j6 j8 p6 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015131 l1015134 w1015145 l1015148 w1015166 l1015169 h1015172; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j5 j6 j9 p1 p5 p6 p9 p0 g1 g5 g9 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015145 l1015148 h1015172; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
            have e3 : v 3 = 1 := by clear * - h1015171; omega
            have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015145 l1015148 h1015171; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - h1015172; omega
            have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 g5 g7 w1015145 l1015148 w1015166 l1015169 h1015172; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015166 l1015169; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015173 | h1015173
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015173; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
            have e3 : v 3 = 2 := by clear * - h1015171; omega
            have e4 : v 4 = -2 := by clear * - j0 j3 j4 k4 p4 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158 h1015171; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -2 := by clear * - h1015173; omega
            have e7 : v 7 = 2 := by clear * - j3 j6 j7 p4 p6 p7 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015120 l1015121 w1015131 l1015134 w1015145 l1015148 w1015152 l1015158 w1015166 l1015169 h1015171 h1015173; omega
            have e8 : v 8 = -1 := by clear * - j6 j8 p6 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015131 l1015134 w1015145 l1015148 w1015166 l1015169 h1015173; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T13
          ·
            have e0 : v 0 = -2 := by clear * - j0 j3 j4 k4 p4 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158 h1015171; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
            have e3 : v 3 = 2 := by clear * - h1015171; omega
            have e4 : v 4 = -2 := by clear * - j3 j4 p4 w1014629 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158 h1015171; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - h1015173; omega
            have e7 : v 7 = 1 := by clear * - j3 j6 j7 p6 p7 g7 w1014629 l1015031 w1015042 l1015045 w1015145 l1015148 w1015152 l1015158 w1015166 l1015169 h1015171 h1015173; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015166 l1015169; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015174 := L1 (1) (s 7 + q) (by clear * - hs1015168; omega) (by clear * - hs1015168; omega)
        have l1015175 := L1 (1) (s 7 + q - 1) (by clear * - hs1015168; omega) (by clear * - hs1015168; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 g3 w1014629 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158; omega) with h1015176 | h1015176
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p5 p9 p0 g1 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015148; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
          have e3 : v 3 = 1 := by clear * - h1015176; omega
          have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015145 l1015148 h1015176; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j2 j6 p2 p3 p6 p7 g2 g6 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158 w1015167 l1015175; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1015166 w1015167 l1015174 l1015175; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015166 l1015174; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have e0 : v 0 = -2 := by clear * - j0 j3 j4 k4 p4 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158 h1015176; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
          have e3 : v 3 = 2 := by clear * - h1015176; omega
          have e4 : v 4 = -2 := by clear * - j3 j4 p4 w1014629 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158 h1015176; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j2 j6 p2 p3 p6 p7 g2 g6 w1015055 l1015120 w1015131 l1015134 w1015152 l1015158 w1015167 l1015175; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1015166 w1015167 l1015174 l1015175; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015166 l1015174; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015177 := L3 (1) (s 7 + q) (by clear * - hs1015168; omega) (by clear * - m3 hs1015168; omega)
        have l1015178 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs1015168; omega) (by clear * - hs1015168; omega)
        have A1015179 := loc2t (s 8 + q)
        have w1015180 := Wc (s 8) (s 8 + q) (by ring)
        have w1015181 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
        have hs1015182 : ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by clear * - m0 m1 m7 m9 hlast hs1015057 hs1015133 hs1015162 hs1015168; omega
        clear A1015179
        have l1015183 := L3 (1) (s 8 + q) (by clear * - hs1015182; omega) (by clear * - hs1015182; omega)
        have l1015184 := L3 (1) (s 8 + q - 1) (by clear * - hs1015182; omega) (by clear * - hs1015182; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015185 | h1015185
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015185; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
          have e3 : v 3 = 1 := by clear * - j3 g3 w1015055 l1015120 w1015152 l1015158 w1015180 l1015183; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1015055 l1015120 w1015180 l1015183; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -2 := by clear * - h1015185; omega
          have e7 : v 7 = 2 := by clear * - j6 j7 j8 p4 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015120 l1015121 w1015131 l1015134 w1015180 l1015183 h1015185; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015121 w1015180 l1015183; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015145 l1015148 w1015152 l1015158 w1015180 l1015183; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
          have e3 : v 3 = 1 := by clear * - j3 g3 w1015055 l1015120 w1015152 l1015158 w1015180 l1015183; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1015055 l1015120 w1015180 l1015183; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - h1015185; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p4 p5 p6 p7 g5 g7 w1015055 w1015056 l1015120 l1015121 w1015180 l1015183 h1015185; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015121 w1015180 l1015183; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015186 := L3 (1) (s 7 + q) (by clear * - hs1015168; omega) (by clear * - hs1015168; omega)
        have l1015187 := L3 (1) (s 7 + q - 1) (by clear * - hs1015168; omega) (by clear * - hs1015168; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p5 p7 p9 p0 g1 g5 g9 w1014629 l1015031 w1015041 l1015044 w1015131 l1015134 w1015145 l1015148 w1015167 l1015187; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015145 l1015148 w1015152 l1015158; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p7 g1 g3 w1015041 l1015044 w1015145 l1015148 w1015152 l1015158 w1015167 l1015187; omega
        have e4 : v 4 = -1 := by clear * - j0 j4 k4 p4 p7 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015167 l1015187; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 p7 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015131 l1015134 w1015167 l1015187; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 g7 w1015056 l1015121 w1015167 l1015187; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p7 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015056 l1015121 w1015131 l1015134 w1015167 l1015187; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015188 := L6 (0) (s 3 + q) (by clear * - hs1015153; omega) (by clear * - hs1015153; omega)
      have l1015189 := L6 (0) (s 3 + q - 1) (by clear * - hs1015153; omega) (by clear * - hs1015153; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g5 g9 w1014628 w1014629 l1015030 l1015031 w1015131 l1015134 w1015145 l1015148 w1015151 w1015152 l1015188 l1015189; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p3 g2 w1014628 w1014629 l1015030 l1015031 w1015145 l1015148 w1015151 w1015152 l1015188 l1015189; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w1015151 w1015152 l1015188 l1015189; omega
      have e4 : v 4 = -1 := by clear * - j0 j4 k4 p4 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015151 l1015188; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015131 l1015134 w1015151 l1015188; omega
      have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015151 l1015188; omega
      have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015056 l1015121 w1015131 l1015134 w1015151 l1015188; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015190 := L7 (0) (s 3 + q) (by clear * - hs1015153; omega) (by clear * - m3 hs1015057; omega)
      have l1015191 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1015153; omega) (by clear * - hs1015153; omega)
      have A1015192 := loc2t (s 7 + q)
      have w1015193 := Wc (s 7) (s 7 + q) (by ring)
      have w1015194 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015195 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015192 (by clear * - m6 hs1015043; omega) (by clear * - m0 m9 hlast hs1015133 hs1015147 hs1015153; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j5 j8 p1 p5 p8 g1 g5 g8 w1015131 l1015134 w1015145 l1015148 w1015193 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w1015193 w1015194 hR; omega); (next => clear * - j2 j5 j8 p2 p5 p8 g2 g5 g8 w1015131 l1015134 w1015145 l1015148 w1015193 hR; omega)
      clear A1015192
      rcases hs1015195 with hs1015195 | hs1015195
      ·
        have l1015196 := L1 (1) (s 7 + q) (by clear * - hs1015195; omega) (by clear * - m1 hs1015195; omega)
        have l1015197 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015043; omega) (by clear * - hs1015195; omega)
        have A1015198 := loc2t (s 2 + q)
        have w1015199 := Wc (s 2) (s 2 + q) (by ring)
        have w1015200 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs1015201 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015198 (by clear * - m1 hs1015147; omega) (by clear * - m2 hs1015153; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w1015145 l1015148 w1015199 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w1015145 l1015148 w1015199 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1015198
        rcases hs1015201 with hs1015201 | hs1015201 | hs1015201
        ·
          have l1015202 := L4 (0) (s 2 + q) (by clear * - hs1015201; omega) (by clear * - hs1015201; omega)
          have l1015203 := L4 (0) (s 2 + q - 1) (by clear * - hs1015201; omega) (by clear * - hs1015201; omega)
          rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p3 g3 w1014629 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015199 l1015202; omega) with h1015204 | h1015204
          ·
            rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015205 | h1015205
            ·
              have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015205; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015148 w1015199 l1015202; omega
              have e3 : v 3 = 1 := by clear * - h1015204; omega
              have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015145 l1015148 h1015204; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
              have e6 : v 6 = -2 := by clear * - h1015205; omega
              have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196 h1015205; omega
              have e8 : v 8 = -1 := by clear * - j6 j8 p6 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196 h1015205; omega
              have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p5 p9 p0 g1 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015148; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015148 w1015199 l1015202; omega
              have e3 : v 3 = 1 := by clear * - h1015204; omega
              have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015145 l1015148 h1015204; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
              have e6 : v 6 = -1 := by clear * - h1015205; omega
              have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 g5 g7 w1015145 l1015148 w1015193 l1015196 h1015205; omega
              have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196; omega
              have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
          ·
            rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015206 | h1015206
            ·
              have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015206; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015148 w1015199 l1015202; omega
              have e3 : v 3 = 2 := by clear * - h1015204; omega
              have e4 : v 4 = -2 := by clear * - j2 j3 j4 p2 p3 p4 g2 w1015145 l1015148 w1015199 l1015202 h1015204; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
              have e6 : v 6 = -2 := by clear * - h1015206; omega
              have e7 : v 7 = 2 := by clear * - j0 j3 j6 j7 k6 p3 p4 p6 p7 w1014628 l1015030 w1015042 l1015045 w1015055 w1015056 l1015120 l1015121 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196 w1015199 l1015202 h1015204 h1015206; omega
              have e8 : v 8 = -1 := by clear * - j0 j8 k6 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196 h1015206; omega
              have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T13
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p3 g1 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015148 w1015199 l1015202 h1015204; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015148 w1015199 l1015202; omega
              have e3 : v 3 = 2 := by clear * - h1015204; omega
              have e4 : v 4 = -2 := by clear * - j0 j3 j4 k4 p3 p4 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015199 l1015202 h1015204; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
              have e6 : v 6 = -1 := by clear * - h1015206; omega
              have e7 : v 7 = 1 := by clear * - j3 j6 j7 p3 p6 p7 g7 w1014629 l1015031 w1015042 l1015045 w1015145 l1015148 w1015193 l1015196 w1015199 l1015202 h1015204 h1015206; omega
              have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196; omega
              have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
        ·
          have l1015207 := L6 (0) (s 2 + q) (by clear * - hs1015201; omega) (by clear * - m2 hs1015153; omega)
          have l1015208 := L5 (0) (s 2 + q - 1) (by clear * - m9 hlast hs1015050 hs1015133 hs1015201; omega) (by clear * - hs1015201; omega)
          have A1015209 := loc2t (s 9 + q)
          have w1015210 := Wc (s 9) (s 9 + q) (by ring)
          have w1015211 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
          have hs1015212 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - hA m9 hlast hs1014630 hs1015133 hs1015147 hs1015153 hs1015195; omega
          clear A1015209
          have l1015213 := L3 (1) (s 9 + q) (by clear * - hs1015212; omega) (by clear * - hs1015212; omega)
          have l1015214 := L3 (1) (s 9 + q - 1) (by clear * - hs1015212; omega) (by clear * - hs1015212; omega)
          have A1015215 := loc2u (s 1 - q)
          have w1015216 := Wc (s 1 - q) (s 1) (by ring)
          have w1015217 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          have hs1015218 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1015195; omega
          clear A1015215
          have l1015219 := L7 (-1) (s 1 - q) (by clear * - hs1015195; omega) (by clear * - m7 hs1015195; omega)
          have l1015220 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1015043; omega) (by clear * - hs1015218; omega)
          have A1015221 := loc2u (s 2 - q)
          have w1015222 := Wc (s 2 - q) (s 2) (by ring)
          have w1015223 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
          have hs1015224 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015221 (by clear * - m1 hs1015195; omega) (by clear * - m2 hs1015212; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j8 p3 p8 p9 g3 g8 w1015211 l1015214 w1015222 hR; omega); (next => clear * - hB hs1014630 hs1015043 hs1015057 hs1015201 hR; omega); (next => clear * - hR; omega)
          clear A1015221
          have l1015225 := L8 (-1) (s 2 - q) (by clear * - hs1015224; omega) (by clear * - hs1015224; omega)
          have l1015226 := L8 (-1) (s 2 - q - 1) (by clear * - hs1015224; omega) (by clear * - hs1015224; omega)
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015227 | h1015227
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015227; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015222 l1015225; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p9 g3 w1015211 l1015214 w1015222 l1015225; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 p9 g4 w1015055 l1015120 w1015211 l1015214; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -2 := by clear * - h1015227; omega
            have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196 h1015227; omega
            have e8 : v 8 = -1 := by clear * - j6 j8 p6 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196 h1015227; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p9 p0 g1 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015223 l1015226; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015222 l1015225; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p9 g3 w1015211 l1015214 w1015222 l1015225; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 p9 g4 w1015055 l1015120 w1015211 l1015214; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - h1015227; omega
            have e7 : v 7 = 1 := by clear * - j5 j6 j7 p2 p5 p6 p7 g5 g7 w1015055 l1015120 w1015193 l1015196 w1015223 l1015226 h1015227; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1015228 := L6 (0) (s 2 + q) (by clear * - hs1015201; omega) (by clear * - hs1015201; omega)
          have l1015229 := L6 (0) (s 2 + q - 1) (by clear * - hs1015201; omega) (by clear * - hs1015201; omega)
          rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j1 j3 p1 p2 g1 g3 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015191 w1015200 l1015229; omega) with h1015230 | h1015230
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p5 p9 p0 g1 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015148; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j2 p3 g2 w1015152 l1015191 w1015200 l1015229; omega
            have e3 : v 3 = 1 := by clear * - h1015230; omega
            have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015145 l1015148 h1015230; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - j1 j6 p1 p2 p6 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015200 l1015229; omega
            have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1015193 l1015196 w1015200 l1015229; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p2 g1 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015191 w1015200 l1015229 h1015230; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
            have e2 : v 2 = -1 := by clear * - j2 p3 g2 w1015152 l1015191 w1015200 l1015229; omega
            have e3 : v 3 = 2 := by clear * - h1015230; omega
            have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p2 p4 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015191 w1015200 l1015229 h1015230; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - j1 j6 p1 p2 p6 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015200 l1015229; omega
            have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1015193 l1015196 w1015200 l1015229; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015193 l1015196; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015231 := L1 (1) (s 7 + q) (by clear * - hs1015195; omega) (by clear * - hs1015195; omega)
        have l1015232 := L1 (1) (s 7 + q - 1) (by clear * - hs1015195; omega) (by clear * - hs1015195; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j1 j3 p1 p7 g1 g3 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015191 w1015194 l1015232; omega) with h1015233 | h1015233
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p5 p9 p0 g1 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015148; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 p7 g2 w1015152 l1015191 w1015194 l1015232; omega
          have e3 : v 3 = 1 := by clear * - h1015233; omega
          have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015145 l1015148 h1015233; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j1 j6 p1 p6 p7 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015194 l1015232; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1015193 w1015194 l1015231 l1015232; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015145 l1015148 w1015193 l1015231; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p7 g1 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015191 w1015194 l1015232 h1015233; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015145 l1015148; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 p7 g2 w1015152 l1015191 w1015194 l1015232; omega
          have e3 : v 3 = 2 := by clear * - h1015233; omega
          have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p4 p7 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015152 l1015191 w1015194 l1015232 h1015233; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j1 j6 p1 p6 p7 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015194 l1015232; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1015193 w1015194 l1015231 l1015232; omega
          have e8 : v 8 = -1 := by clear * - j0 j3 j4 j8 k4 p4 p7 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015131 l1015134 w1015152 l1015191 w1015193 w1015194 l1015231 l1015232 h1015233; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
  ·
    have l1015234 := L5 (0) (s 1 + q) (by clear * - hs1015147; omega) (by clear * - m9 hlast hs1015043 hs1015133 hs1015147; omega)
    have l1015235 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1014630; omega) (by clear * - hs1015147; omega)
    have A1015236 := loc2u (s 5 - q)
    have w1015237 := Wc (s 5 - q) (s 5) (by ring)
    have w1015238 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs1015239 : s 5 - q = (s 1 + 0 * K) := by clear * - hs1015147; omega
    clear A1015236
    have l1015240 := L1 (0) (s 5 - q) (by clear * - hs1015147; omega) (by clear * - m1 hs1015147; omega)
    have l1015241 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1014630; omega) (by clear * - hs1015147; omega)
    have A1015242 := loc2u (s 1 - q)
    have w1015243 := Wc (s 1 - q) (s 1) (by ring)
    have w1015244 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1015245 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) ∨ s 1 - q = (s 7 - 1 * K) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015242 (by clear * - m0 hs1015043; omega) (by clear * - hA m9 hlast hs1014630 hs1015057 hs1015133 hs1015147; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p8 g1 g3 g5 g8 w1015042 l1015045 w1015131 l1015134 w1015244 hR; omega)
    clear A1015242
    rcases hs1015245 with hs1015245 | hs1015245
    ·
      have l1015246 := L6 (-1) (s 1 - q) (by clear * - hs1015245; omega) (by clear * - hs1015245; omega)
      have l1015247 := L6 (-1) (s 1 - q - 1) (by clear * - hs1015245; omega) (by clear * - hs1015245; omega)
      have A1015248 := loc2t (s 3 + q)
      have w1015249 := Wc (s 3) (s 3 + q) (by ring)
      have w1015250 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1015251 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015248 (by clear * - m1 m2 hs1015147; omega) (by clear * - m3 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j2 j3 j4 j5 k4 p2 p3 p4 p5 g2 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015243 l1015246 w1015250 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p4 p5 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015249 w1015250 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p3 p7 g2 g7 w1015243 l1015246 w1015250 hR; omega)
      clear A1015248
      rcases hs1015251 with hs1015251 | hs1015251
      ·
        have l1015252 := L6 (0) (s 3 + q) (by clear * - hs1015251; omega) (by clear * - hs1015251; omega)
        have l1015253 := L6 (0) (s 3 + q - 1) (by clear * - hs1015251; omega) (by clear * - hs1015251; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j5 j9 k4 p1 p4 p5 p9 p0 g1 g3 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015243 l1015246 w1015250 l1015253; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015243 l1015246; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015243 l1015246 w1015250 l1015253; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w1015249 w1015250 l1015252 l1015253; omega
        have e4 : v 4 = -1 := by clear * - j0 j4 k4 p4 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015249 l1015252; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015131 l1015134 w1015249 l1015252; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015249 l1015252; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015056 l1015121 w1015131 l1015134 w1015249 l1015252; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015254 := L7 (0) (s 3 + q) (by clear * - hs1015251; omega) (by clear * - m3 hs1015057; omega)
        have l1015255 := L6 (0) (s 3 + q - 1) (by clear * - hs1015245 hs1015251; omega) (by clear * - hs1015251; omega)
        have A1015256 := loc2t (s 7 + q)
        have w1015257 := Wc (s 7) (s 7 + q) (by ring)
        have w1015258 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs1015259 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015256 (by clear * - hs1015245; omega) (by clear * - hq1 hs1015251; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015243 l1015246 w1015257 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015243 l1015246 w1015257 hR; omega)
        clear A1015256
        have l1015260 := L1 (1) (s 7 + q) (by clear * - hs1015245; omega) (by clear * - hs1015259; omega)
        have l1015261 := L1 (1) (s 7 + q - 1) (by clear * - hs1015245; omega) (by clear * - hs1015259; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j1 j3 p1 g1 g3 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015243 l1015246 w1015250 l1015255; omega) with h1015262 | h1015262
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j6 j9 p1 p2 p3 p6 p9 p0 g1 g2 g6 g9 w1014629 l1015031 w1015041 l1015044 w1015131 l1015134 w1015243 l1015246 h1015262; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015243 l1015246; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015243 l1015246 w1015250 l1015255; omega
          have e3 : v 3 = 1 := by clear * - h1015262; omega
          have e4 : v 4 = -1 := by clear * - j0 j2 j3 j4 k4 p2 p3 p4 g2 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015243 l1015246 h1015262; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015145 l1015234 w1015243 l1015246; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015243 l1015246 w1015257 l1015260; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015243 l1015246 w1015257 l1015260; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 g1 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015243 l1015246 w1015250 l1015255 h1015262; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015243 l1015246; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015243 l1015246 w1015250 l1015255; omega
          have e3 : v 3 = 2 := by clear * - h1015262; omega
          have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p4 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015243 l1015246 w1015250 l1015255 h1015262; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015145 l1015234 w1015243 l1015246; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015243 l1015246 w1015257 l1015260; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015243 l1015246 w1015257 l1015260; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
    ·
      have l1015263 := L7 (-1) (s 1 - q) (by clear * - hs1015245; omega) (by clear * - m7 hs1015245; omega)
      have l1015264 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1015050; omega) (by clear * - hs1015245; omega)
      have A1015265 := loc2t (s 7 + q)
      have w1015266 := Wc (s 7) (s 7 + q) (by ring)
      have w1015267 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015268 : s 7 + q = (s 1 + 1 * K) := by clear * - hs1015245; omega
      clear A1015265
      have l1015269 := L1 (1) (s 7 + q) (by clear * - hs1015268; omega) (by clear * - m1 hs1015245; omega)
      have l1015270 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015043; omega) (by clear * - hs1015245; omega)
      have A1015271 := loc2t (s 2 + q)
      have w1015272 := Wc (s 2) (s 2 + q) (by ring)
      have w1015273 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1015274 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015271 (by clear * - m1 hs1015147; omega) (by clear * - m2 m3 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p7 g2 g7 w1015272 w1015273 hR; omega); (next => clear * - hR; omega)
      clear A1015271
      rcases hs1015274 with hs1015274 | hs1015274 | hs1015274 | hs1015274
      ·
        have l1015275 := L5 (0) (s 2 + q) (by clear * - hs1015274; omega) (by clear * - hs1015274; omega)
        have l1015276 := L5 (0) (s 2 + q - 1) (by clear * - hs1015274; omega) (by clear * - hs1015274; omega)
        have A1015277 := loc2u (s 6 - q)
        have w1015278 := Wc (s 6 - q) (s 6) (by ring)
        have w1015279 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        have hs1015280 : ((s 2 + 0 * K) < s 6 - q ∧ s 6 - q < (s 3 + 0 * K)) := by have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015277 (by clear * - hs1015274; omega) (by clear * - hA m0 m1 m2 m3 hs1014630 hs1015050; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015272 l1015275 w1015278 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015272 l1015275 w1015278 hR; omega)
        clear A1015277
        have l1015281 := L2 (0) (s 6 - q) (by clear * - hs1015274; omega) (by clear * - hs1015280; omega)
        have l1015282 := L2 (0) (s 6 - q - 1) (by clear * - hs1015274; omega) (by clear * - hs1015280; omega)
        rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j4 j7 k4 p7 g7 w1014628 l1015030 w1015042 l1015045 w1015056 l1015121 w1015272 l1015275 w1015278 l1015281; omega) with h1015283 | h1015283
        ·
          have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015272 l1015275; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g2 g3 g5 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015234 w1015272 l1015275; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015234 w1015272 l1015275; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1014629 l1015031 w1015042 l1015045 w1015272 l1015275; omega
          have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015272 l1015275; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015272 l1015275 w1015278 l1015281; omega
          have e7 : v 7 = 1 := by clear * - h1015283; omega
          have e8 : v 8 = -1 := by clear * - j0 j7 j8 k8 p7 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 h1015283; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
        ·
          have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015272 l1015275; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g2 g3 g5 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015234 w1015272 l1015275; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015234 w1015272 l1015275; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1014629 l1015031 w1015042 l1015045 w1015272 l1015275; omega
          have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015272 l1015275; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015272 l1015275 w1015278 l1015281; omega
          have e7 : v 7 = 2 := by clear * - h1015283; omega
          have e8 : v 8 = -2 := by clear * - j0 j5 j7 j8 k8 p5 p7 p8 g5 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015272 l1015275 w1015278 l1015281 h1015283; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T25
      ·
        have l1015284 := L6 (0) (s 2 + q) (by clear * - hs1015274; omega) (by clear * - m6 hs1015274; omega)
        have l1015285 := L5 (0) (s 2 + q - 1) (by clear * - m1 hs1015147; omega) (by clear * - hs1015274; omega)
        have A1015286 := loc2t (s 3 + q)
        have w1015287 := Wc (s 3) (s 3 + q) (by ring)
        have w1015288 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1015289 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1015057 hs1015274; omega
        clear A1015286
        rcases hs1015289 with hs1015289 | hs1015289 | hs1015289
        ·
          have l1015290 := L6 (0) (s 3 + q) (by clear * - hs1015289; omega) (by clear * - hs1015289; omega)
          have l1015291 := L6 (0) (s 3 + q - 1) (by clear * - hs1015289; omega) (by clear * - hs1015289; omega)
          rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015145 l1015234; omega) with h1015292 | h1015292
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p9 p0 g1 g3 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega
            have e1 : v 1 = 1 := by clear * - h1015292; omega
            have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 g2 w1014629 l1015031 w1015272 l1015284 w1015287 l1015290 h1015292; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015272 l1015284 w1015287 l1015290; omega
            have e4 : v 4 = -1 := by clear * - j0 j4 k4 p4 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015287 l1015290; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015131 l1015134 w1015287 l1015290; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015287 l1015290; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015056 l1015121 w1015131 l1015134 w1015287 l1015290; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g3 w1014629 l1015031 w1015041 l1015044 w1015287 l1015290 h1015292; omega
            have e1 : v 1 = 2 := by clear * - h1015292; omega
            have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g3 w1014629 l1015031 w1015041 l1015044 w1015287 l1015290 h1015292; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015272 l1015284 w1015287 l1015290; omega
            have e4 : v 4 = -1 := by clear * - j0 j4 k4 p4 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015287 l1015290; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015131 l1015134 w1015287 l1015290; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015287 l1015290; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015056 l1015121 w1015131 l1015134 w1015287 l1015290; omega
            have e9 : v 9 = 1 := by clear * - j1 j9 p1 p9 p0 g9 w1014629 l1015031 w1015041 l1015044 w1015131 l1015134 w1015145 l1015234 w1015287 l1015290 h1015292; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
        ·
          have l1015293 := L7 (0) (s 3 + q) (by clear * - hs1015289; omega) (by clear * - m3 hs1015057; omega)
          have l1015294 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1015274; omega) (by clear * - hs1015289; omega)
          have A1015295 := loc2u (s 2 - q)
          have w1015296 := Wc (s 2 - q) (s 2) (by ring)
          have w1015297 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
          have hs1015298 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) ∨ ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by clear * - hA hB m9 hlast hs1014630 hs1015043 hs1015057 hs1015133 hs1015147 hs1015245 hs1015274; omega
          clear A1015295
          rcases hs1015298 with hs1015298 | hs1015298
          ·
            have l1015299 := L7 (-1) (s 2 - q) (by clear * - hs1015298; omega) (by clear * - hs1015298; omega)
            have l1015300 := L7 (-1) (s 2 - q - 1) (by clear * - hs1015298; omega) (by clear * - hs1015298; omega)
            have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 j8 k4 p3 p4 p5 p8 g3 g5 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015296 l1015299; omega
            have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j8 k4 p1 p2 p3 p4 p5 p8 g2 g3 g5 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015234 w1015296 l1015299; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015243 l1015263 w1015296 l1015299; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015296 l1015299; omega
            have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 j8 k4 p3 p4 p5 p8 g3 g5 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015296 l1015299; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
            have e6 : v 6 = -1 := by clear * - j6 j8 p6 p8 g6 g8 w1015131 l1015134 w1015272 l1015284 w1015296 l1015299; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015272 l1015284 w1015296 l1015299; omega
            have e8 : v 8 = -1 := by clear * - j6 j8 p6 p8 g6 g8 w1015131 l1015134 w1015272 l1015284 w1015296 l1015299; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
          ·
            have l1015301 := L8 (-1) (s 2 - q) (by clear * - hs1015298; omega) (by clear * - hs1015298; omega)
            have l1015302 := L8 (-1) (s 2 - q - 1) (by clear * - hs1015298; omega) (by clear * - hs1015298; omega)
            rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p3 g3 w1014629 l1015031 w1015042 l1015045 w1015131 l1015134 w1015296 l1015301; omega) with h1015303 | h1015303
            ·
              rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015304 | h1015304
              ·
                have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015304; omega
                have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015297 l1015302; omega
                have e2 : v 2 = -1 := by clear * - j2 g2 w1015296 w1015297 l1015301 l1015302; omega
                have e3 : v 3 = 1 := by clear * - h1015303; omega
                have e4 : v 4 = -1 := by clear * - j2 j3 j4 p3 p4 g2 g4 w1015055 l1015120 w1015297 l1015302 h1015303; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
                have e6 : v 6 = -2 := by clear * - h1015304; omega
                have e7 : v 7 = 2 := by clear * - j0 j6 j7 j8 k6 p2 p6 p7 p8 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015243 l1015263 w1015297 l1015302 h1015304; omega
                have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015243 l1015263 w1015297 l1015302; omega
                have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
              ·
                have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p9 p0 g1 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015297 l1015302; omega
                have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015297 l1015302; omega
                have e2 : v 2 = -1 := by clear * - j2 g2 w1015296 w1015297 l1015301 l1015302; omega
                have e3 : v 3 = 1 := by clear * - h1015303; omega
                have e4 : v 4 = -1 := by clear * - j2 j3 j4 p3 p4 g2 g4 w1015055 l1015120 w1015297 l1015302 h1015303; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
                have e6 : v 6 = -1 := by clear * - h1015304; omega
                have e7 : v 7 = 1 := by clear * - j5 j6 j7 p2 p5 p6 p7 g5 g7 w1015055 l1015120 w1015243 l1015263 w1015297 l1015302 h1015304; omega
                have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015243 l1015263 w1015297 l1015302; omega
                have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
            ·
              rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134; omega) with h1015305 | h1015305
              ·
                have e0 : v 0 = -2 := by clear * - j0 k6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 h1015305; omega
                have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015297 l1015302; omega
                have e2 : v 2 = -1 := by clear * - j2 g2 w1015296 w1015297 l1015301 l1015302; omega
                have e3 : v 3 = 2 := by clear * - h1015303; omega
                have e4 : v 4 = -2 := by clear * - j0 j3 j4 k6 p3 p4 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015296 l1015301 h1015303 h1015305; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
                have e6 : v 6 = -2 := by clear * - h1015305; omega
                have e7 : v 7 = 2 := by clear * - j3 j6 j7 p2 p3 p4 p6 p7 w1014629 l1015031 w1015042 l1015045 w1015056 l1015121 w1015131 l1015134 w1015243 l1015263 w1015296 w1015297 l1015301 l1015302 h1015303 h1015305; omega
                have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015243 l1015263 w1015297 l1015302; omega
                have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T13
              ·
                have e0 : v 0 = -2 := by clear * - j0 j1 j3 j6 p1 p2 p3 p6 g1 w1014629 l1015031 w1015041 w1015042 l1015044 l1015045 w1015296 w1015297 l1015301 l1015302 h1015303 h1015305; omega
                have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015297 l1015302; omega
                have e2 : v 2 = -1 := by clear * - j2 g2 w1015296 w1015297 l1015301 l1015302; omega
                have e3 : v 3 = 2 := by clear * - h1015303; omega
                have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 j6 k4 p1 p2 p3 p4 p6 g1 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015296 w1015297 l1015301 l1015302 h1015303 h1015305; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
                have e6 : v 6 = -1 := by clear * - h1015305; omega
                have e7 : v 7 = 1 := by clear * - j3 j6 j7 p2 p3 p6 p7 g7 w1014629 l1015031 w1015042 l1015045 w1015243 l1015263 w1015296 w1015297 l1015301 l1015302 h1015303 h1015305; omega
                have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015243 l1015263 w1015297 l1015302; omega
                have e9 : v 9 = 1 := by clear * - j1 j6 j9 p1 p2 p6 p9 p0 g1 g9 w1015041 w1015042 l1015044 l1015045 w1015297 l1015302 h1015305; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
        ·
          have l1015306 := L7 (0) (s 3 + q) (by clear * - hs1015289; omega) (by clear * - hs1015289; omega)
          have l1015307 := L7 (0) (s 3 + q - 1) (by clear * - hs1015289; omega) (by clear * - hs1015289; omega)
          have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 j8 k4 p4 p5 p8 g3 g5 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015288 l1015307; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j8 k4 p1 p2 p3 p4 p5 p8 g2 g3 g5 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015234 w1015288 l1015307; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015243 l1015263 w1015288 l1015307; omega
          have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015121 w1015288 l1015307; omega
          have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 j8 k4 p4 p5 p8 g3 g5 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015288 l1015307; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j6 j8 p3 p6 p8 g6 g8 w1015131 l1015134 w1015272 l1015284 w1015288 l1015307; omega
          have e7 : v 7 = 1 := by clear * - j7 p3 p7 g7 w1015272 l1015284 w1015288 l1015307; omega
          have e8 : v 8 = -1 := by clear * - j6 j8 p3 p6 p8 g6 g8 w1015131 l1015134 w1015272 l1015284 w1015288 l1015307; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
      ·
        have l1015308 := L6 (0) (s 2 + q) (by clear * - hs1015274; omega) (by clear * - hs1015274; omega)
        have l1015309 := L6 (0) (s 2 + q - 1) (by clear * - hs1015274; omega) (by clear * - hs1015274; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j1 j3 p1 p2 p3 g1 g3 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015272 w1015273 l1015308 l1015309; omega) with h1015310 | h1015310
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j6 j9 p1 p2 p6 p9 p0 g1 g6 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015273 l1015309; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015273 l1015309; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1015272 w1015273 l1015308 l1015309; omega
          have e3 : v 3 = 1 := by clear * - h1015310; omega
          have e4 : v 4 = -1 := by clear * - j0 j2 j3 j4 k4 p3 p4 g2 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015273 l1015309 h1015310; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w1015145 l1015234 w1015273 l1015309; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1015243 l1015263 w1015273 l1015309; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p2 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015243 l1015263 w1015273 l1015309; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p2 p3 p4 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015272 w1015273 l1015308 l1015309 h1015310; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015273 l1015309; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1015272 w1015273 l1015308 l1015309; omega
          have e3 : v 3 = 2 := by clear * - h1015310; omega
          have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p2 p3 p4 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015272 w1015273 l1015308 l1015309 h1015310; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w1015145 l1015234 w1015273 l1015309; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1015243 l1015263 w1015273 l1015309; omega
          have e8 : v 8 = -1 := by clear * - j3 j8 p2 p3 p8 g8 w1014629 l1015031 w1015042 l1015045 w1015131 l1015134 w1015243 l1015263 w1015272 w1015273 l1015308 l1015309 h1015310; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015311 := L7 (0) (s 2 + q) (by clear * - hs1015274; omega) (by clear * - hs1015274; omega)
        have l1015312 := L7 (0) (s 2 + q - 1) (by clear * - hs1015274; omega) (by clear * - hs1015274; omega)
        have A1015313 := loc2t (s 3 + q)
        have w1015314 := Wc (s 3) (s 3 + q) (by ring)
        have w1015315 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1015316 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1015057 hs1015274; omega
        clear A1015313
        have l1015317 := L7 (0) (s 3 + q) (by clear * - hs1015316; omega) (by clear * - hs1015316; omega)
        have l1015318 := L7 (0) (s 3 + q - 1) (by clear * - hs1015316; omega) (by clear * - hs1015316; omega)
        have A1015319 := loc2u (s 6 - q)
        have w1015320 := Wc (s 6 - q) (s 6) (by ring)
        have w1015321 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        exfalso; (have hR := rU_24_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015319 (by clear * - m9 hlast hs1015050 hs1015133 hs1015147; omega) (by clear * - m6 hs1015274; omega); clear * - j2 j7 p2 p7 g2 g7 w1015272 l1015311 w1015320 hR; omega)
  ·
    have l1015322 := L6 (0) (s 1 + q) (by clear * - hs1015147; omega) (by clear * - hs1015147; omega)
    have l1015323 := L6 (0) (s 1 + q - 1) (by clear * - hs1015147; omega) (by clear * - hs1015147; omega)
    have A1015324 := loc2t (s 2 + q)
    have w1015325 := Wc (s 2) (s 2 + q) (by ring)
    have w1015326 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015327 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015324 (by clear * - m1 hs1015147; omega) (by clear * - m2 m3 hs1015057; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015145 l1015322 w1015325 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015145 l1015322 w1015325 hR; omega)
    clear A1015324
    have l1015328 := L6 (0) (s 2 + q) (by clear * - hs1015327; omega) (by clear * - hs1015327; omega)
    have l1015329 := L6 (0) (s 2 + q - 1) (by clear * - hs1015327; omega) (by clear * - hs1015327; omega)
    have A1015330 := loc2t (s 3 + q)
    have w1015331 := Wc (s 3) (s 3 + q) (by ring)
    have w1015332 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1015333 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015330 (by clear * - m1 m2 hs1015147; omega) (by clear * - m3 hs1015057; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p3 p7 g2 g7 w1015145 l1015322 w1015332 hR; omega)
    clear A1015330
    rcases hs1015333 with hs1015333 | hs1015333
    ·
      have l1015334 := L6 (0) (s 3 + q) (by clear * - hs1015333; omega) (by clear * - hs1015333; omega)
      have l1015335 := L6 (0) (s 3 + q - 1) (by clear * - hs1015333; omega) (by clear * - hs1015333; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j5 j9 k4 p1 p3 p4 p5 p9 p0 g1 g3 g5 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 w1015325 l1015328; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015145 l1015322; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015322 w1015325 l1015328; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015325 l1015328 w1015331 l1015334; omega
      have e4 : v 4 = -1 := by clear * - j0 j4 k4 p4 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015331 l1015334; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015131 l1015134 w1015331 l1015334; omega
      have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015331 l1015334; omega
      have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015056 l1015121 w1015131 l1015134 w1015331 l1015334; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015336 := L7 (0) (s 3 + q) (by clear * - hs1015333; omega) (by clear * - m3 hs1015057; omega)
      have l1015337 := L6 (0) (s 3 + q - 1) (by clear * - m1 m2 hs1015147; omega) (by clear * - hs1015333; omega)
      have A1015338 := loc2t (s 7 + q)
      have w1015339 := Wc (s 7) (s 7 + q) (by ring)
      have w1015340 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015341 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015338 (by clear * - m6 hs1015050; omega) (by clear * - hq1 hs1015333; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p7 g1 g7 w1015145 l1015322 w1015339 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015145 l1015322 w1015339 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015145 l1015322 w1015339 hR; omega)
      clear A1015338
      rcases hs1015341 with hs1015341 | hs1015341
      ·
        have l1015342 := L1 (1) (s 7 + q) (by clear * - hs1015341; omega) (by clear * - m1 hs1015341; omega)
        have l1015343 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015043; omega) (by clear * - hs1015341; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j1 j3 p1 p3 g1 g3 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 w1015325 l1015328; omega) with h1015344 | h1015344
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j6 j9 p1 p6 p9 p0 g1 g6 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015145 l1015322; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015322 w1015325 l1015328; omega
          have e3 : v 3 = 1 := by clear * - h1015344; omega
          have e4 : v 4 = -1 := by clear * - j0 j2 j3 j4 k4 p2 p3 p4 g2 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 h1015344; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j1 j6 p1 p6 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015145 l1015322 w1015339 l1015342; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015145 l1015322 w1015339 l1015342; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p3 p4 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 w1015325 l1015328 h1015344; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015145 l1015322; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015322 w1015325 l1015328; omega
          have e3 : v 3 = 2 := by clear * - h1015344; omega
          have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p3 p4 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 w1015325 l1015328 h1015344; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j1 j6 p1 p6 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015145 l1015322 w1015339 l1015342; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015145 l1015322 w1015339 l1015342; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015345 := L1 (1) (s 7 + q) (by clear * - hs1015341; omega) (by clear * - hs1015341; omega)
        have l1015346 := L1 (1) (s 7 + q - 1) (by clear * - hs1015341; omega) (by clear * - hs1015341; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j1 j3 p1 p3 g1 g3 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 w1015325 l1015328; omega) with h1015347 | h1015347
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j6 j9 p1 p2 p3 p6 p9 p0 g1 g2 g6 g9 w1014629 l1015031 w1015041 l1015044 w1015131 l1015134 w1015145 l1015322 h1015347; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015145 l1015322; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015322 w1015325 l1015328; omega
          have e3 : v 3 = 1 := by clear * - h1015347; omega
          have e4 : v 4 = -1 := by clear * - j0 j2 j3 j4 k4 p2 p3 p4 g2 g4 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 h1015347; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j1 j6 p1 p6 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015145 l1015322 w1015339 l1015345; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015145 l1015322 w1015339 l1015345; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p3 g1 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 w1015325 l1015328 h1015347; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015145 l1015322; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015145 l1015322 w1015325 l1015328; omega
          have e3 : v 3 = 2 := by clear * - h1015347; omega
          have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p3 p4 g1 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322 w1015325 l1015328 h1015347; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015120 w1015131 l1015134; omega
          have e6 : v 6 = -1 := by clear * - j1 j6 p1 p6 g1 g6 w1014628 l1015030 w1015055 l1015120 w1015131 l1015134 w1015145 l1015322; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015145 l1015322 w1015339 l1015345; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015131 l1015134 w1015145 l1015322 w1015339 l1015345; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015131 l1015134; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
  ·
    have l1015348 := L7 (0) (s 1 + q) (by clear * - hs1015147; omega) (by clear * - m1 m2 m3 hs1015057; omega)
    have l1015349 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1015147; omega) (by clear * - hs1015147; omega)
    have A1015350 := loc2t (s 2 + q)
    have w1015351 := Wc (s 2) (s 2 + q) (by ring)
    have w1015352 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015353 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 hs1015057 hs1015147; omega
    clear A1015350
    have l1015354 := L7 (0) (s 2 + q) (by clear * - hs1015353; omega) (by clear * - hs1015353; omega)
    have l1015355 := L7 (0) (s 2 + q - 1) (by clear * - hs1015353; omega) (by clear * - hs1015353; omega)
    have A1015356 := loc2t (s 3 + q)
    have w1015357 := Wc (s 3) (s 3 + q) (by ring)
    have w1015358 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1015359 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1015057 hs1015353; omega
    clear A1015356
    have l1015360 := L7 (0) (s 3 + q) (by clear * - hs1015359; omega) (by clear * - hs1015359; omega)
    have l1015361 := L7 (0) (s 3 + q - 1) (by clear * - hs1015359; omega) (by clear * - hs1015359; omega)
    have A1015362 := loc2t (s 7 + q)
    have w1015363 := Wc (s 7) (s 7 + q) (by ring)
    have w1015364 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_22_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015362 (by clear * - m6 hs1015050; omega) (by clear * - m4 m9 hlast hs1014630 hs1015133 hs1015147; omega); clear * - j0 j3 j4 j5 j8 k4 p3 p4 p5 p8 g3 g5 g8 w1015042 l1015045 w1015131 l1015134 w1015351 l1015354 w1015363 hR; omega)

theorem sub1015136 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015134 := L8 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - hs1015133; omega)
  have l1015135 := L8 (0) (s 5 + q - 1) (by clear * - hs1015133; omega) (by clear * - hs1015133; omega)
  have A1015137 := loc2u (s 9 - q)
  have w1015138 := Wc (s 9 - q) (s 9) (by ring)
  have w1015139 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1015140 : ((s 5 + 0 * K) < s 9 - q ∧ s 9 - q < (s 6 + 0 * K)) := by clear * - m9 hlast hs1015050 hs1015133; omega
  clear A1015137
  have l1015141 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - hs1015140; omega)
  have l1015142 := L5 (0) (s 9 - q - 1) (by clear * - hs1015133; omega) (by clear * - hs1015140; omega)
  exact sub1015143 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133 hs1015140

theorem sub1015482 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : s 5 + q = (s 9 + 0 * K))
    (hs1015371 : s 9 - q = (s 5 + 0 * K))
    (hs1015378 : s 6 - q = (s 2 + 0 * K))
    (hs1015419 : s 2 + q = (s 6 + 0 * K))
    (hs1015426 : s 1 + q = (s 5 + 0 * K))
    (hs1015479 : s 5 - q = (s 1 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015365 := L9 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - m5 hs1015043; omega)
  have l1015366 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015369 := Wc (s 9 - q) (s 9) (by ring)
  have w1015370 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1015372 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - m9 hlast hs1015043; omega)
  have l1015373 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015376 := Wc (s 6 - q) (s 6) (by ring)
  have w1015377 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l1015413 := L2 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - m2 hs1015378; omega)
  have l1015414 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs1015378; omega) (by clear * - hs1015378; omega)
  have w1015417 := Wc (s 2) (s 2 + q) (by ring)
  have w1015418 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1015420 := L6 (0) (s 2 + q) (by clear * - hs1015378; omega) (by clear * - m6 hs1015378; omega)
  have l1015421 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1015378; omega) (by clear * - hs1015378; omega)
  have w1015424 := Wc (s 1) (s 1 + q) (by ring)
  have w1015425 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1015473 := L5 (0) (s 1 + q) (by clear * - hs1015426; omega) (by clear * - m1 hs1015378; omega)
  have l1015474 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1014630; omega) (by clear * - hs1015426; omega)
  have w1015477 := Wc (s 5 - q) (s 5) (by ring)
  have w1015478 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have l1015480 := L1 (0) (s 5 - q) (by clear * - hs1015426; omega) (by clear * - m5 hs1015378; omega)
  have l1015481 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1014630; omega) (by clear * - hs1015426; omega)
  have A1015483 := loc2t (s 3 + q)
  have w1015484 := Wc (s 3) (s 3 + q) (by ring)
  have w1015485 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1015486 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1015057 hs1015378; omega
  clear A1015483
  rcases hs1015486 with hs1015486 | hs1015486 | hs1015486
  ·
    have l1015487 := L6 (0) (s 3 + q) (by clear * - hs1015486; omega) (by clear * - hs1015486; omega)
    have l1015488 := L6 (0) (s 3 + q - 1) (by clear * - hs1015486; omega) (by clear * - hs1015486; omega)
    have A1015489 := loc2t (s 8 + q)
    have w1015490 := Wc (s 8) (s 8 + q) (by ring)
    have w1015491 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1015492 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by have hR := rT_23_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015489 (by clear * - hA m1 hs1014630 hs1015050 hs1015057 hs1015378; omega) (by clear * - m8 m9 hlast hs1014630; omega); rcases hR with hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p8 g1 g3 g7 w1014629 l1015031 w1015484 l1015487 w1015491 hR; omega); (next => clear * - hR; omega); (next => clear * - hB hs1014630 hs1015050 hs1015057 hs1015378 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w1015484 l1015487 w1015491 hR; omega); (next => clear * - j3 j7 p3 p7 p8 g3 g7 w1015484 l1015487 w1015491 hR; omega); (next => clear * - hR; omega)
    clear A1015489
    rcases hs1015492 with hs1015492 | hs1015492
    ·
      have l1015493 := L1 (1) (s 8 + q) (by clear * - hs1015492; omega) (by clear * - hs1015492; omega)
      have l1015494 := L1 (1) (s 8 + q - 1) (by clear * - hs1015492; omega) (by clear * - hs1015492; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p9 p0 g1 g9 w1014629 l1015031 w1015041 l1015044 w1015484 l1015487 w1015490 l1015493; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015120 w1015490 l1015493; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015376 l1015413 w1015484 l1015487 w1015490 l1015493; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015376 l1015413 w1015484 l1015487; omega
      have e4 : v 4 = -1 := by clear * - j2 j4 p2 p4 g2 g4 w1015055 l1015120 w1015376 l1015413 w1015484 l1015487 w1015490 l1015493; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015055 l1015120 w1015377 l1015414 w1015490 l1015493; omega
      have e6 : v 6 = -1 := by clear * - j0 j6 k6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015377 l1015414 w1015484 l1015487 w1015490 l1015493; omega
      have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015484 l1015487; omega
      have e8 : v 8 = -1 := by clear * - j2 j8 p2 p4 p8 g2 g8 w1015056 l1015121 w1015376 l1015413 w1015484 l1015487 w1015490 l1015493; omega
      have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015490 l1015493; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015495 := L3 (1) (s 8 + q) (by clear * - hs1015492; omega) (by clear * - hs1015492; omega)
      have l1015496 := L3 (1) (s 8 + q - 1) (by clear * - hs1015492; omega) (by clear * - hs1015492; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014629 l1015031 w1015041 l1015044 w1015484 l1015487; omega) with h1015497 | h1015497
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p6 p9 p0 g3 g9 w1015042 l1015045 w1015377 l1015414 w1015490 l1015495 h1015497; omega
        have e1 : v 1 = 1 := by clear * - h1015497; omega
        have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 g2 w1014629 l1015031 w1015376 l1015413 w1015484 l1015487 h1015497; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015376 l1015413 w1015484 l1015487; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1015055 l1015120 w1015490 l1015495; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p5 p6 g3 g5 w1014629 l1015031 w1015055 l1015120 w1015377 l1015414 w1015490 l1015495 h1015497; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 j6 k6 p1 g6 w1014629 l1015031 w1015377 l1015414 w1015484 l1015487 h1015497; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015484 l1015487; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015121 w1015490 l1015495; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1014629 l1015031 w1015490 l1015495; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1014629 l1015031 w1015042 l1015045 w1015055 l1015120 w1015490 l1015495; omega) with h1015498 | h1015498
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g3 w1014629 l1015031 w1015041 l1015044 w1015484 l1015487 h1015497; omega
          have e1 : v 1 = 2 := by clear * - h1015497; omega
          have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g3 w1014629 l1015031 w1015041 l1015044 w1015484 l1015487 h1015497; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015376 l1015413 w1015484 l1015487; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1015055 l1015120 w1015490 l1015495; omega
          have e5 : v 5 = 1 := by clear * - h1015498; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 j2 j3 j5 j6 k2 p1 p2 p3 p5 p6 g3 g6 w1014628 w1014629 l1015030 l1015031 w1015484 l1015487 h1015497 h1015498; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015484 l1015487; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015121 w1015490 l1015495; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1014629 l1015031 w1015490 l1015495; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g3 w1014629 l1015031 w1015041 l1015044 w1015484 l1015487 h1015497; omega
          have e1 : v 1 = 2 := by clear * - h1015497; omega
          have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g3 w1014629 l1015031 w1015041 l1015044 w1015484 l1015487 h1015497; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015376 l1015413 w1015484 l1015487; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1015055 l1015120 w1015490 l1015495; omega
          have e5 : v 5 = 2 := by clear * - h1015498; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j2 j3 j5 j6 k2 p1 p2 p3 p5 p6 g3 w1014628 w1014629 l1015030 l1015031 w1015041 l1015044 w1015055 l1015120 w1015484 l1015487 w1015490 l1015495 h1015497 h1015498; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015484 l1015487; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015121 w1015490 l1015495; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1014629 l1015031 w1015490 l1015495; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T21
  ·
    have l1015499 := L7 (0) (s 3 + q) (by clear * - hs1015486; omega) (by clear * - m3 hs1015057; omega)
    have l1015500 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1015378; omega) (by clear * - hs1015486; omega)
    have A1015501 := loc2u (s 7 - q)
    have w1015502 := Wc (s 7 - q) (s 7) (by ring)
    have w1015503 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs1015504 : s 7 - q = (s 3 + 0 * K) := by clear * - hs1015486; omega
    clear A1015501
    have l1015505 := L3 (0) (s 7 - q) (by clear * - hs1015486; omega) (by clear * - m7 hs1015057; omega)
    have l1015506 := L2 (0) (s 7 - q - 1) (by clear * - m6 hs1015378; omega) (by clear * - hs1015486; omega)
    have A1015507 := loc2t (s 7 + q)
    have w1015508 := Wc (s 7) (s 7 + q) (by ring)
    have w1015509 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1015510 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015507 (by clear * - m6 hs1015043; omega) (by clear * - hq1 hs1015486; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w1015508 w1015509 hR; omega); (next => clear * - hR; omega)
    clear A1015507
    rcases hs1015510 with hs1015510 | hs1015510 | hs1015510 | hs1015510
    ·
      have l1015511 := L0 (1) (s 7 + q) (by clear * - hs1015510; omega) (by clear * - hs1015510; omega)
      have l1015512 := L0 (1) (s 7 + q - 1) (by clear * - hs1015510; omega) (by clear * - hs1015510; omega)
      have A1015513 := loc2t (s 8 + q)
      have w1015514 := Wc (s 8) (s 8 + q) (by ring)
      have w1015515 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1015516 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_23_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015513 (by clear * - hA m1 hs1014630 hs1015043 hs1015057 hs1015378; omega) (by clear * - m8 m9 hlast hs1014630; omega); rcases hR with hR | hR | hR | hR | hR | hR; (next => clear * - j1 j8 p1 p8 g1 g8 w1015508 l1015511 w1015514 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w1015508 l1015511 w1015514 hR; omega); (next => clear * - hB hs1014630 hs1015043 hs1015057 hs1015378 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 g3 g8 w1015514 w1015515 hR; omega); (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p8 g1 g3 g8 w1014629 l1015031 w1015508 l1015511 w1015514 hR; omega)
      clear A1015513
      have l1015517 := L2 (1) (s 8 + q) (by clear * - hs1015516; omega) (by clear * - hs1015516; omega)
      have l1015518 := L2 (1) (s 8 + q - 1) (by clear * - hs1015516; omega) (by clear * - hs1015516; omega)
      have A1015519 := loc2t (s 9 + q)
      have w1015520 := Wc (s 9) (s 9 + q) (by ring)
      have w1015521 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015519 (by clear * - hs1014630 hs1015043 hs1015057 hs1015133 hs1015378 hs1015426 hs1015486 hs1015510 hs1015516; omega) (by clear * - m9 hlast hs1014630; omega); clear * - j3 j8 p3 p9 g3 g8 w1015515 l1015518 w1015521 hR; omega)
    ·
      have l1015522 := L1 (1) (s 7 + q) (by clear * - hs1015510; omega) (by clear * - m1 hs1015510; omega)
      have l1015523 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015043; omega) (by clear * - hs1015510; omega)
      have A1015524 := loc2u (s 1 - q)
      have w1015525 := Wc (s 1 - q) (s 1) (by ring)
      have w1015526 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs1015527 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1015510; omega
      clear A1015524
      have l1015528 := L7 (-1) (s 1 - q) (by clear * - hs1015510; omega) (by clear * - m7 hs1015510; omega)
      have l1015529 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1015043; omega) (by clear * - hs1015510; omega)
      have A1015530 := loc2u (s 2 - q)
      have w1015531 := Wc (s 2 - q) (s 2) (by ring)
      have w1015532 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1015533 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) ∨ ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_16_19 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015530 (by clear * - m1 hs1015527; omega) (by clear * - hA m8 hs1014630 hs1015050 hs1015057 hs1015378; omega); rcases hR with hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hB hs1014630 hs1015050 hs1015057 hs1015378 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j9 p9 g2 g9 w1015531 w1015532 hR; omega)
      clear A1015530
      rcases hs1015533 with hs1015533 | hs1015533
      ·
        have l1015534 := L7 (-1) (s 2 - q) (by clear * - hs1015533; omega) (by clear * - hs1015533; omega)
        have l1015535 := L7 (-1) (s 2 - q - 1) (by clear * - hs1015533; omega) (by clear * - hs1015533; omega)
        have A1015536 := loc2t (s 8 + q)
        have w1015537 := Wc (s 8) (s 8 + q) (by ring)
        have w1015538 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
        have hs1015539 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015536 (by clear * - hs1015533; omega) (by clear * - m8 m9 hlast hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w1015531 l1015534 w1015537 hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w1015531 l1015534 w1015537 hR; omega)
        clear A1015536
        have l1015540 := L2 (1) (s 8 + q) (by clear * - hs1015533; omega) (by clear * - hs1015539; omega)
        have l1015541 := L2 (1) (s 8 + q - 1) (by clear * - hs1015533; omega) (by clear * - hs1015539; omega)
        rcases (show v 0 = -3 ∨ v 0 = -2 from by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g5 g7 w1014629 l1015031 w1015041 l1015044 w1015056 l1015121 w1015376 l1015413 w1015531 l1015534; omega) with h1015542 | h1015542
        ·
          have e0 : v 0 = -3 := by clear * - h1015542; omega
          have e1 : v 1 = 2 := by clear * - j0 j1 p1 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015508 l1015522 w1015531 l1015534 h1015542; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015508 l1015522 w1015531 l1015534; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015531 l1015534; omega
          have e4 : v 4 = -2 := by clear * - j0 j4 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 w1015531 l1015534 w1015537 l1015540 h1015542; omega
          have e5 : v 5 = 2 := by clear * - j0 j5 p5 p6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015508 l1015522 w1015531 l1015534 w1015537 l1015540 h1015542; omega
          have e6 : v 6 = -2 := by clear * - j0 j6 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015508 l1015522 w1015531 l1015534 h1015542; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015413 w1015531 l1015534; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1015531 l1015534 w1015537 l1015540; omega
          have e9 : v 9 = 2 := by clear * - j0 j9 p4 p9 p0 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 w1015531 l1015534 w1015537 l1015540 h1015542; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T0
        ·
          rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015413 w1015508 l1015522 w1015531 l1015534; omega) with h1015543 | h1015543
          ·
            rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - k4 g4 h1015542; omega) with h1015544 | h1015544
            ·
              have e0 : v 0 = -2 := by clear * - h1015542; omega
              have e1 : v 1 = 1 := by clear * - h1015543; omega
              have e2 : v 2 = -1 := by clear * - j0 j1 j2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015121 w1015531 l1015534 h1015542 h1015543; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015531 l1015534; omega
              have e4 : v 4 = -2 := by clear * - h1015544; omega
              have e5 : v 5 = 2 := by clear * - j0 j1 j2 j4 j5 j6 j7 k6 p1 p2 p5 p6 p7 g2 g7 w1014628 l1015030 w1015042 l1015045 w1015056 l1015121 w1015531 l1015534 h1015542 h1015543 h1015544; omega
              have e6 : v 6 = -2 := by clear * - j0 j1 j2 j6 j7 k6 p1 p2 p6 p7 g2 g7 w1015042 l1015045 w1015531 l1015534 h1015542 h1015543; omega
              have e7 : v 7 = 1 := by clear * - j1 j2 j7 p1 p2 p7 g2 g7 w1015041 l1015044 w1015531 l1015534 h1015543; omega
              have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1015531 l1015534 w1015537 l1015540; omega
              have e9 : v 9 = 2 := by clear * - j0 j1 j2 j4 j9 p1 p2 p9 p0 g2 w1014628 l1015030 w1015055 w1015056 l1015120 l1015121 w1015531 l1015534 w1015537 l1015540 h1015542 h1015543 h1015544; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T3
            ·
              have e0 : v 0 = -2 := by clear * - h1015542; omega
              have e1 : v 1 = 1 := by clear * - h1015543; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015508 l1015522 w1015531 l1015534; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015531 l1015534; omega
              have e4 : v 4 = -1 := by clear * - h1015544; omega
              have e5 : v 5 = 1 := by clear * - j0 j1 j4 j5 p1 p4 p5 p6 g5 w1014629 l1015031 w1015377 l1015414 h1015542 h1015543 h1015544; omega
              have e6 : v 6 = -2 := by clear * - j0 j1 j2 j6 j7 k6 p1 p2 p6 p7 g2 g7 w1015042 l1015045 w1015531 l1015534 h1015542 h1015543; omega
              have e7 : v 7 = 1 := by clear * - j1 j2 j7 p1 p2 p7 g2 g7 w1015041 l1015044 w1015531 l1015534 h1015543; omega
              have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1015531 l1015534 w1015537 l1015540; omega
              have e9 : v 9 = 2 := by clear * - j0 j1 j2 j7 j8 j9 p1 p2 p7 p8 p9 p0 g2 g7 g8 w1015041 l1015044 w1015531 l1015534 w1015537 l1015540 h1015542 h1015543; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
          ·
            rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j0 j1 j3 j4 j5 k4 p1 p3 p4 p5 g3 g5 w1015042 l1015045 w1015508 l1015522 w1015531 l1015534 h1015542 h1015543; omega) with h1015545 | h1015545
            ·
              have e0 : v 0 = -2 := by clear * - h1015542; omega
              have e1 : v 1 = 2 := by clear * - h1015543; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015508 l1015522 w1015531 l1015534; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015531 l1015534; omega
              have e4 : v 4 = -2 := by clear * - j1 j3 j4 k4 p1 p3 p4 g3 w1014628 l1015030 w1015508 l1015522 w1015531 l1015534 h1015542 h1015543; omega
              have e5 : v 5 = 1 := by clear * - h1015545; omega
              have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 g6 w1014628 l1015030 w1015376 l1015413 w1015508 l1015522 w1015531 l1015534 h1015543 h1015545; omega
              have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015413 w1015531 l1015534; omega
              have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1015531 l1015534 w1015537 l1015540; omega
              have e9 : v 9 = 1 := by clear * - j0 j1 j9 p1 p9 p0 g9 w1015508 l1015522 w1015531 l1015534 w1015537 l1015540 h1015542 h1015543; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
            ·
              have e0 : v 0 = -2 := by clear * - h1015542; omega
              have e1 : v 1 = 2 := by clear * - h1015543; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015508 l1015522 w1015531 l1015534; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015531 l1015534; omega
              have e4 : v 4 = -2 := by clear * - j1 j3 j4 k4 p1 p3 p4 g3 w1014628 l1015030 w1015508 l1015522 w1015531 l1015534 h1015542 h1015543; omega
              have e5 : v 5 = 2 := by clear * - h1015545; omega
              have e6 : v 6 = -2 := by clear * - j1 j3 j4 j5 j6 k4 k6 p1 p3 p4 p5 p6 g3 w1015041 l1015044 w1015508 l1015522 w1015531 l1015534 h1015542 h1015543 h1015545; omega
              have e7 : v 7 = 1 := by clear * - j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g7 w1015531 l1015534 h1015542 h1015545; omega
              have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1015531 l1015534 w1015537 l1015540; omega
              have e9 : v 9 = 1 := by clear * - j0 j1 j9 p1 p9 p0 g9 w1015508 l1015522 w1015531 l1015534 w1015537 l1015540 h1015542 h1015543; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T26
      ·
        have l1015546 := L8 (-1) (s 2 - q) (by clear * - hs1015533; omega) (by clear * - hs1015533; omega)
        have l1015547 := L8 (-1) (s 2 - q - 1) (by clear * - hs1015533; omega) (by clear * - hs1015533; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p2 p3 p6 g3 w1014629 l1015031 w1015042 l1015045 w1015377 l1015414 w1015531 w1015532 l1015546 l1015547; omega) with h1015548 | h1015548
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p2 p6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547; omega) with h1015549 | h1015549
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 p2 p6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547 h1015549; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015532 l1015547; omega
            have e2 : v 2 = -1 := by clear * - j2 g2 w1015531 w1015532 l1015546 l1015547; omega
            have e3 : v 3 = 1 := by clear * - h1015548; omega
            have e4 : v 4 = -1 := by clear * - j2 j3 j4 p3 p4 g2 g4 w1015055 l1015120 w1015532 l1015547 h1015548; omega
            have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547; omega
            have e6 : v 6 = -2 := by clear * - h1015549; omega
            have e7 : v 7 = 2 := by clear * - j6 j7 j8 p2 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015120 w1015377 l1015414 w1015508 l1015522 w1015532 l1015547 h1015549; omega
            have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015508 l1015522 w1015532 l1015547; omega
            have e9 : v 9 = 1 := by clear * - j9 p2 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015532 l1015547; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015532 l1015547; omega
            have e2 : v 2 = -1 := by clear * - j2 g2 w1015531 w1015532 l1015546 l1015547; omega
            have e3 : v 3 = 1 := by clear * - h1015548; omega
            have e4 : v 4 = -1 := by clear * - j2 j3 j4 p3 p4 g2 g4 w1015055 l1015120 w1015532 l1015547 h1015548; omega
            have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547; omega
            have e6 : v 6 = -1 := by clear * - h1015549; omega
            have e7 : v 7 = 1 := by clear * - j5 j6 j7 p2 p5 p6 p7 g5 g7 w1015055 l1015120 w1015508 l1015522 w1015532 l1015547 h1015549; omega
            have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015508 l1015522 w1015532 l1015547; omega
            have e9 : v 9 = 1 := by clear * - j9 p2 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015532 l1015547; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p2 p6 g6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547; omega) with h1015550 | h1015550
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 p2 p6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547 h1015550; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015532 l1015547; omega
            have e2 : v 2 = -1 := by clear * - j2 g2 w1015531 w1015532 l1015546 l1015547; omega
            have e3 : v 3 = 2 := by clear * - h1015548; omega
            have e4 : v 4 = -2 := by clear * - j2 j3 j4 j6 p2 p3 p4 g2 w1014628 l1015030 w1015041 l1015044 w1015055 l1015120 w1015377 l1015414 w1015531 w1015532 l1015546 l1015547 h1015548 h1015550; omega
            have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547; omega
            have e6 : v 6 = -2 := by clear * - h1015550; omega
            have e7 : v 7 = 2 := by clear * - j3 j6 j7 p2 p3 p4 p7 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015120 l1015121 w1015377 l1015414 w1015508 l1015522 w1015531 w1015532 l1015546 l1015547 h1015548 h1015550; omega
            have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015508 l1015522 w1015532 l1015547; omega
            have e9 : v 9 = 1 := by clear * - j9 p2 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015532 l1015547; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T13
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p2 p3 p6 g1 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015531 w1015532 l1015546 l1015547 h1015548; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015120 w1015532 l1015547; omega
            have e2 : v 2 = -1 := by clear * - j2 g2 w1015531 w1015532 l1015546 l1015547; omega
            have e3 : v 3 = 2 := by clear * - h1015548; omega
            have e4 : v 4 = -2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 w1014628 l1015030 w1015055 l1015120 w1015531 w1015532 l1015546 l1015547 h1015548; omega
            have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015120 w1015377 l1015414 w1015532 l1015547; omega
            have e6 : v 6 = -1 := by clear * - h1015550; omega
            have e7 : v 7 = 1 := by clear * - j3 j6 j7 p2 p3 p6 p7 g7 w1014629 l1015031 w1015042 l1015045 w1015508 l1015522 w1015531 w1015532 l1015546 l1015547 h1015548 h1015550; omega
            have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015508 l1015522 w1015532 l1015547; omega
            have e9 : v 9 = 1 := by clear * - j9 p2 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015532 l1015547; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
    ·
      have l1015551 := L1 (1) (s 7 + q) (by clear * - hs1015510; omega) (by clear * - hs1015510; omega)
      have l1015552 := L1 (1) (s 7 + q - 1) (by clear * - hs1015510; omega) (by clear * - hs1015510; omega)
      rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p3 p6 p7 g3 w1014629 l1015031 w1015042 l1015045 w1015376 w1015377 l1015413 l1015414 w1015509 l1015552; omega) with h1015553 | h1015553
      ·
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p6 p7 g4 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552; omega) with h1015554 | h1015554
        ·
          have e0 : v 0 = -2 := by clear * - j0 k4 p6 p7 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552 h1015554; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1015041 l1015044 w1015509 l1015552; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015509 l1015552; omega
          have e3 : v 3 = 1 := by clear * - h1015553; omega
          have e4 : v 4 = -2 := by clear * - h1015554; omega
          have e5 : v 5 = 2 := by clear * - j0 j2 j3 j4 j5 k4 p2 p3 p4 p5 p6 p7 g2 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552 h1015553 h1015554; omega
          have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015509 l1015552; omega
          have e7 : v 7 = 1 := by clear * - j2 j3 j7 p2 p3 p4 g2 g7 w1015056 l1015121 w1015509 l1015552 h1015553; omega
          have e8 : v 8 = -2 := by clear * - j0 j2 j3 j4 j7 j8 k8 p2 p3 p4 p7 p8 g2 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015509 l1015552 h1015553 h1015554; omega
          have e9 : v 9 = 2 := by clear * - j0 j2 j3 j4 j7 j8 j9 k8 p2 p3 p4 p7 p8 p9 p0 g2 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015509 l1015552 h1015553 h1015554; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T5
        ·
          rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 p7 g8 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552; omega) with h1015555 | h1015555
          ·
            have e0 : v 0 = -2 := by clear * - j0 k8 p6 p7 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552 h1015555; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1015041 l1015044 w1015509 l1015552; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015509 l1015552; omega
            have e3 : v 3 = 1 := by clear * - h1015553; omega
            have e4 : v 4 = -1 := by clear * - h1015554; omega
            have e5 : v 5 = 1 := by clear * - j0 j4 j5 k8 p4 p5 p6 p7 g5 w1014629 l1015031 w1015041 l1015044 w1015377 l1015414 w1015509 l1015552 h1015554 h1015555; omega
            have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015509 l1015552; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1015508 w1015509 l1015551 l1015552; omega
            have e8 : v 8 = -2 := by clear * - h1015555; omega
            have e9 : v 9 = 2 := by clear * - j0 j4 j8 j9 k8 p4 p7 p8 p9 p0 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015508 w1015509 l1015551 l1015552 h1015554 h1015555; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T10
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j7 j8 j9 p1 p6 p7 p8 p9 p0 g1 g7 g9 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552 h1015555; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1015041 l1015044 w1015509 l1015552; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015509 l1015552; omega
            have e3 : v 3 = 1 := by clear * - h1015553; omega
            have e4 : v 4 = -1 := by clear * - h1015554; omega
            have e5 : v 5 = 1 := by clear * - j3 j4 j5 p3 p4 p5 p6 p7 g3 g5 w1015376 w1015377 l1015413 l1015414 w1015509 l1015552 h1015554; omega
            have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015509 l1015552; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1015508 w1015509 l1015551 l1015552; omega
            have e8 : v 8 = -1 := by clear * - h1015555; omega
            have e9 : v 9 = 1 := by clear * - j2 j3 j7 j8 j9 p2 p3 p8 p9 p0 g2 g7 g9 w1014629 l1015031 w1015509 l1015552 h1015553 h1015555; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 p7 g8 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552; omega) with h1015556 | h1015556
        ·
          have e0 : v 0 = -2 := by clear * - j0 k8 p6 p7 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015509 l1015552 h1015556; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1015041 l1015044 w1015509 l1015552; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015509 l1015552; omega
          have e3 : v 3 = 2 := by clear * - h1015553; omega
          have e4 : v 4 = -2 := by clear * - j0 j3 j4 j8 k4 p3 p4 p6 p7 p8 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015376 w1015377 l1015413 l1015414 w1015508 w1015509 l1015551 l1015552 h1015553 h1015556; omega
          have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p7 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015509 l1015552 h1015553; omega
          have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015509 l1015552; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1015508 w1015509 l1015551 l1015552; omega
          have e8 : v 8 = -2 := by clear * - h1015556; omega
          have e9 : v 9 = 2 := by clear * - j0 j3 j4 j8 j9 k4 p3 p4 p6 p7 p8 p9 p0 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015376 w1015377 l1015413 l1015414 w1015508 w1015509 l1015551 l1015552 h1015553 h1015556; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T14
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p3 p6 p7 g1 w1014629 l1015031 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015509 l1015552 h1015553; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1015041 l1015044 w1015509 l1015552; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015509 l1015552; omega
          have e3 : v 3 = 2 := by clear * - h1015553; omega
          have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p3 p4 p6 p7 g1 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015509 l1015552 h1015553; omega
          have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p7 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015509 l1015552 h1015553; omega
          have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015509 l1015552; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1015508 w1015509 l1015551 l1015552; omega
          have e8 : v 8 = -1 := by clear * - h1015556; omega
          have e9 : v 9 = 1 := by clear * - j3 j8 j9 p3 p4 p6 p7 p8 p9 p0 g9 w1015042 l1015045 w1015056 l1015121 w1015376 w1015377 l1015413 l1015414 w1015509 l1015552 h1015553 h1015556; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
    ·
      have l1015557 := L2 (1) (s 7 + q) (by clear * - hs1015510; omega) (by clear * - hs1015510; omega)
      have l1015558 := L2 (1) (s 7 + q - 1) (by clear * - hs1015510; omega) (by clear * - hs1015510; omega)
      have A1015559 := loc2t (s 8 + q)
      have w1015560 := Wc (s 8) (s 8 + q) (by ring)
      have w1015561 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1015562 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015559 (by clear * - m7 hs1015510; omega) (by clear * - m8 m9 hlast hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w1015508 l1015557 w1015560 hR; omega); (next => clear * - j3 j8 p3 p8 g3 g8 w1015508 l1015557 w1015560 hR; omega)
      clear A1015559
      have l1015563 := L2 (1) (s 8 + q) (by clear * - hs1015562; omega) (by clear * - hs1015562; omega)
      have l1015564 := L2 (1) (s 8 + q - 1) (by clear * - hs1015562; omega) (by clear * - hs1015562; omega)
      have A1015565 := loc2u (s 1 - q)
      have w1015566 := Wc (s 1 - q) (s 1) (by ring)
      have w1015567 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (have hR := rU_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015565 (by clear * - m0 hs1015043; omega) (by clear * - m1 hs1015510; omega); clear * - j2 j7 p2 p7 g2 g7 w1015508 l1015557 w1015566 hR; omega)
  ·
    have l1015568 := L7 (0) (s 3 + q) (by clear * - hs1015486; omega) (by clear * - hs1015486; omega)
    have l1015569 := L7 (0) (s 3 + q - 1) (by clear * - hs1015486; omega) (by clear * - hs1015486; omega)
    have A1015570 := loc2t (s 8 + q)
    have w1015571 := Wc (s 8) (s 8 + q) (by ring)
    have w1015572 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1015573 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_23_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015570 (by clear * - hA m1 hs1014630 hs1015050 hs1015057 hs1015378; omega) (by clear * - m8 m9 hlast hs1014630; omega); rcases hR with hR | hR | hR | hR | hR | hR; (next => clear * - j2 j8 p2 p3 p8 g2 g8 w1015485 l1015569 w1015571 hR; omega); (next => clear * - j2 j8 p2 p3 p8 g2 g8 w1015485 l1015569 w1015571 hR; omega); (next => clear * - hB hs1014630 hs1015050 hs1015057 hs1015378 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1015485 l1015569 w1015571 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w1015485 l1015569 w1015571 hR; omega)
    clear A1015570
    have l1015574 := L2 (1) (s 8 + q) (by clear * - hs1015573; omega) (by clear * - hs1015573; omega)
    have l1015575 := L2 (1) (s 8 + q - 1) (by clear * - hs1015573; omega) (by clear * - hs1015573; omega)
    have A1015576 := loc2u (s 1 - q)
    have w1015577 := Wc (s 1 - q) (s 1) (by ring)
    have w1015578 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1015579 : s 1 - q = (s 7 - 1 * K) ∨ ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015576 (by clear * - m0 hs1015043; omega) (by clear * - m1 hs1015573; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j7 p2 p3 p7 g2 g7 w1015485 l1015569 w1015577 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1015576
    rcases hs1015579 with hs1015579 | hs1015579
    ·
      have l1015580 := L7 (-1) (s 1 - q) (by clear * - hs1015579; omega) (by clear * - m1 hs1015573; omega)
      have l1015581 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1015579; omega) (by clear * - hs1015579; omega)
      rcases (show v 0 = -3 ∨ v 0 = -2 from by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 g3 g5 g7 w1014629 l1015031 w1015041 l1015044 w1015056 l1015121 w1015376 l1015413 w1015485 l1015569; omega) with h1015582 | h1015582
      ·
        have e0 : v 0 = -3 := by clear * - h1015582; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 p1 p3 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015485 l1015569 w1015577 l1015580 h1015582; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015485 l1015569 w1015577 l1015580; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015121 w1015485 l1015569; omega
        have e4 : v 4 = -2 := by clear * - j0 j4 p3 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 w1015485 l1015569 w1015571 l1015574 h1015582; omega
        have e5 : v 5 = 2 := by clear * - j0 j5 p3 p5 p6 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015485 l1015569 w1015571 l1015574 w1015577 l1015580 h1015582; omega
        have e6 : v 6 = -2 := by clear * - j0 j6 p3 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015485 l1015569 w1015577 l1015580 h1015582; omega
        have e7 : v 7 = 1 := by clear * - j7 p3 p7 g7 w1015376 l1015413 w1015485 l1015569; omega
        have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1015485 l1015569 w1015571 l1015574; omega
        have e9 : v 9 = 2 := by clear * - j0 j9 p3 p4 p9 p0 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 w1015485 l1015569 w1015571 l1015574 h1015582; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T0
      ·
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 p3 g1 w1015041 l1015044 w1015376 l1015413 w1015485 l1015569 w1015577 l1015580; omega) with h1015583 | h1015583
        ·
          rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - k4 g4 h1015582; omega) with h1015584 | h1015584
          ·
            have e0 : v 0 = -2 := by clear * - h1015582; omega
            have e1 : v 1 = 1 := by clear * - h1015583; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015485 l1015569 w1015577 l1015580; omega
            have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015121 w1015485 l1015569; omega
            have e4 : v 4 = -2 := by clear * - h1015584; omega
            have e5 : v 5 = 2 := by clear * - j0 j1 j2 j4 j5 j6 j7 k6 p1 p2 p3 p5 p6 p7 g2 g7 w1014628 l1015030 w1015042 l1015045 w1015056 l1015121 w1015485 l1015569 h1015582 h1015583 h1015584; omega
            have e6 : v 6 = -2 := by clear * - j0 j1 j2 j6 j7 k6 p1 p2 p3 p6 p7 g2 g7 w1015042 l1015045 w1015485 l1015569 h1015582 h1015583; omega
            have e7 : v 7 = 1 := by clear * - j1 j2 j7 p1 p2 p3 p7 g2 g7 w1015041 l1015044 w1015485 l1015569 h1015583; omega
            have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1015485 l1015569 w1015571 l1015574; omega
            have e9 : v 9 = 2 := by clear * - j0 j1 j2 j4 j9 p1 p2 p3 p9 p0 g2 w1014628 l1015030 w1015055 w1015056 l1015120 l1015121 w1015485 l1015569 w1015571 l1015574 h1015582 h1015583 h1015584; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T3
          ·
            have e0 : v 0 = -2 := by clear * - h1015582; omega
            have e1 : v 1 = 1 := by clear * - h1015583; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015485 l1015569 w1015577 l1015580; omega
            have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015121 w1015485 l1015569; omega
            have e4 : v 4 = -1 := by clear * - h1015584; omega
            have e5 : v 5 = 1 := by clear * - j0 j1 j4 j5 p1 p4 p5 p6 g5 w1014629 l1015031 w1015377 l1015414 h1015582 h1015583 h1015584; omega
            have e6 : v 6 = -2 := by clear * - j0 j1 j2 j6 j7 k6 p1 p2 p3 p6 p7 g2 g7 w1015042 l1015045 w1015485 l1015569 h1015582 h1015583; omega
            have e7 : v 7 = 1 := by clear * - j1 j2 j7 p1 p2 p3 p7 g2 g7 w1015041 l1015044 w1015485 l1015569 h1015583; omega
            have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1015485 l1015569 w1015571 l1015574; omega
            have e9 : v 9 = 2 := by clear * - j0 j1 j2 j7 j8 j9 p1 p2 p3 p7 p8 p9 p0 g2 g7 g8 w1015041 l1015044 w1015485 l1015569 w1015571 l1015574 h1015582 h1015583; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
        ·
          rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j0 j1 j3 j4 j5 k4 p1 p4 p5 g3 g5 w1015042 l1015045 w1015485 l1015569 w1015577 l1015580 h1015582 h1015583; omega) with h1015585 | h1015585
          ·
            have e0 : v 0 = -2 := by clear * - h1015582; omega
            have e1 : v 1 = 2 := by clear * - h1015583; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015485 l1015569 w1015577 l1015580; omega
            have e3 : v 3 = 1 := by clear * - j0 j1 j3 p1 g3 w1014629 l1015031 w1015485 l1015569 w1015577 l1015580 h1015582 h1015583; omega
            have e4 : v 4 = -2 := by clear * - j1 j3 j4 k4 p1 p4 g3 w1014628 l1015030 w1015485 l1015569 w1015577 l1015580 h1015582 h1015583; omega
            have e5 : v 5 = 1 := by clear * - h1015585; omega
            have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p3 p5 p6 g6 w1014628 l1015030 w1015376 l1015413 w1015485 l1015569 w1015577 l1015580 h1015583 h1015585; omega
            have e7 : v 7 = 1 := by clear * - j7 p3 p7 g7 w1015376 l1015413 w1015485 l1015569; omega
            have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1015485 l1015569 w1015571 l1015574; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j9 p1 p3 p9 p0 g9 w1015485 l1015569 w1015571 l1015574 w1015577 l1015580 h1015582 h1015583; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
          ·
            have e0 : v 0 = -2 := by clear * - h1015582; omega
            have e1 : v 1 = 2 := by clear * - h1015583; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015485 l1015569 w1015577 l1015580; omega
            have e3 : v 3 = 1 := by clear * - j0 j1 j3 p1 g3 w1014629 l1015031 w1015485 l1015569 w1015577 l1015580 h1015582 h1015583; omega
            have e4 : v 4 = -2 := by clear * - j1 j3 j4 k4 p1 p4 g3 w1014628 l1015030 w1015485 l1015569 w1015577 l1015580 h1015582 h1015583; omega
            have e5 : v 5 = 2 := by clear * - h1015585; omega
            have e6 : v 6 = -2 := by clear * - j1 j3 j4 j5 j6 k4 k6 p1 p4 p5 p6 g3 w1015041 l1015044 w1015485 l1015569 w1015577 l1015580 h1015582 h1015583 h1015585; omega
            have e7 : v 7 = 1 := by clear * - j3 j4 j5 j6 j7 k4 k6 p4 p5 p6 p7 g3 g7 w1015485 l1015569 h1015582 h1015585; omega
            have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1015485 l1015569 w1015571 l1015574; omega
            have e9 : v 9 = 1 := by clear * - j0 j1 j9 p1 p3 p9 p0 g9 w1015485 l1015569 w1015571 l1015574 w1015577 l1015580 h1015582 h1015583; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T26
    ·
      have l1015586 := L7 (-1) (s 1 - q) (by clear * - hs1015579; omega) (by clear * - hs1015579; omega)
      have l1015587 := L7 (-1) (s 1 - q - 1) (by clear * - hs1015579; omega) (by clear * - hs1015579; omega)
      rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p1 p4 g4 w1014629 l1015031 w1015056 l1015121 w1015578 l1015587; omega) with h1015588 | h1015588
      ·
        have e0 : v 0 = -2 := by clear * - j0 k4 p1 p4 w1014629 l1015031 w1015056 l1015121 w1015578 l1015587 h1015588; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1015577 w1015578 l1015586 l1015587; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015485 l1015569 w1015577 l1015586; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015121 w1015485 l1015569; omega
        have e4 : v 4 = -2 := by clear * - h1015588; omega
        have e5 : v 5 = 2 := by clear * - j0 j4 j5 j6 j7 k4 k6 p1 p4 p5 p6 p7 g7 w1014629 l1015031 w1015042 l1015045 w1015056 l1015121 w1015578 l1015587 h1015588; omega
        have e6 : v 6 = -2 := by clear * - j0 j6 j7 k4 k6 p1 p4 p6 p7 g7 w1014629 l1015031 w1015042 l1015045 w1015056 l1015121 w1015578 l1015587 h1015588; omega
        have e7 : v 7 = 1 := by clear * - j7 p1 p7 g7 w1015041 l1015044 w1015578 l1015587; omega
        have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1015485 l1015569 w1015571 l1015574; omega
        have e9 : v 9 = 2 := by clear * - j0 j4 j9 k4 p1 p3 p4 p9 p0 w1014629 l1015031 w1015055 w1015056 l1015120 l1015121 w1015485 l1015569 w1015571 l1015574 w1015578 l1015587 h1015588; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T3
      ·
        have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 j6 j7 k6 p4 p5 p6 p7 g3 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015485 l1015569 h1015588; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w1015577 w1015578 l1015586 l1015587; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015485 l1015569 w1015577 l1015586; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015121 w1015485 l1015569; omega
        have e4 : v 4 = -1 := by clear * - h1015588; omega
        have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p6 g3 g5 w1014629 l1015031 w1015377 l1015414 w1015577 w1015578 l1015586 l1015587 h1015588; omega
        have e6 : v 6 = -2 := by clear * - j0 j3 j4 j5 j6 j7 k6 p4 p5 p6 p7 g3 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015485 l1015569 h1015588; omega
        have e7 : v 7 = 1 := by clear * - j7 p1 p7 g7 w1015041 l1015044 w1015578 l1015587; omega
        have e8 : v 8 = -1 := by clear * - j8 p3 p8 g8 w1015485 l1015569 w1015571 l1015574; omega
        have e9 : v 9 = 2 := by clear * - j0 j3 j4 j5 j6 j7 j8 j9 k6 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 l1015120 w1015485 l1015569 h1015588; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7

theorem sub1015475 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : s 5 + q = (s 9 + 0 * K))
    (hs1015371 : s 9 - q = (s 5 + 0 * K))
    (hs1015378 : s 6 - q = (s 2 + 0 * K))
    (hs1015419 : s 2 + q = (s 6 + 0 * K))
    (hs1015426 : s 1 + q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015365 := L9 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - m5 hs1015043; omega)
  have l1015366 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015369 := Wc (s 9 - q) (s 9) (by ring)
  have w1015370 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1015372 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - m9 hlast hs1015043; omega)
  have l1015373 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015376 := Wc (s 6 - q) (s 6) (by ring)
  have w1015377 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l1015413 := L2 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - m2 hs1015378; omega)
  have l1015414 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs1015378; omega) (by clear * - hs1015378; omega)
  have w1015417 := Wc (s 2) (s 2 + q) (by ring)
  have w1015418 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1015420 := L6 (0) (s 2 + q) (by clear * - hs1015378; omega) (by clear * - m6 hs1015378; omega)
  have l1015421 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1015378; omega) (by clear * - hs1015378; omega)
  have w1015424 := Wc (s 1) (s 1 + q) (by ring)
  have w1015425 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l1015473 := L5 (0) (s 1 + q) (by clear * - hs1015426; omega) (by clear * - m1 hs1015378; omega)
  have l1015474 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1014630; omega) (by clear * - hs1015426; omega)
  have A1015476 := loc2u (s 5 - q)
  have w1015477 := Wc (s 5 - q) (s 5) (by ring)
  have w1015478 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
  have hs1015479 : s 5 - q = (s 1 + 0 * K) := by clear * - hs1015426; omega
  clear A1015476
  have l1015480 := L1 (0) (s 5 - q) (by clear * - hs1015426; omega) (by clear * - m5 hs1015378; omega)
  have l1015481 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1014630; omega) (by clear * - hs1015426; omega)
  exact sub1015482 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133 hs1015371 hs1015378 hs1015419 hs1015426 hs1015479

theorem sub1015422 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : s 5 + q = (s 9 + 0 * K))
    (hs1015371 : s 9 - q = (s 5 + 0 * K))
    (hs1015378 : s 6 - q = (s 2 + 0 * K))
    (hs1015419 : s 2 + q = (s 6 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015365 := L9 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - m5 hs1015043; omega)
  have l1015366 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015369 := Wc (s 9 - q) (s 9) (by ring)
  have w1015370 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1015372 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - m9 hlast hs1015043; omega)
  have l1015373 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015376 := Wc (s 6 - q) (s 6) (by ring)
  have w1015377 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l1015413 := L2 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - m2 hs1015378; omega)
  have l1015414 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs1015378; omega) (by clear * - hs1015378; omega)
  have w1015417 := Wc (s 2) (s 2 + q) (by ring)
  have w1015418 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have l1015420 := L6 (0) (s 2 + q) (by clear * - hs1015378; omega) (by clear * - m6 hs1015378; omega)
  have l1015421 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1015378; omega) (by clear * - hs1015378; omega)
  have A1015423 := loc2t (s 1 + q)
  have w1015424 := Wc (s 1) (s 1 + q) (by ring)
  have w1015425 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1015426 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015423 (by clear * - m0 hs1014630; omega) (by clear * - m1 hs1015378; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1015042 l1015045 w1015425 hR; omega)
  clear A1015423
  rcases hs1015426 with hs1015426 | hs1015426
  ·
    have l1015427 := L4 (0) (s 1 + q) (by clear * - hs1015426; omega) (by clear * - hs1015426; omega)
    have l1015428 := L4 (0) (s 1 + q - 1) (by clear * - hs1015426; omega) (by clear * - hs1015426; omega)
    have A1015429 := loc2t (s 3 + q)
    have w1015430 := Wc (s 3) (s 3 + q) (by ring)
    have w1015431 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1015432 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1015057 hs1015378; omega
    clear A1015429
    rcases hs1015432 with hs1015432 | hs1015432 | hs1015432
    ·
      have l1015433 := L6 (0) (s 3 + q) (by clear * - hs1015432; omega) (by clear * - hs1015432; omega)
      have l1015434 := L6 (0) (s 3 + q - 1) (by clear * - hs1015432; omega) (by clear * - hs1015432; omega)
      rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427; omega) with h1015435 | h1015435
      ·
        have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427 h1015435; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 w1014629 l1015030 l1015031 w1015376 l1015413 w1015424 l1015427 w1015430 l1015433; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015376 l1015413 w1015430 l1015433; omega
        have e4 : v 4 = -1 := by clear * - j2 j4 p2 p4 g2 g4 w1015376 l1015413 w1015424 l1015427 w1015430 l1015433; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 g6 w1014628 w1014629 l1015030 l1015031 w1015377 l1015414 w1015424 l1015427 w1015430 l1015433; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015430 l1015433; omega
        have e8 : v 8 = -2 := by clear * - h1015435; omega
        have e9 : v 9 = 2 := by clear * - j0 j2 j8 j9 k8 p2 p4 p8 p9 p0 g2 w1014629 l1015031 w1015041 l1015044 w1015055 w1015056 l1015120 l1015121 w1015376 l1015413 w1015424 l1015427 w1015430 l1015433 h1015435; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T10
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j4 j7 j8 j9 p1 p4 p7 p8 p9 p0 g1 g4 g7 g9 w1014629 l1015031 w1015041 l1015044 w1015424 l1015427 w1015430 l1015433 h1015435; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 w1014629 l1015030 l1015031 w1015376 l1015413 w1015424 l1015427 w1015430 l1015433; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015376 l1015413 w1015430 l1015433; omega
        have e4 : v 4 = -1 := by clear * - j2 j4 p2 p4 g2 g4 w1015376 l1015413 w1015424 l1015427 w1015430 l1015433; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 g6 w1014628 w1014629 l1015030 l1015031 w1015377 l1015414 w1015424 l1015427 w1015430 l1015433; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015430 l1015433; omega
        have e8 : v 8 = -1 := by clear * - h1015435; omega
        have e9 : v 9 = 1 := by clear * - j7 j8 j9 p7 p8 p9 p0 g7 g9 w1014629 l1015031 w1015430 l1015433 h1015435; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015436 := L7 (0) (s 3 + q) (by clear * - hs1015432; omega) (by clear * - m3 hs1015057; omega)
      have l1015437 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1015378; omega) (by clear * - hs1015432; omega)
      have A1015438 := loc2t (s 7 + q)
      have w1015439 := Wc (s 7) (s 7 + q) (by ring)
      have w1015440 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015441 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015438 (by clear * - m6 hs1015050; omega) (by clear * - m0 m5 hs1015050 hs1015426 hs1015432; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 g2 g7 w1015439 w1015440 hR; omega); (next => clear * - hR; omega)
      clear A1015438
      rcases hs1015441 with hs1015441 | hs1015441 | hs1015441 | hs1015441
      ·
        have l1015442 := L0 (1) (s 7 + q) (by clear * - hs1015441; omega) (by clear * - hs1015441; omega)
        have l1015443 := L0 (1) (s 7 + q - 1) (by clear * - hs1015441; omega) (by clear * - hs1015441; omega)
        rcases (show v 2 = -2 ∨ v 2 = -1 from by clear * - j0 k2 p6 g2 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427; omega) with h1015444 | h1015444
        ·
          have e0 : v 0 = -2 := by clear * - j0 k2 p6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427 h1015444; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
          have e2 : v 2 = -2 := by clear * - h1015444; omega
          have e3 : v 3 = 2 := by clear * - j0 j2 j3 j6 k2 k6 p2 p3 p4 p6 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015056 l1015121 w1015376 l1015413 w1015424 l1015427 w1015439 l1015442 h1015444; omega
          have e4 : v 4 = -1 := by clear * - j2 j4 p2 g4 w1015041 l1015044 w1015056 l1015121 w1015376 l1015413 w1015424 l1015427 w1015439 l1015442 h1015444; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
          have e6 : v 6 = -2 := by clear * - j0 j2 j6 k2 k6 p2 p4 p6 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015056 l1015121 w1015376 l1015413 w1015424 l1015427 w1015439 l1015442 h1015444; omega
          have e7 : v 7 = 1 := by clear * - j0 j6 j7 k6 p6 p7 g7 w1015042 l1015045 w1015439 l1015442; omega
          have e8 : v 8 = -1 := by clear * - j0 j2 j6 j8 k6 p2 p6 p8 g8 w1015042 l1015045 w1015055 l1015120 w1015376 l1015413 w1015424 l1015427 w1015439 l1015442 h1015444; omega
          have e9 : v 9 = 2 := by clear * - j0 j2 j6 j8 j9 k2 k6 p2 p4 p6 p8 p9 p0 g8 w1014629 l1015031 w1015042 l1015045 w1015055 w1015056 l1015120 l1015121 w1015376 l1015413 w1015424 l1015427 w1015439 l1015442 h1015444; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T1
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j5 j6 j7 k6 p1 p4 p5 p6 p7 g1 g5 g7 w1014629 l1015031 w1015056 l1015121 w1015424 l1015427 w1015439 l1015442; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
          have e2 : v 2 = -1 := by clear * - h1015444; omega
          have e3 : v 3 = 1 := by clear * - j1 j2 j3 p1 p2 p3 p4 g1 g3 w1015056 l1015121 w1015439 l1015442 h1015444; omega
          have e4 : v 4 = -1 := by clear * - j0 j4 k4 p6 g4 w1015042 l1015045 w1015056 l1015121 w1015377 l1015414 w1015424 l1015427 w1015439 l1015442; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j5 j6 j7 k6 p1 p4 p5 p6 p7 g1 g5 g7 w1014629 l1015031 w1015056 l1015121 w1015424 l1015427 w1015439 l1015442; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015041 l1015044 w1015439 l1015442; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p6 p8 g8 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015424 l1015427 w1015439 l1015442; omega
          have e9 : v 9 = 2 := by clear * - j0 j1 j5 j6 j7 j8 j9 k6 p1 p4 p5 p6 p7 p8 p9 p0 g1 g5 g7 g8 w1014629 l1015031 w1015055 w1015056 l1015120 l1015121 w1015424 l1015427 w1015439 l1015442; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
      ·
        have l1015445 := L1 (1) (s 7 + q) (by clear * - hs1015441; omega) (by clear * - m1 hs1015441; omega)
        have l1015446 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015043; omega) (by clear * - hs1015441; omega)
        have A1015447 := loc2u (s 1 - q)
        have w1015448 := Wc (s 1 - q) (s 1) (by ring)
        have w1015449 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs1015450 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1015441; omega
        clear A1015447
        have l1015451 := L7 (-1) (s 1 - q) (by clear * - hs1015441; omega) (by clear * - m7 hs1015450; omega)
        have l1015452 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1015441; omega) (by clear * - hs1015450; omega)
        have A1015453 := loc2u (s 2 - q)
        have w1015454 := Wc (s 2 - q) (s 2) (by ring)
        have w1015455 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        have hs1015456 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) ∨ ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by clear * - hA hB m5 hs1014630 hs1015043 hs1015057 hs1015133 hs1015378 hs1015426 hs1015441; omega
        clear A1015453
        rcases hs1015456 with hs1015456 | hs1015456
        ·
          have l1015457 := L7 (-1) (s 2 - q) (by clear * - hs1015456; omega) (by clear * - hs1015456; omega)
          have l1015458 := L7 (-1) (s 2 - q - 1) (by clear * - hs1015456; omega) (by clear * - hs1015456; omega)
          have e0 : v 0 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p4 p5 p6 p7 g2 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015056 l1015121 w1015424 l1015427 w1015454 l1015457; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
          have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w1014628 w1014629 l1015030 l1015031 w1015056 l1015121 w1015424 l1015427 w1015454 l1015457; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015454 l1015457; omega
          have e4 : v 4 = -1 := by clear * - j2 j4 p2 g2 g4 w1015056 l1015121 w1015424 l1015427 w1015454 l1015457; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
          have e6 : v 6 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p4 p5 p6 p7 g2 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015056 l1015121 w1015424 l1015427 w1015454 l1015457; omega
          have e7 : v 7 = 1 := by clear * - j2 j7 p2 p7 g2 g7 w1014628 l1015030 w1015041 l1015044 w1015424 l1015427 w1015454 l1015457; omega
          have e8 : v 8 = -1 := by clear * - j2 j8 p2 p8 g2 g8 w1015055 l1015120 w1015424 l1015427 w1015454 l1015457; omega
          have e9 : v 9 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k6 p2 p4 p5 p6 p7 p8 p9 p0 g2 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 w1015424 l1015427 w1015454 l1015457; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
        ·
          have l1015459 := L8 (-1) (s 2 - q) (by clear * - hs1015456; omega) (by clear * - hs1015456; omega)
          have l1015460 := L8 (-1) (s 2 - q - 1) (by clear * - hs1015456; omega) (by clear * - hs1015456; omega)
          rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p2 p3 p6 g3 w1014629 l1015031 w1015042 l1015045 w1015377 l1015414 w1015454 w1015455 l1015459 l1015460; omega) with h1015461 | h1015461
          ·
            rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p6 g6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427; omega) with h1015462 | h1015462
            ·
              have e0 : v 0 = -2 := by clear * - j0 k6 p6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427 h1015462; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
              have e2 : v 2 = -1 := by clear * - j2 g2 w1015454 w1015455 l1015459 l1015460; omega
              have e3 : v 3 = 1 := by clear * - h1015461; omega
              have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015424 l1015427 h1015461; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
              have e6 : v 6 = -2 := by clear * - h1015462; omega
              have e7 : v 7 = 2 := by clear * - j2 j3 j6 j7 j8 p2 p3 p4 p7 p8 g2 g8 w1014628 l1015030 w1015041 l1015044 w1015056 l1015121 w1015377 l1015414 w1015424 l1015427 w1015455 l1015460 h1015461 h1015462; omega
              have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015439 l1015445 w1015455 l1015460; omega
              have e9 : v 9 = 1 := by clear * - j2 j3 j9 p3 p9 p0 g2 g9 w1014629 l1015031 w1015455 l1015460 h1015461; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015455 l1015460; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
              have e2 : v 2 = -1 := by clear * - j2 g2 w1015454 w1015455 l1015459 l1015460; omega
              have e3 : v 3 = 1 := by clear * - h1015461; omega
              have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015424 l1015427 h1015461; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
              have e6 : v 6 = -1 := by clear * - h1015462; omega
              have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 g5 g7 w1015424 l1015427 w1015439 l1015445 h1015462; omega
              have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015439 l1015445 w1015455 l1015460; omega
              have e9 : v 9 = 1 := by clear * - j9 p2 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015455 l1015460; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
          ·
            rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p6 g6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427; omega) with h1015463 | h1015463
            ·
              have e0 : v 0 = -2 := by clear * - j0 k6 p6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427 h1015463; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
              have e2 : v 2 = -1 := by clear * - j2 g2 w1015454 w1015455 l1015459 l1015460; omega
              have e3 : v 3 = 2 := by clear * - h1015461; omega
              have e4 : v 4 = -2 := by clear * - j2 j3 j4 j6 p2 p3 p4 g2 w1014628 l1015030 w1015041 l1015044 w1015377 l1015414 w1015424 l1015427 w1015454 w1015455 l1015459 l1015460 h1015461 h1015463; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
              have e6 : v 6 = -2 := by clear * - h1015463; omega
              have e7 : v 7 = 2 := by clear * - j3 j6 j7 p2 p3 p4 p7 w1014628 l1015030 w1015041 l1015044 w1015056 l1015121 w1015377 l1015414 w1015424 l1015427 w1015439 l1015445 w1015454 w1015455 l1015459 l1015460 h1015461 h1015463; omega
              have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015439 l1015445 w1015455 l1015460; omega
              have e9 : v 9 = 1 := by clear * - j9 p2 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015455 l1015460; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T13
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p2 p3 p6 g1 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015454 w1015455 l1015459 l1015460 h1015461; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
              have e2 : v 2 = -1 := by clear * - j2 g2 w1015454 w1015455 l1015459 l1015460; omega
              have e3 : v 3 = 2 := by clear * - h1015461; omega
              have e4 : v 4 = -2 := by clear * - j1 j2 j3 j4 p1 p2 p3 p4 g1 g2 w1014628 l1015030 w1015055 l1015120 w1015454 w1015455 l1015459 l1015460 h1015461; omega
              have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015120 w1015377 l1015414 w1015455 l1015460; omega
              have e6 : v 6 = -1 := by clear * - h1015463; omega
              have e7 : v 7 = 1 := by clear * - j3 j6 j7 p2 p3 p6 p7 g7 w1014629 l1015031 w1015042 l1015045 w1015439 l1015445 w1015454 w1015455 l1015459 l1015460 h1015461 h1015463; omega
              have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015439 l1015445 w1015455 l1015460; omega
              have e9 : v 9 = 1 := by clear * - j9 p2 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015414 w1015455 l1015460; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015464 := L1 (1) (s 7 + q) (by clear * - hs1015441; omega) (by clear * - hs1015441; omega)
        have l1015465 := L1 (1) (s 7 + q - 1) (by clear * - hs1015441; omega) (by clear * - hs1015441; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p3 p6 p7 g3 w1014629 l1015031 w1015042 l1015045 w1015376 w1015377 l1015413 l1015414 w1015440 l1015465; omega) with h1015466 | h1015466
        ·
          rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427; omega) with h1015467 | h1015467
          ·
            have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427 h1015467; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015440 l1015465; omega
            have e3 : v 3 = 1 := by clear * - h1015466; omega
            have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015424 l1015427 h1015466; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
            have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015440 l1015465; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1015439 w1015440 l1015464 l1015465; omega
            have e8 : v 8 = -2 := by clear * - h1015467; omega
            have e9 : v 9 = 2 := by clear * - j0 j8 j9 k8 p6 p8 p9 p0 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015424 l1015427 w1015439 l1015464 h1015467; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T10
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j7 j8 j9 p1 p6 p7 p8 p9 p0 g1 g7 g9 w1015041 w1015042 l1015044 l1015045 w1015377 l1015414 w1015440 l1015465 h1015467; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015440 l1015465; omega
            have e3 : v 3 = 1 := by clear * - h1015466; omega
            have e4 : v 4 = -1 := by clear * - j2 j3 j4 p2 p3 p4 g2 g4 w1015424 l1015427 h1015466; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
            have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015440 l1015465; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1015439 w1015440 l1015464 l1015465; omega
            have e8 : v 8 = -1 := by clear * - h1015467; omega
            have e9 : v 9 = 1 := by clear * - j7 j8 j9 p6 p8 p9 p0 g7 g9 w1015042 l1015045 w1015377 l1015414 w1015440 l1015465 h1015467; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427; omega) with h1015468 | h1015468
          ·
            have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427 h1015468; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015440 l1015465; omega
            have e3 : v 3 = 2 := by clear * - h1015466; omega
            have e4 : v 4 = -2 := by clear * - j2 j3 j4 j8 p2 p3 p4 p7 p8 g2 w1015055 l1015120 w1015376 l1015413 w1015424 l1015427 w1015439 w1015440 l1015464 l1015465 h1015466 h1015468; omega
            have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
            have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015440 l1015465; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1015439 w1015440 l1015464 l1015465; omega
            have e8 : v 8 = -2 := by clear * - h1015468; omega
            have e9 : v 9 = 2 := by clear * - j0 j8 j9 k8 p6 p8 p9 p0 w1014628 l1015030 w1015042 l1015045 w1015055 l1015120 w1015377 l1015414 w1015424 l1015427 w1015439 l1015464 h1015468; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T14
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p3 p6 p7 g1 w1014629 l1015031 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015440 l1015465 h1015466; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015376 l1015413 w1015440 l1015465; omega
            have e3 : v 3 = 2 := by clear * - h1015466; omega
            have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p3 p4 p6 p7 g1 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015440 l1015465 h1015466; omega
            have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p7 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015413 l1015414 w1015440 l1015465 h1015466; omega
            have e6 : v 6 = -1 := by clear * - j6 p7 g6 w1015377 l1015414 w1015440 l1015465; omega
            have e7 : v 7 = 1 := by clear * - j7 g7 w1015439 w1015440 l1015464 l1015465; omega
            have e8 : v 8 = -1 := by clear * - h1015468; omega
            have e9 : v 9 = 1 := by clear * - j3 j8 j9 p3 p4 p6 p7 p8 p9 p0 g9 w1015042 l1015045 w1015056 l1015121 w1015376 w1015377 l1015413 l1015414 w1015440 l1015465 h1015466 h1015468; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015469 := L2 (1) (s 7 + q) (by clear * - hs1015441; omega) (by clear * - hs1015441; omega)
        have l1015470 := L2 (1) (s 7 + q - 1) (by clear * - hs1015441; omega) (by clear * - hs1015441; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j5 j6 j7 j8 j9 k6 k8 p1 p5 p6 p7 p8 p9 p0 g1 g5 g7 g9 w1014628 l1015030 w1015042 l1015045 w1015377 l1015414 w1015424 l1015427; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 g2 w1014628 w1014629 l1015030 l1015031 w1015056 l1015121 w1015424 l1015427 w1015439 l1015469; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015121 w1015439 l1015469; omega
        have e4 : v 4 = -1 := by clear * - j2 j4 p2 g2 g4 w1015056 l1015121 w1015424 l1015427 w1015439 l1015469; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
        have e6 : v 6 = -2 := by clear * - j2 j5 j6 j7 p2 p5 p6 p7 g2 g5 g7 w1014628 l1015030 w1015041 l1015044 w1015377 l1015414 w1015424 l1015427 w1015439 l1015469; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015413 w1015439 l1015469; omega
        have e8 : v 8 = -1 := by clear * - j2 j8 p2 p8 g2 g8 w1015055 l1015120 w1015424 l1015427 w1015439 l1015469; omega
        have e9 : v 9 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k6 p2 p4 p5 p6 p7 p8 p9 p0 g2 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 w1015424 l1015427 w1015439 l1015469; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
    ·
      have l1015471 := L7 (0) (s 3 + q) (by clear * - hs1015432; omega) (by clear * - hs1015432; omega)
      have l1015472 := L7 (0) (s 3 + q - 1) (by clear * - hs1015432; omega) (by clear * - hs1015432; omega)
      have e0 : v 0 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p3 p4 p5 p6 p7 g2 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015056 l1015121 w1015424 l1015427 w1015431 l1015472; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015424 l1015427; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p3 p4 g2 w1014628 w1014629 l1015030 l1015031 w1015056 l1015121 w1015424 l1015427 w1015431 l1015472; omega
      have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015121 w1015431 l1015472; omega
      have e4 : v 4 = -1 := by clear * - j2 j4 p2 p3 g2 g4 w1015056 l1015121 w1015424 l1015427 w1015431 l1015472; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015377 l1015414 w1015424 l1015427; omega
      have e6 : v 6 = -2 := by clear * - j0 j2 j5 j6 j7 k6 p2 p3 p4 p5 p6 p7 g2 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015056 l1015121 w1015424 l1015427 w1015431 l1015472; omega
      have e7 : v 7 = 1 := by clear * - j2 j7 p2 p3 p7 g2 g7 w1014628 l1015030 w1015041 l1015044 w1015424 l1015427 w1015431 l1015472; omega
      have e8 : v 8 = -1 := by clear * - j2 j8 p2 p3 p8 g2 g8 w1015055 l1015120 w1015424 l1015427 w1015431 l1015472; omega
      have e9 : v 9 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k6 p2 p3 p4 p5 p6 p7 p8 p9 p0 g2 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 w1015424 l1015427 w1015431 l1015472; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
  ·
    have l1015473 := L5 (0) (s 1 + q) (by clear * - hs1015426; omega) (by clear * - m1 hs1015378; omega)
    have l1015474 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1014630; omega) (by clear * - hs1015426; omega)
    exact sub1015475 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133 hs1015371 hs1015378 hs1015419 hs1015426

theorem sub1015415 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : s 5 + q = (s 9 + 0 * K))
    (hs1015371 : s 9 - q = (s 5 + 0 * K))
    (hs1015378 : s 6 - q = (s 2 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015365 := L9 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - m5 hs1015043; omega)
  have l1015366 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015369 := Wc (s 9 - q) (s 9) (by ring)
  have w1015370 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1015372 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - m9 hlast hs1015043; omega)
  have l1015373 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015376 := Wc (s 6 - q) (s 6) (by ring)
  have w1015377 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have l1015413 := L2 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - m2 hs1015378; omega)
  have l1015414 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs1015378; omega) (by clear * - hs1015378; omega)
  have A1015416 := loc2t (s 2 + q)
  have w1015417 := Wc (s 2) (s 2 + q) (by ring)
  have w1015418 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1015419 : s 2 + q = (s 6 + 0 * K) := by clear * - hs1015378; omega
  clear A1015416
  have l1015420 := L6 (0) (s 2 + q) (by clear * - hs1015378; omega) (by clear * - m6 hs1015378; omega)
  have l1015421 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1015378; omega) (by clear * - hs1015378; omega)
  exact sub1015422 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133 hs1015371 hs1015378 hs1015419

theorem sub1015374 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : s 5 + q = (s 9 + 0 * K))
    (hs1015371 : s 9 - q = (s 5 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015365 := L9 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - m5 hs1015043; omega)
  have l1015366 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015133; omega)
  have w1015369 := Wc (s 9 - q) (s 9) (by ring)
  have w1015370 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1015372 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - m9 hlast hs1015043; omega)
  have l1015373 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs1015057; omega) (by clear * - hs1015133; omega)
  have A1015375 := loc2u (s 6 - q)
  have w1015376 := Wc (s 6 - q) (s 6) (by ring)
  have w1015377 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
  have hs1015378 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) ∨ s 6 - q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 6 - q ∧ s 6 - q < (s 3 + 0 * K)) ∨ ((s 3 + 0 * K) < s 6 - q ∧ s 6 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015375 (by clear * - hq1 hs1015043; omega) (by clear * - hA m0 m1 m2 m3 hs1014630 hs1015043; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1015042 l1015045 w1015377 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1015042 l1015045 w1015377 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 hR; omega); (next => clear * - hR; omega)
  clear A1015375
  rcases hs1015378 with hs1015378 | hs1015378 | hs1015378 | hs1015378
  ·
    have l1015379 := L1 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - hs1015378; omega)
    have l1015380 := L1 (0) (s 6 - q - 1) (by clear * - hs1015378; omega) (by clear * - hs1015378; omega)
    have A1015381 := loc2t (s 2 + q)
    have w1015382 := Wc (s 2) (s 2 + q) (by ring)
    have w1015383 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015384 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015381 (by clear * - hs1015378; omega) (by clear * - m2 m3 hs1015057; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015376 l1015379 w1015382 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015376 l1015379 w1015382 hR; omega)
    clear A1015381
    have l1015385 := L6 (0) (s 2 + q) (by clear * - hs1015378; omega) (by clear * - hs1015384; omega)
    have l1015386 := L6 (0) (s 2 + q - 1) (by clear * - hs1015378; omega) (by clear * - hs1015384; omega)
    have A1015387 := loc2t (s 3 + q)
    have w1015388 := Wc (s 3) (s 3 + q) (by ring)
    have w1015389 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1015390 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015387 (by clear * - m2 hs1015378; omega) (by clear * - m3 hs1015057; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p3 p7 g2 g7 w1015376 l1015379 w1015389 hR; omega)
    clear A1015387
    rcases hs1015390 with hs1015390 | hs1015390
    ·
      have l1015391 := L6 (0) (s 3 + q) (by clear * - hs1015390; omega) (by clear * - hs1015390; omega)
      have l1015392 := L6 (0) (s 3 + q - 1) (by clear * - hs1015390; omega) (by clear * - hs1015390; omega)
      rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p6 g4 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015393 | h1015393
      ·
        have e0 : v 0 = -2 := by clear * - j0 k4 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015393; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015382 l1015385 w1015388 l1015391; omega
        have e4 : v 4 = -2 := by clear * - h1015393; omega
        have e5 : v 5 = 2 := by clear * - j0 j4 j5 k4 p4 p5 p6 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015388 l1015391 h1015393; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015388 l1015391; omega
        have e8 : v 8 = -2 := by clear * - j0 j4 j7 j8 k8 p4 p7 p8 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015388 l1015391 h1015393; omega
        have e9 : v 9 = 2 := by clear * - j0 j4 j7 j8 j9 k8 p4 p7 p8 p9 p0 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015388 l1015391 h1015393; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T5
      ·
        rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015394 | h1015394
        ·
          have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015394; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015382 l1015385 w1015388 l1015391; omega
          have e4 : v 4 = -1 := by clear * - h1015393; omega
          have e5 : v 5 = 1 := by clear * - j0 j4 j5 k8 p4 p5 p6 g5 w1014629 l1015031 w1015041 l1015044 w1015376 w1015377 l1015379 l1015380 h1015393 h1015394; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015388 l1015391; omega
          have e8 : v 8 = -2 := by clear * - h1015394; omega
          have e9 : v 9 = 2 := by clear * - j0 j4 j8 j9 k8 p4 p8 p9 p0 w1014629 l1015031 w1015041 l1015044 w1015055 w1015056 l1015120 l1015121 w1015388 l1015391 h1015393 h1015394; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T10
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j7 j8 j9 p1 p6 p7 p8 p9 p0 g1 g7 g9 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015394; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015382 l1015385 w1015388 l1015391; omega
          have e4 : v 4 = -1 := by clear * - h1015393; omega
          have e5 : v 5 = 1 := by clear * - j3 j4 j5 p3 p4 p5 p6 g3 g5 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015393; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015388 l1015391; omega
          have e8 : v 8 = -1 := by clear * - h1015394; omega
          have e9 : v 9 = 1 := by clear * - j1 j4 j7 j8 j9 p1 p4 p7 p8 p9 p0 g1 g7 g9 w1014628 w1014629 l1015030 l1015031 w1015376 l1015379 h1015393 h1015394; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015395 := L7 (0) (s 3 + q) (by clear * - hs1015390; omega) (by clear * - m3 hs1015057; omega)
      have l1015396 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1015378; omega) (by clear * - hs1015390; omega)
      have A1015397 := loc2t (s 7 + q)
      have w1015398 := Wc (s 7) (s 7 + q) (by ring)
      have w1015399 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015400 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015397 (by clear * - hs1015050 hs1015384; omega) (by clear * - m0 hs1015050 hs1015378 hs1015390; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p7 g1 g7 w1015376 l1015379 w1015398 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015376 l1015379 w1015398 hR; omega); (next => clear * - j2 j7 p2 p7 g2 g7 w1015376 l1015379 w1015398 hR; omega)
      clear A1015397
      rcases hs1015400 with hs1015400 | hs1015400
      ·
        have l1015401 := L1 (1) (s 7 + q) (by clear * - hs1015400; omega) (by clear * - hs1015378 hs1015400; omega)
        have l1015402 := L0 (1) (s 7 + q - 1) (by clear * - hs1015043 hs1015384; omega) (by clear * - hs1015400; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p3 p6 g3 w1014629 l1015031 w1015042 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385; omega) with h1015403 | h1015403
        ·
          rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p6 g4 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015404 | h1015404
          ·
            have e0 : v 0 = -2 := by clear * - j0 k4 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015404; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
            have e3 : v 3 = 1 := by clear * - h1015403; omega
            have e4 : v 4 = -2 := by clear * - h1015404; omega
            have e5 : v 5 = 2 := by clear * - j0 j2 j3 j4 j5 k4 p2 p3 p4 p5 p6 g2 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015403 h1015404; omega
            have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
            have e7 : v 7 = 1 := by clear * - j2 j3 j7 p2 p3 p4 p7 g2 g7 w1015056 l1015121 w1015376 l1015379 h1015403; omega
            have e8 : v 8 = -2 := by clear * - j0 j2 j3 j4 j7 j8 k8 p2 p3 p4 p7 p8 g2 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015376 l1015379 h1015403 h1015404; omega
            have e9 : v 9 = 2 := by clear * - j0 j2 j3 j4 j7 j8 j9 k8 p2 p3 p4 p7 p8 p9 p0 g2 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015376 l1015379 h1015403 h1015404; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T5
          ·
            rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015405 | h1015405
            ·
              have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015405; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
              have e3 : v 3 = 1 := by clear * - h1015403; omega
              have e4 : v 4 = -1 := by clear * - h1015404; omega
              have e5 : v 5 = 1 := by clear * - j0 j4 j5 k8 p4 p5 p6 g5 w1014629 l1015031 w1015041 l1015044 w1015376 w1015377 l1015379 l1015380 h1015404 h1015405; omega
              have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
              have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015401; omega
              have e8 : v 8 = -2 := by clear * - h1015405; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j8 j9 k8 p4 p8 p9 p0 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015376 l1015379 w1015398 l1015401 h1015404 h1015405; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T10
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j7 j8 j9 p1 p6 p7 p8 p9 p0 g1 g7 g9 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015405; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
              have e3 : v 3 = 1 := by clear * - h1015403; omega
              have e4 : v 4 = -1 := by clear * - h1015404; omega
              have e5 : v 5 = 1 := by clear * - j3 j4 j5 p3 p4 p5 p6 g3 g5 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015404; omega
              have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
              have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015401; omega
              have e8 : v 8 = -1 := by clear * - h1015405; omega
              have e9 : v 9 = 1 := by clear * - j1 j4 j7 j8 j9 p1 p4 p7 p8 p9 p0 g1 g7 g9 w1014628 w1014629 l1015030 l1015031 w1015376 l1015379 h1015404 h1015405; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015406 | h1015406
          ·
            have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015406; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
            have e3 : v 3 = 2 := by clear * - h1015403; omega
            have e4 : v 4 = -2 := by clear * - j0 j3 j4 k4 k8 p3 p4 p6 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015403 h1015406; omega
            have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015403; omega
            have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015401; omega
            have e8 : v 8 = -2 := by clear * - h1015406; omega
            have e9 : v 9 = 2 := by clear * - j0 j3 j4 j8 j9 k4 p3 p4 p6 p8 p9 p0 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 w1015398 l1015401 h1015403 h1015406; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T14
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p3 p6 g1 w1014629 l1015031 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015403; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
            have e3 : v 3 = 2 := by clear * - h1015403; omega
            have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p3 p4 p6 g1 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015403; omega
            have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015403; omega
            have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015401; omega
            have e8 : v 8 = -1 := by clear * - h1015406; omega
            have e9 : v 9 = 1 := by clear * - j3 j8 j9 p3 p4 p6 p8 p9 p0 g9 w1015042 l1015045 w1015056 l1015121 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015403 h1015406; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
      ·
        have l1015407 := L1 (1) (s 7 + q) (by clear * - hs1015400; omega) (by clear * - hs1015400; omega)
        have l1015408 := L1 (1) (s 7 + q - 1) (by clear * - hs1015400; omega) (by clear * - hs1015400; omega)
        rcases (show v 3 = 1 ∨ v 3 = 2 from by clear * - j3 p3 p6 g3 w1014629 l1015031 w1015042 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385; omega) with h1015409 | h1015409
        ·
          rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - j0 k4 p6 g4 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015410 | h1015410
          ·
            have e0 : v 0 = -2 := by clear * - j0 k4 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015410; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
            have e3 : v 3 = 1 := by clear * - h1015409; omega
            have e4 : v 4 = -2 := by clear * - h1015410; omega
            have e5 : v 5 = 2 := by clear * - j0 j2 j3 j4 j5 k4 p2 p3 p4 p5 p6 g2 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015409 h1015410; omega
            have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
            have e7 : v 7 = 1 := by clear * - j2 j3 j7 p2 p3 p4 p7 g2 g7 w1015056 l1015121 w1015376 l1015379 h1015409; omega
            have e8 : v 8 = -2 := by clear * - j0 j2 j3 j4 j7 j8 k8 p2 p3 p4 p7 p8 g2 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015376 l1015379 h1015409 h1015410; omega
            have e9 : v 9 = 2 := by clear * - j0 j2 j3 j4 j7 j8 j9 k8 p2 p3 p4 p7 p8 p9 p0 g2 g7 w1014629 l1015031 w1015041 l1015044 w1015055 l1015120 w1015376 l1015379 h1015409 h1015410; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T5
          ·
            rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015411 | h1015411
            ·
              have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015411; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
              have e3 : v 3 = 1 := by clear * - h1015409; omega
              have e4 : v 4 = -1 := by clear * - h1015410; omega
              have e5 : v 5 = 1 := by clear * - j0 j4 j5 k8 p4 p5 p6 g5 w1014629 l1015031 w1015041 l1015044 w1015376 w1015377 l1015379 l1015380 h1015410 h1015411; omega
              have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
              have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015407; omega
              have e8 : v 8 = -2 := by clear * - h1015411; omega
              have e9 : v 9 = 2 := by clear * - j0 j4 j8 j9 k8 p4 p8 p9 p0 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015120 l1015121 h1015410 h1015411; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T10
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j7 j8 j9 p1 p6 p7 p8 p9 p0 g1 g7 g9 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015411; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
              have e3 : v 3 = 1 := by clear * - h1015409; omega
              have e4 : v 4 = -1 := by clear * - h1015410; omega
              have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 k2 p2 p3 p4 p5 p6 g3 g5 w1014629 l1015031 w1015041 l1015044 w1015376 w1015377 l1015379 l1015380 h1015410; omega
              have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
              have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015407; omega
              have e8 : v 8 = -1 := by clear * - h1015411; omega
              have e9 : v 9 = 1 := by clear * - j2 j3 j7 j8 j9 p2 p3 p7 p8 p9 p0 g2 g7 g9 w1014629 l1015031 w1015376 l1015379 h1015409 h1015411; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 p6 g8 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380; omega) with h1015412 | h1015412
          ·
            have e0 : v 0 = -2 := by clear * - j0 k8 p6 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 h1015412; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
            have e3 : v 3 = 2 := by clear * - h1015409; omega
            have e4 : v 4 = -2 := by clear * - j0 j3 j4 k4 k8 p3 p4 p6 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015409 h1015412; omega
            have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015409; omega
            have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015407; omega
            have e8 : v 8 = -2 := by clear * - h1015412; omega
            have e9 : v 9 = 2 := by clear * - j0 j3 j4 j8 j9 k4 p3 p4 p6 p8 p9 p0 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 w1015398 l1015407 h1015409 h1015412; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T14
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j3 p1 p3 p6 g1 w1014629 l1015031 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015409; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1015041 l1015044 w1015376 l1015379; omega
            have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015376 l1015379 w1015382 l1015385; omega
            have e3 : v 3 = 2 := by clear * - h1015409; omega
            have e4 : v 4 = -2 := by clear * - j0 j1 j3 j4 k4 p1 p3 p4 p6 g1 w1014628 l1015030 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015409; omega
            have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015409; omega
            have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015379 l1015380; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015376 l1015379 w1015398 l1015407; omega
            have e8 : v 8 = -1 := by clear * - h1015412; omega
            have e9 : v 9 = 1 := by clear * - j3 j8 j9 p3 p4 p6 p8 p9 p0 g9 w1015042 l1015045 w1015056 l1015121 w1015376 w1015377 l1015379 l1015380 w1015382 l1015385 h1015409 h1015412; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T15
  ·
    have l1015413 := L2 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - m2 hs1015378; omega)
    have l1015414 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs1015378; omega) (by clear * - hs1015378; omega)
    exact sub1015415 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133 hs1015371 hs1015378
  ·
    have l1015589 := L2 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - hs1015378; omega)
    have l1015590 := L2 (0) (s 6 - q - 1) (by clear * - hs1015378; omega) (by clear * - hs1015378; omega)
    have A1015591 := loc2t (s 1 + q)
    have w1015592 := Wc (s 1) (s 1 + q) (by ring)
    have w1015593 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1015594 : s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015591 (by clear * - m0 hs1014630; omega) (by clear * - m1 hs1015378; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j5 p2 p5 p6 g2 g5 w1015377 l1015590 w1015592 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 k4 p1 p3 p4 p5 p6 g3 g5 w1015042 l1015045 w1015377 l1015590 w1015593 hR; omega)
    clear A1015591
    have l1015595 := L5 (0) (s 1 + q) (by clear * - hs1015594; omega) (by clear * - m1 hs1015378; omega)
    have l1015596 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1014630; omega) (by clear * - hs1015594; omega)
    have A1015597 := loc2t (s 2 + q)
    have w1015598 := Wc (s 2) (s 2 + q) (by ring)
    have w1015599 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015600 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 hs1015378 hs1015594; omega
    clear A1015597
    have l1015601 := L5 (0) (s 2 + q) (by clear * - hs1015600; omega) (by clear * - hs1015378; omega)
    have l1015602 := L5 (0) (s 2 + q - 1) (by clear * - hs1015600; omega) (by clear * - hs1015378; omega)
    have A1015603 := loc2t (s 8 + q)
    have w1015604 := Wc (s 8) (s 8 + q) (by ring)
    have w1015605 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1015606 : s 8 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by have hR := rT_25_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015603 (by clear * - hA hs1014630 hs1015050 hs1015057 hs1015378; omega) (by clear * - m8 m9 hlast hs1014630; omega); rcases hR with hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p5 p6 g3 g5 w1015055 l1015120 w1015377 l1015590 w1015604 hR; omega); (next => clear * - j3 j5 p3 p5 p6 g3 g5 w1015055 l1015120 w1015377 l1015590 w1015604 hR; omega)
    clear A1015603
    rcases hs1015606 with hs1015606 | hs1015606
    ·
      have l1015607 := L2 (1) (s 8 + q) (by clear * - hs1015606; omega) (by clear * - hs1015378 hs1015606; omega)
      have l1015608 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs1015606; omega) (by clear * - hs1015606; omega)
      rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j0 j4 j7 k4 p6 p7 g7 w1014628 l1015030 w1015042 l1015045 w1015056 l1015121 w1015376 w1015377 l1015589 l1015590; omega) with h1015609 | h1015609
      ·
        have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 p6 g2 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590 w1015592 l1015595; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p6 g2 w1015377 l1015590 w1015592 l1015595; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p6 g3 w1014629 l1015031 w1015042 l1015045 w1015377 l1015590; omega
        have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015055 l1015120 w1015377 l1015590 w1015604 l1015607; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015589 l1015590; omega
        have e7 : v 7 = 1 := by clear * - h1015609; omega
        have e8 : v 8 = -1 := by clear * - j0 j7 j8 k8 p6 p7 p8 g8 w1015041 w1015042 l1015044 l1015045 w1015377 l1015590 w1015604 l1015607 h1015609; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015590 w1015604 l1015607; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
      ·
        have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 p6 g2 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590 w1015592 l1015595; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p6 g2 w1015377 l1015590 w1015592 l1015595; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p6 g3 w1014629 l1015031 w1015042 l1015045 w1015377 l1015590; omega
        have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015055 l1015120 w1015377 l1015590 w1015604 l1015607; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015589 l1015590; omega
        have e7 : v 7 = 2 := by clear * - h1015609; omega
        have e8 : v 8 = -2 := by clear * - j0 j5 j7 j8 k8 p5 p6 p7 p8 g5 w1015041 w1015042 l1015044 l1015045 w1015055 l1015120 w1015376 w1015377 l1015589 l1015590 h1015609; omega
        have e9 : v 9 = 1 := by clear * - j0 j7 j8 j9 k8 p6 p7 p8 p9 p0 g9 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590 h1015609; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T25
    ·
      have l1015610 := L2 (1) (s 8 + q) (by clear * - hs1015606; omega) (by clear * - hs1015606; omega)
      have l1015611 := L2 (1) (s 8 + q - 1) (by clear * - hs1015606; omega) (by clear * - hs1015606; omega)
      have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 p6 g2 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590 w1015592 l1015595; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p6 g2 w1015377 l1015590 w1015592 l1015595; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p6 g3 w1014629 l1015031 w1015042 l1015045 w1015377 l1015590; omega
      have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 w1015377 l1015589 l1015590; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1015055 l1015120 w1015377 l1015590 w1015604 l1015610; omega
      have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015589 l1015590; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1015376 l1015589 w1015605 l1015611; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1015604 w1015605 l1015610 l1015611; omega
      have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1015042 l1015045 w1015377 l1015590 w1015604 l1015610; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
  ·
    have l1015612 := L3 (0) (s 6 - q) (by clear * - hs1015378; omega) (by clear * - hs1015378; omega)
    have l1015613 := L3 (0) (s 6 - q - 1) (by clear * - hs1015378; omega) (by clear * - hs1015378; omega)
    have A1015614 := loc2t (s 2 + q)
    have w1015615 := Wc (s 2) (s 2 + q) (by ring)
    have w1015616 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015617 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015614 (by clear * - m0 m1 hs1014630; omega) (by clear * - m2 hs1015378; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j3 j5 p1 p2 p3 p5 g1 g3 g5 w1015041 l1015044 w1015376 l1015612 w1015615 w1015616 hR; omega); (next => clear * - j0 j3 j4 j5 k4 p3 p4 p5 g3 g5 w1015041 w1015042 l1015044 l1015045 w1015376 l1015612 w1015615 hR; omega)
    clear A1015614
    have l1015618 := L4 (0) (s 2 + q) (by clear * - hs1015617; omega) (by clear * - hs1015617; omega)
    have l1015619 := L4 (0) (s 2 + q - 1) (by clear * - hs1015617; omega) (by clear * - hs1015617; omega)
    rcases (show v 8 = -2 ∨ v 8 = -1 from by clear * - j0 k8 g8 w1014629 l1015031 w1015041 l1015044 w1015376 l1015612; omega) with h1015620 | h1015620
    ·
      have e0 : v 0 = -2 := by clear * - j0 k8 w1014629 l1015031 w1015041 l1015044 w1015376 l1015612 h1015620; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015616 l1015619; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w1015615 w1015616 l1015618 l1015619; omega
      have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 g1 g3 w1015041 l1015044 w1015376 l1015612 w1015615 w1015616 l1015618 l1015619; omega
      have e4 : v 4 = -1 := by clear * - j1 j4 p1 p2 p4 g1 g4 w1015041 l1015044 w1015376 l1015612 w1015616 l1015619; omega
      have e5 : v 5 = 1 := by clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1015041 l1015044 w1015376 w1015377 l1015612 l1015613 w1015616 l1015619; omega
      have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015612 l1015613; omega
      have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015376 l1015612; omega
      have e8 : v 8 = -2 := by clear * - h1015620; omega
      have e9 : v 9 = 2 := by clear * - j0 j1 j8 j9 k8 p1 p2 p4 p8 p9 p0 g1 w1014629 l1015031 w1015041 l1015044 w1015055 w1015056 l1015120 l1015121 w1015376 l1015612 w1015616 l1015619 h1015620; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T10
    ·
      have e0 : v 0 = -2 := by clear * - j0 j1 j3 j7 j8 j9 p1 p2 p3 p7 p8 p9 p0 g1 g3 g7 g9 w1014629 l1015031 w1015041 l1015044 w1015376 l1015612 w1015615 w1015616 l1015618 l1015619 h1015620; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015616 l1015619; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w1015615 w1015616 l1015618 l1015619; omega
      have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 g1 g3 w1015041 l1015044 w1015376 l1015612 w1015615 w1015616 l1015618 l1015619; omega
      have e4 : v 4 = -1 := by clear * - j1 j4 p1 p2 p4 g1 g4 w1015041 l1015044 w1015376 l1015612 w1015616 l1015619; omega
      have e5 : v 5 = 1 := by clear * - j1 j5 p1 p2 p5 p6 g1 g5 w1015041 l1015044 w1015376 w1015377 l1015612 l1015613 w1015616 l1015619; omega
      have e6 : v 6 = -1 := by clear * - j6 g6 w1015376 w1015377 l1015612 l1015613; omega
      have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015056 l1015121 w1015376 l1015612; omega
      have e8 : v 8 = -1 := by clear * - h1015620; omega
      have e9 : v 9 = 1 := by clear * - j7 j8 j9 p7 p8 p9 p0 g7 g9 w1014629 l1015031 w1015376 l1015612 h1015620; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11

theorem sub1015367 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    (hs1015133 : s 5 + q = (s 9 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015365 := L9 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - m5 hs1015043; omega)
  have l1015366 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015133; omega)
  have A1015368 := loc2u (s 9 - q)
  have w1015369 := Wc (s 9 - q) (s 9) (by ring)
  have w1015370 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1015371 : s 9 - q = (s 5 + 0 * K) := by clear * - hs1015133; omega
  clear A1015368
  have l1015372 := L5 (0) (s 9 - q) (by clear * - hs1015133; omega) (by clear * - m9 hlast hs1015043; omega)
  have l1015373 := L4 (0) (s 9 - q - 1) (by clear * - m8 hs1015057; omega) (by clear * - hs1015133; omega)
  exact sub1015374 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133 hs1015371

theorem sub1015129 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    (hs1015126 : s 8 - q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  have A1015130 := loc2t (s 5 + q)
  have w1015131 := Wc (s 5) (s 5 + q) (by ring)
  have w1015132 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1015133 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015130 (by clear * - m4 hs1015057; omega) (by clear * - m5 hs1015043; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1014628 l1015030 w1015132 hR; omega)
  clear A1015130
  rcases hs1015133 with hs1015133 | hs1015133
  ·
    have l1015134 := L8 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - hs1015133; omega)
    have l1015135 := L8 (0) (s 5 + q - 1) (by clear * - hs1015133; omega) (by clear * - hs1015133; omega)
    exact sub1015136 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133
  ·
    have l1015365 := L9 (0) (s 5 + q) (by clear * - hs1015133; omega) (by clear * - m5 hs1015043; omega)
    have l1015366 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015133; omega)
    exact sub1015367 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126 hs1015133

theorem sub1015122 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : s 4 + q = (s 8 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
  have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
  have A1015123 := loc2u (s 8 - q)
  have w1015124 := Wc (s 8 - q) (s 8) (by ring)
  have w1015125 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs1015126 : s 8 - q = (s 4 + 0 * K) := by clear * - hs1015057; omega
  clear A1015123
  have l1015127 := L4 (0) (s 8 - q) (by clear * - hs1015057; omega) (by clear * - m4 hs1015057; omega)
  have l1015128 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs1015057; omega) (by clear * - hs1015057; omega)
  exact sub1015129 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015126

theorem sub1015637 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)))
    (hs1015627 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    (hs1015634 : ((s 5 + 0 * K) < s 9 - q ∧ s 9 - q < (s 6 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015621 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
  have l1015622 := L8 (0) (s 4 + q - 1) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015625 := Wc (s 5) (s 5 + q) (by ring)
  have w1015626 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015628 := L8 (0) (s 5 + q) (by clear * - hs1015627; omega) (by clear * - hs1015627; omega)
  have l1015629 := L8 (0) (s 5 + q - 1) (by clear * - hs1015627; omega) (by clear * - hs1015627; omega)
  have w1015632 := Wc (s 9 - q) (s 9) (by ring)
  have w1015633 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have l1015635 := L5 (0) (s 9 - q) (by clear * - hs1015627; omega) (by clear * - hs1015634; omega)
  have l1015636 := L5 (0) (s 9 - q - 1) (by clear * - hs1015627; omega) (by clear * - hs1015634; omega)
  have A1015638 := loc2t (s 8 + q)
  have w1015639 := Wc (s 8) (s 8 + q) (by ring)
  have w1015640 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1015641 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015638 (by clear * - m6 m7 hs1015043; omega) (by clear * - hq1 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 g1 g3 g8 w1014629 l1015031 w1015056 l1015622 w1015640 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w1015639 w1015640 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w1015056 l1015622 w1015640 hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w1015056 l1015622 w1015640 hR; omega); (next => clear * - hR; omega)
  clear A1015638
  rcases hs1015641 with hs1015641 | hs1015641 | hs1015641
  ·
    have l1015642 := L1 (1) (s 8 + q) (by clear * - hs1015641; omega) (by clear * - hs1015641; omega)
    have l1015643 := L1 (1) (s 8 + q - 1) (by clear * - hs1015641; omega) (by clear * - hs1015641; omega)
    have A1015644 := loc2t (s 2 + q)
    have w1015645 := Wc (s 2) (s 2 + q) (by ring)
    have w1015646 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015647 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015644 (by clear * - m6 m7 hs1014630 hs1015043 hs1015641; omega) (by clear * - m2 m3 m4 hs1015627; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015645 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015645 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j7 p1 p2 p3 p4 p7 g1 g3 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015645 w1015646 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w1015056 l1015622 w1015645 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1015644
    rcases hs1015647 with hs1015647 | hs1015647 | hs1015647 | hs1015647 | hs1015647
    ·
      have l1015648 := L4 (0) (s 2 + q) (by clear * - hs1015647; omega) (by clear * - hs1015647; omega)
      have l1015649 := L4 (0) (s 2 + q - 1) (by clear * - hs1015647; omega) (by clear * - hs1015647; omega)
      rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015650 | h1015650
      ·
        have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015650; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015055 l1015621 w1015639 l1015642 w1015645 l1015648; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015055 w1015056 l1015621 l1015622 w1015645 l1015648; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -2 := by clear * - h1015650; omega
        have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015625 l1015628 w1015639 w1015640 l1015642 l1015643 h1015650; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015055 l1015621 w1015639 l1015642 w1015645 l1015648; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015055 w1015056 l1015621 l1015622 w1015645 l1015648; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -1 := by clear * - h1015650; omega
        have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015639 w1015640 l1015642 l1015643 h1015650; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015651 := L6 (0) (s 2 + q) (by clear * - hs1015647; omega) (by clear * - m6 hs1015647; omega)
      have l1015652 := L5 (0) (s 2 + q - 1) (by clear * - hs1015634 hs1015647; omega) (by clear * - hs1015647; omega)
      have A1015653 := loc2t (s 3 + q)
      have w1015654 := Wc (s 3) (s 3 + q) (by ring)
      have w1015655 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1015656 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by have hR := rT_14_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015653 (by clear * - m2 hs1015647; omega) (by clear * - m3 m4 hs1015627; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p4 p8 g3 g8 w1015056 l1015622 w1015655 hR; omega); (next => clear * - j3 j8 p4 p8 g3 g8 w1015056 l1015622 w1015655 hR; omega); (next => clear * - hR; omega)
      clear A1015653
      rcases hs1015656 with hs1015656 | hs1015656 | hs1015656
      ·
        have l1015657 := L6 (0) (s 3 + q) (by clear * - hs1015656; omega) (by clear * - hs1015656; omega)
        have l1015658 := L6 (0) (s 3 + q - 1) (by clear * - hs1015656; omega) (by clear * - hs1015656; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 w1014629 l1015030 l1015031 w1015055 l1015621 w1015639 l1015642 w1015645 l1015651 w1015654 l1015657; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015645 l1015651 w1015654 l1015657; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015621 w1015625 l1015628 w1015654 l1015657; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j3 j7 k2 p2 p3 p7 p8 g3 g7 w1014628 w1014629 l1015030 l1015031 w1015055 l1015621 w1015639 w1015640 l1015642 l1015643 w1015654 l1015657; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015659 := L7 (0) (s 3 + q) (by clear * - hs1015656; omega) (by clear * - m7 hs1015656; omega)
        have l1015660 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1015647; omega) (by clear * - hs1015656; omega)
        have A1015661 := loc2t (s 7 + q)
        have w1015662 := Wc (s 7) (s 7 + q) (by ring)
        have w1015663 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs1015664 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015661 (by clear * - m6 hs1015043; omega) (by clear * - m7 hs1015641; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j8 p1 p8 g1 g8 w1015639 l1015642 w1015662 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1015661
        rcases hs1015664 with hs1015664 | hs1015664
        ·
          have l1015665 := L1 (1) (s 7 + q) (by clear * - hs1015664; omega) (by clear * - m7 hs1015641; omega)
          have l1015666 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015050; omega) (by clear * - hs1015664; omega)
          have A1015667 := loc2t (s 9 + q)
          have w1015668 := Wc (s 9) (s 9 + q) (by ring)
          have w1015669 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
          have hs1015670 : s 9 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015667 (by clear * - hA m4 hs1014630 hs1015050 hs1015627 hs1015647; omega) (by clear * - m9 hlast hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j9 p3 p4 p9 g3 g9 w1015056 l1015622 w1015668 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1015667
          rcases hs1015670 with hs1015670 | hs1015670
          ·
            have l1015671 := L3 (1) (s 9 + q) (by clear * - hs1015670; omega) (by clear * - m3 hs1015670; omega)
            have l1015672 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1015670; omega) (by clear * - hs1015670; omega)
            rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015673 | h1015673
            ·
              have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015673; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1015639 l1015642 w1015669 l1015672; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1015056 l1015622 w1015669 l1015672; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
              have e6 : v 6 = -2 := by clear * - h1015673; omega
              have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015625 l1015628 w1015639 w1015640 l1015642 l1015643 h1015673; omega
              have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
              have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015625 l1015628; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 p9 g2 w1015639 l1015642 w1015669 l1015672; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 p9 g3 w1015056 l1015622 w1015669 l1015672; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
              have e6 : v 6 = -1 := by clear * - h1015673; omega
              have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015639 w1015640 l1015642 l1015643 h1015673; omega
              have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
              have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
          ·
            have l1015674 := L3 (1) (s 9 + q) (by clear * - hs1015670; omega) (by clear * - hs1015670; omega)
            have l1015675 := L3 (1) (s 9 + q - 1) (by clear * - hs1015670; omega) (by clear * - hs1015670; omega)
            have A1015676 := loc2u (s 1 - q)
            have w1015677 := Wc (s 1 - q) (s 1) (by ring)
            have w1015678 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
            have hs1015679 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1015664; omega
            clear A1015676
            have l1015680 := L7 (-1) (s 1 - q) (by clear * - hs1015679; omega) (by clear * - hs1015641; omega)
            have l1015681 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1015664; omega) (by clear * - hs1015679; omega)
            have A1015682 := loc2u (s 2 - q)
            have w1015683 := Wc (s 2 - q) (s 2) (by ring)
            have w1015684 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
            have hs1015685 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by clear * - m2 hs1015641 hs1015670; omega
            clear A1015682
            have l1015686 := L8 (-1) (s 2 - q) (by clear * - hs1015641; omega) (by clear * - hs1015685; omega)
            have l1015687 := L8 (-1) (s 2 - q - 1) (by clear * - hs1015641; omega) (by clear * - hs1015685; omega)
            rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015688 | h1015688
            ·
              have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015688; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015639 l1015642 w1015683 l1015686; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015683 l1015686; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
              have e6 : v 6 = -2 := by clear * - h1015688; omega
              have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015625 l1015628 w1015639 w1015640 l1015642 l1015643 h1015688; omega
              have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
              have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015625 l1015628; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
              have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
              have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015639 l1015642 w1015683 l1015686; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015683 l1015686; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
              have e6 : v 6 = -1 := by clear * - h1015688; omega
              have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015639 w1015640 l1015642 l1015643 h1015688; omega
              have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
              have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1015689 := L1 (1) (s 7 + q) (by clear * - hs1015664; omega) (by clear * - hs1015664; omega)
          have l1015690 := L1 (1) (s 7 + q - 1) (by clear * - hs1015664; omega) (by clear * - hs1015664; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015645 l1015651 w1015663 l1015690; omega
          have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015645 l1015651 w1015663 l1015690; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 p7 g6 w1015646 l1015652 w1015663 l1015690; omega
          have e7 : v 7 = 1 := by clear * - j7 p8 g7 w1015640 l1015643 w1015663 l1015690; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015691 := L8 (0) (s 3 + q) (by clear * - hs1015656; omega) (by clear * - hs1015656; omega)
        have l1015692 := L8 (0) (s 3 + q - 1) (by clear * - hs1015656; omega) (by clear * - hs1015656; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015693 | h1015693
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015693; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015639 l1015642 w1015655 l1015692; omega
          have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015622 w1015655 l1015692; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -2 := by clear * - h1015693; omega
          have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015625 l1015628 w1015639 w1015640 l1015642 l1015643 h1015693; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w1015639 l1015642 w1015655 l1015692; omega
          have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015622 w1015655 l1015692; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -1 := by clear * - h1015693; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015639 w1015640 l1015642 l1015643 h1015693; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015694 := L6 (0) (s 2 + q) (by clear * - hs1015647; omega) (by clear * - hs1015647; omega)
      have l1015695 := L6 (0) (s 2 + q - 1) (by clear * - hs1015647; omega) (by clear * - hs1015647; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w1015645 w1015646 l1015694 l1015695; omega
      have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015645 w1015646 l1015694 l1015695; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
      have e6 : v 6 = -1 := by clear * - j1 j6 p1 p2 p6 g1 g6 w1014628 l1015030 w1015055 l1015621 w1015625 l1015628 w1015646 l1015695; omega
      have e7 : v 7 = 1 := by clear * - j7 p2 p7 p8 g7 w1015640 l1015643 w1015646 l1015695; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
      have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015696 := L8 (0) (s 2 + q) (by clear * - hs1015647; omega) (by clear * - m2 m3 m4 hs1015627; omega)
      have l1015697 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1015647; omega) (by clear * - hs1015647; omega)
      rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015698 | h1015698
      ·
        have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015698; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015639 l1015642 w1015645 l1015696; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015645 l1015696; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -2 := by clear * - h1015698; omega
        have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015625 l1015628 w1015639 w1015640 l1015642 l1015643 h1015698; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015639 l1015642 w1015645 l1015696; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015645 l1015696; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -1 := by clear * - h1015698; omega
        have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015639 w1015640 l1015642 l1015643 h1015698; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015699 := L8 (0) (s 2 + q) (by clear * - hs1015647; omega) (by clear * - hs1015647; omega)
      have l1015700 := L8 (0) (s 2 + q - 1) (by clear * - hs1015647; omega) (by clear * - hs1015647; omega)
      rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015701 | h1015701
      ·
        have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015701; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015639 l1015642 w1015645 l1015699; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015645 l1015699; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -2 := by clear * - h1015701; omega
        have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015625 l1015628 w1015639 w1015640 l1015642 l1015643 h1015701; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015639 l1015642; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015639 l1015642; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015639 l1015642 w1015645 l1015699; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015645 l1015699; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -1 := by clear * - h1015701; omega
        have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015639 w1015640 l1015642 l1015643 h1015701; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015639 w1015640 l1015642 l1015643; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1015702 := L2 (1) (s 8 + q) (by clear * - hs1015641; omega) (by clear * - m2 hs1015641; omega)
    have l1015703 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs1015641; omega) (by clear * - hs1015641; omega)
    have A1015704 := loc2t (s 2 + q)
    have w1015705 := Wc (s 2) (s 2 + q) (by ring)
    have w1015706 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015707 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015704 (by clear * - m0 m1 hs1014630; omega) (by clear * - hq1 hs1015641; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015705 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015705 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j7 p1 p2 p3 p4 p7 g1 g3 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015705 w1015706 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w1015056 l1015622 w1015705 hR; omega)
    clear A1015704
    rcases hs1015707 with hs1015707 | hs1015707 | hs1015707
    ·
      have l1015708 := L4 (0) (s 2 + q) (by clear * - hs1015707; omega) (by clear * - hs1015707; omega)
      have l1015709 := L4 (0) (s 2 + q - 1) (by clear * - hs1015707; omega) (by clear * - hs1015707; omega)
      rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015710 | h1015710
      ·
        have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015710; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015706 l1015709; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p4 g2 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015639 l1015702 w1015706 l1015709; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -2 := by clear * - h1015710; omega
        have e7 : v 7 = 2 := by clear * - j6 j7 j8 p2 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015625 l1015628 w1015640 l1015703 w1015706 l1015709 h1015710; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k6 p2 p4 g8 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015640 l1015703 w1015706 l1015709 h1015710; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015625 l1015628 w1015706 l1015709; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015706 l1015709; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p4 g2 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015639 l1015702 w1015706 l1015709; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -1 := by clear * - h1015710; omega
        have e7 : v 7 = 1 := by clear * - j5 j6 j7 p2 p5 p6 p7 p8 g5 g7 w1015640 l1015703 w1015706 l1015709 h1015710; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p2 p4 g8 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015640 l1015703 w1015706 l1015709; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015711 := L6 (0) (s 2 + q) (by clear * - hs1015707; omega) (by clear * - m6 hs1015707; omega)
      have l1015712 := L5 (0) (s 2 + q - 1) (by clear * - m9 hlast hs1015043 hs1015627 hs1015707; omega) (by clear * - hs1015707; omega)
      have A1015713 := loc2t (s 1 + q)
      have w1015714 := Wc (s 1) (s 1 + q) (by ring)
      have w1015715 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1015716 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015713 (by clear * - m0 hs1014630; omega) (by clear * - m1 hs1015707; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w1014629 l1015031 w1015055 w1015056 l1015621 l1015622 w1015715 hR; omega)
      clear A1015713
      rcases hs1015716 with hs1015716 | hs1015716
      ·
        have l1015717 := L4 (0) (s 1 + q) (by clear * - hs1015716; omega) (by clear * - hs1015716; omega)
        have l1015718 := L4 (0) (s 1 + q - 1) (by clear * - hs1015716; omega) (by clear * - hs1015716; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015719 | h1015719
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015719; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015714 l1015717; omega
          have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 l1015030 w1015042 l1015045 w1015625 l1015628 w1015639 l1015702 w1015714 l1015717; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -2 := by clear * - h1015719; omega
          have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015625 l1015628 w1015640 l1015703 w1015714 l1015717 h1015719; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k6 p4 g8 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015640 l1015703 w1015714 l1015717 h1015719; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p4 p5 p9 p0 g1 g5 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015625 l1015628 w1015714 l1015717; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015714 l1015717; omega
          have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 g2 w1014628 l1015030 w1015042 l1015045 w1015625 l1015628 w1015639 l1015702 w1015714 l1015717; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -1 := by clear * - h1015719; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015640 l1015703 w1015714 l1015717 h1015719; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 g8 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015640 l1015703 w1015714 l1015717; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015720 := L5 (0) (s 1 + q) (by clear * - hs1015716; omega) (by clear * - hs1015634 hs1015716; omega)
        have l1015721 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1014630; omega) (by clear * - hs1015716; omega)
        have A1015722 := loc2t (s 7 + q)
        have w1015723 := Wc (s 7) (s 7 + q) (by ring)
        have w1015724 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs1015725 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015722 (by clear * - m6 hs1015050; omega) (by clear * - m7 hs1015641; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w1014629 l1015031 w1015056 l1015622 w1015723 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1015722
        rcases hs1015725 with hs1015725 | hs1015725
        ·
          have l1015726 := L1 (1) (s 7 + q) (by clear * - hs1015725; omega) (by clear * - m1 hs1015725; omega)
          have l1015727 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015043; omega) (by clear * - hs1015725; omega)
          have A1015728 := loc2u (s 1 - q)
          have w1015729 := Wc (s 1 - q) (s 1) (by ring)
          have w1015730 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          have hs1015731 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1015725; omega
          clear A1015728
          have l1015732 := L7 (-1) (s 1 - q) (by clear * - hs1015725; omega) (by clear * - m1 hs1015641; omega)
          have l1015733 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1015043; omega) (by clear * - hs1015725; omega)
          have A1015734 := loc2u (s 2 - q)
          have w1015735 := Wc (s 2 - q) (s 2) (by ring)
          have w1015736 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
          have hs1015737 : s 2 - q = (s 8 - 1 * K) := by clear * - hs1015641; omega
          clear A1015734
          have l1015738 := L8 (-1) (s 2 - q) (by clear * - hs1015737; omega) (by clear * - hs1015057 hs1015641; omega)
          have l1015739 := L7 (-1) (s 2 - q - 1) (by clear * - m1 hs1015725; omega) (by clear * - hs1015641; omega)
          have A1015740 := loc2u (s 5 - q)
          have w1015741 := Wc (s 5 - q) (s 5) (by ring)
          have w1015742 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
          have hs1015743 : s 5 - q = (s 1 + 0 * K) := by clear * - hs1015716; omega
          clear A1015740
          have l1015744 := L1 (0) (s 5 - q) (by clear * - hs1015716; omega) (by clear * - m9 hlast hs1015043 hs1015627 hs1015707; omega)
          have l1015745 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1014630; omega) (by clear * - hs1015716; omega)
          have A1015746 := loc2u (s 6 - q)
          have w1015747 := Wc (s 6 - q) (s 6) (by ring)
          have w1015748 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
          have hs1015749 : s 6 - q = (s 2 + 0 * K) := by clear * - hs1015707; omega
          clear A1015746
          have l1015750 := L2 (0) (s 6 - q) (by clear * - hs1015707; omega) (by clear * - m2 hs1015707; omega)
          have l1015751 := L1 (0) (s 6 - q - 1) (by clear * - m9 hlast hs1015043 hs1015627 hs1015716; omega) (by clear * - hs1015707; omega)
          have A1015752 := loc2u (s 7 - q)
          have w1015753 := Wc (s 7 - q) (s 7) (by ring)
          have w1015754 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
          have hs1015755 : s 7 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015752 (by clear * - m4 hs1014630 hs1015043 hs1015707 hs1015716 hs1015725; omega) (by clear * - m7 hs1015057; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j8 p3 p4 p8 g3 g8 w1015056 l1015622 w1015753 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
          clear A1015752
          rcases hs1015755 with hs1015755 | hs1015755
          ·
            have l1015756 := L3 (0) (s 7 - q) (by clear * - hs1015755; omega) (by clear * - m7 hs1015057; omega)
            have l1015757 := L2 (0) (s 7 - q - 1) (by clear * - m4 hs1014630 hs1015050 hs1015707 hs1015716 hs1015725; omega) (by clear * - hs1015755; omega)
            rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015621 w1015625 l1015628 w1015706 l1015712; omega) with h1015758 | h1015758
            ·
              rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015759 | h1015759
              ·
                have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015759; omega
                have e1 : v 1 = 1 := by clear * - h1015758; omega
                have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015639 l1015702 h1015758; omega
                have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
                have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
                have e6 : v 6 = -2 := by clear * - h1015759; omega
                have e7 : v 7 = 2 := by clear * - j6 j7 j8 p4 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 w1015625 l1015628 w1015753 l1015756 h1015759; omega
                have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015622 w1015753 l1015756; omega
                have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
              ·
                have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega
                have e1 : v 1 = 1 := by clear * - h1015758; omega
                have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015639 l1015702 h1015758; omega
                have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
                have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
                have e6 : v 6 = -1 := by clear * - h1015759; omega
                have e7 : v 7 = 1 := by clear * - j5 j6 j7 p4 p5 p6 p7 g5 g7 w1015055 w1015056 l1015621 l1015622 w1015753 l1015756 h1015759; omega
                have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015622 w1015753 l1015756; omega
                have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
            ·
              rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015760 | h1015760
              ·
                have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015760; omega
                have e1 : v 1 = 2 := by clear * - h1015758; omega
                have e2 : v 2 = -2 := by clear * - j0 j1 j2 j6 k2 p1 p2 p4 p6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015625 l1015628 w1015705 l1015711 h1015758 h1015760; omega
                have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015758; omega
                have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
                have e6 : v 6 = -2 := by clear * - h1015760; omega
                have e7 : v 7 = 2 := by clear * - j1 j6 j7 p1 p4 p6 p7 p8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 w1015625 l1015628 w1015640 l1015703 w1015753 l1015756 h1015758 h1015760; omega
                have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015622 w1015753 l1015756; omega
                have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T18
              ·
                have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015758; omega
                have e1 : v 1 = 2 := by clear * - h1015758; omega
                have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015758; omega
                have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
                have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
                have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
                have e6 : v 6 = -1 := by clear * - h1015760; omega
                have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j6 j7 k2 p1 p2 p3 p4 p6 p7 g3 g7 w1014628 l1015030 w1015042 l1015045 w1015055 w1015056 l1015621 l1015622 w1015753 l1015756 h1015758 h1015760; omega
                have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015622 w1015753 l1015756; omega
                have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
                rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
          ·
            have l1015761 := L3 (0) (s 7 - q) (by clear * - hs1015755; omega) (by clear * - hs1015755; omega)
            have l1015762 := L3 (0) (s 7 - q - 1) (by clear * - hs1015755; omega) (by clear * - hs1015755; omega)
            rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015621 w1015625 l1015628 w1015706 l1015712; omega) with h1015763 | h1015763
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega
              have e1 : v 1 = 1 := by clear * - h1015763; omega
              have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015639 l1015702 h1015763; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
              have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 p7 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015621 w1015625 l1015628 w1015754 l1015762; omega
              have e7 : v 7 = 1 := by clear * - j7 g7 w1015753 w1015754 l1015761 l1015762; omega
              have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015622 w1015753 l1015761; omega
              have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015763; omega
              have e1 : v 1 = 2 := by clear * - h1015763; omega
              have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015763; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
              have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 p7 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015621 w1015625 l1015628 w1015754 l1015762; omega
              have e7 : v 7 = 1 := by clear * - j7 g7 w1015753 w1015754 l1015761 l1015762; omega
              have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015056 l1015622 w1015753 l1015761; omega
              have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
        ·
          have l1015764 := L1 (1) (s 7 + q) (by clear * - hs1015725; omega) (by clear * - hs1015725; omega)
          have l1015765 := L1 (1) (s 7 + q - 1) (by clear * - hs1015725; omega) (by clear * - hs1015725; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015705 l1015711 w1015724 l1015765; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1015041 l1015044 w1015724 l1015765; omega
          have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 p7 g2 w1014629 l1015031 w1015041 l1015044 w1015056 l1015622 w1015639 l1015702 w1015724 l1015765; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -1 := by clear * - j2 j6 p2 p6 p7 g2 g6 w1015625 l1015628 w1015639 l1015702 w1015724 l1015765; omega
          have e7 : v 7 = 1 := by clear * - j7 p8 g7 w1015640 l1015703 w1015724 l1015765; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p7 g8 w1014629 l1015031 w1015041 l1015044 w1015056 l1015622 w1015640 l1015703 w1015724 l1015765; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015766 := L6 (0) (s 2 + q) (by clear * - hs1015707; omega) (by clear * - hs1015707; omega)
      have l1015767 := L6 (0) (s 2 + q - 1) (by clear * - hs1015707; omega) (by clear * - hs1015707; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015705 w1015706 l1015766 l1015767; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015706 l1015767; omega
      have e2 : v 2 = -1 := by clear * - j0 j2 k2 p4 g2 w1014629 l1015031 w1015041 l1015044 w1015056 l1015622 w1015639 l1015702 w1015706 l1015767; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015639 l1015702; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
      have e6 : v 6 = -1 := by clear * - j2 j6 p6 g2 g6 w1015625 l1015628 w1015639 l1015702 w1015706 l1015767; omega
      have e7 : v 7 = 1 := by clear * - j7 p2 p7 p8 g7 w1015640 l1015703 w1015706 l1015767; omega
      have e8 : v 8 = -1 := by clear * - j0 j8 k8 p2 p4 g8 w1014629 l1015031 w1015041 l1015044 w1015056 l1015622 w1015640 l1015703 w1015706 l1015767; omega
      have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1015768 := L3 (1) (s 8 + q) (by clear * - hs1015641; omega) (by clear * - hs1015641; omega)
    have l1015769 := L3 (1) (s 8 + q - 1) (by clear * - hs1015641; omega) (by clear * - hs1015641; omega)
    have A1015770 := loc2t (s 2 + q)
    have w1015771 := Wc (s 2) (s 2 + q) (by ring)
    have w1015772 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015773 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015770 (by clear * - m0 m1 hs1014630; omega) (by clear * - hq1 m2 hs1015641; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015771 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015771 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p7 g2 g7 w1015771 w1015772 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w1015056 l1015622 w1015771 hR; omega)
    clear A1015770
    rcases hs1015773 with hs1015773 | hs1015773 | hs1015773
    ·
      have l1015774 := L4 (0) (s 2 + q) (by clear * - hs1015773; omega) (by clear * - hs1015773; omega)
      have l1015775 := L4 (0) (s 2 + q - 1) (by clear * - hs1015773; omega) (by clear * - hs1015773; omega)
      rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015776 | h1015776
      ·
        have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015776; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015772 l1015775; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1015771 w1015772 l1015774 l1015775; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015055 w1015056 l1015621 l1015622 w1015771 l1015774; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -2 := by clear * - h1015776; omega
        have e7 : v 7 = 2 := by clear * - j6 j7 j8 p4 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 w1015625 l1015628 w1015640 l1015769 h1015776; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015640 l1015769; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015771 w1015772 l1015774 l1015775; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015772 l1015775; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1015771 w1015772 l1015774 l1015775; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015055 w1015056 l1015621 l1015622 w1015771 l1015774; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
        have e6 : v 6 = -1 := by clear * - h1015776; omega
        have e7 : v 7 = 1 := by clear * - j5 j6 j7 p4 p5 p6 p7 p8 g5 g7 w1015055 w1015056 l1015621 l1015622 w1015640 l1015769 h1015776; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015640 l1015769; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015777 := L6 (0) (s 2 + q) (by clear * - hs1015773; omega) (by clear * - m6 hs1015773; omega)
      have l1015778 := L5 (0) (s 2 + q - 1) (by clear * - m9 hlast hs1015050 hs1015627 hs1015773; omega) (by clear * - hs1015773; omega)
      have A1015779 := loc2t (s 3 + q)
      have w1015780 := Wc (s 3) (s 3 + q) (by ring)
      have w1015781 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1015782 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015779 (by clear * - m2 hs1015773; omega) (by clear * - hq1 hs1015641; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p4 p8 g3 g8 w1015056 l1015622 w1015781 hR; omega)
      clear A1015779
      rcases hs1015782 with hs1015782 | hs1015782
      ·
        have l1015783 := L6 (0) (s 3 + q) (by clear * - hs1015782; omega) (by clear * - hs1015782; omega)
        have l1015784 := L6 (0) (s 3 + q - 1) (by clear * - hs1015782; omega) (by clear * - hs1015782; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015621 w1015625 l1015628 w1015772 l1015778; omega) with h1015785 | h1015785
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega
          have e1 : v 1 = 1 := by clear * - h1015785; omega
          have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 g2 w1014629 l1015031 w1015771 l1015777 w1015780 l1015783 h1015785; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015771 l1015777 w1015780 l1015783; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015621 w1015625 l1015628 w1015780 l1015783; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1015640 l1015769 w1015780 l1015783; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015640 l1015769; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015785; omega
          have e1 : v 1 = 2 := by clear * - h1015785; omega
          have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015785; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1015771 l1015777 w1015780 l1015783; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -1 := by clear * - j0 j1 j2 j3 j6 k2 p1 p2 p3 p6 g3 g6 w1014628 w1014629 l1015030 l1015031 w1015055 l1015621 w1015625 l1015628 w1015780 l1015783 h1015785; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1015640 l1015769 w1015780 l1015783; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015640 l1015769; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
      ·
        have l1015786 := L7 (0) (s 3 + q) (by clear * - hs1015782; omega) (by clear * - hq1 hs1015641; omega)
        have l1015787 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1015773; omega) (by clear * - hs1015782; omega)
        have A1015788 := loc2t (s 7 + q)
        have w1015789 := Wc (s 7) (s 7 + q) (by ring)
        have w1015790 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs1015791 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015788 (by clear * - m6 hs1015043; omega) (by clear * - m4 m9 hlast hs1014630 hs1015627 hs1015782; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 g1 g3 g8 w1014629 l1015031 w1015056 l1015622 w1015789 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j3 j7 p1 p3 p4 g1 g3 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015789 w1015790 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w1015056 l1015622 w1015789 hR; omega)
        clear A1015788
        rcases hs1015791 with hs1015791 | hs1015791
        ·
          have l1015792 := L1 (1) (s 7 + q) (by clear * - hs1015791; omega) (by clear * - m1 hs1015791; omega)
          have l1015793 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1015050; omega) (by clear * - hs1015791; omega)
          have A1015794 := loc2t (s 9 + q)
          have w1015795 := Wc (s 9) (s 9 + q) (by ring)
          have w1015796 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
          have hs1015797 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m9 hlast hs1014630 hs1015627 hs1015641; omega
          clear A1015794
          have l1015798 := L3 (1) (s 9 + q) (by clear * - hs1015797; omega) (by clear * - hs1015797; omega)
          have l1015799 := L3 (1) (s 9 + q - 1) (by clear * - hs1015797; omega) (by clear * - hs1015797; omega)
          have A1015800 := loc2u (s 1 - q)
          have w1015801 := Wc (s 1 - q) (s 1) (by ring)
          have w1015802 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          have hs1015803 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1015791; omega
          clear A1015800
          have l1015804 := L7 (-1) (s 1 - q) (by clear * - hs1015791; omega) (by clear * - m1 m2 hs1015641; omega)
          have l1015805 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1015043; omega) (by clear * - hs1015791; omega)
          have A1015806 := loc2u (s 2 - q)
          have w1015807 := Wc (s 2 - q) (s 2) (by ring)
          have w1015808 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
          exfalso; (have hR := rU_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015806 (by clear * - m1 hs1015803; omega) (by clear * - m2 hs1015641; omega); clear * - j3 j8 p3 p4 p8 g3 g8 w1015056 l1015622 w1015807 hR; omega)
        ·
          have l1015809 := L1 (1) (s 7 + q) (by clear * - hs1015791; omega) (by clear * - hs1015791; omega)
          have l1015810 := L1 (1) (s 7 + q - 1) (by clear * - hs1015791; omega) (by clear * - hs1015791; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p3 p4 p7 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015771 l1015777 w1015790 l1015810; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1015041 l1015044 w1015790 l1015810; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p7 g2 w1015771 l1015777 w1015790 l1015810; omega
          have e3 : v 3 = 1 := by clear * - j1 j3 p1 p3 p4 p7 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015771 l1015777 w1015790 l1015810; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 p7 g6 w1015772 l1015778 w1015790 l1015810; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 p4 p8 g1 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015640 l1015769 w1015790 l1015810; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015640 l1015769; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015811 := L6 (0) (s 2 + q) (by clear * - hs1015773; omega) (by clear * - hs1015773; omega)
      have l1015812 := L6 (0) (s 2 + q - 1) (by clear * - hs1015773; omega) (by clear * - hs1015773; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015771 w1015772 l1015811 l1015812; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015772 l1015812; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w1015771 w1015772 l1015811 l1015812; omega
      have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015771 w1015772 l1015811 l1015812; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015625 l1015628; omega
      have e6 : v 6 = -1 := by clear * - j1 j6 p1 p2 p6 g1 g6 w1014628 l1015030 w1015055 l1015621 w1015625 l1015628 w1015772 l1015812; omega
      have e7 : v 7 = 1 := by clear * - j1 j7 p1 p2 p4 p7 p8 g1 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015640 l1015769 w1015772 l1015812; omega
      have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015640 l1015769; omega
      have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11

theorem sub1015630 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)))
    (hs1015627 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015621 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
  have l1015622 := L8 (0) (s 4 + q - 1) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
  have w1015625 := Wc (s 5) (s 5 + q) (by ring)
  have w1015626 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l1015628 := L8 (0) (s 5 + q) (by clear * - hs1015627; omega) (by clear * - hs1015627; omega)
  have l1015629 := L8 (0) (s 5 + q - 1) (by clear * - hs1015627; omega) (by clear * - hs1015627; omega)
  have A1015631 := loc2u (s 9 - q)
  have w1015632 := Wc (s 9 - q) (s 9) (by ring)
  have w1015633 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
  have hs1015634 : ((s 5 + 0 * K) < s 9 - q ∧ s 9 - q < (s 6 + 0 * K)) := by clear * - m9 hlast hs1015050 hs1015627; omega
  clear A1015631
  have l1015635 := L5 (0) (s 9 - q) (by clear * - hs1015627; omega) (by clear * - hs1015634; omega)
  have l1015636 := L5 (0) (s 9 - q - 1) (by clear * - hs1015627; omega) (by clear * - hs1015634; omega)
  exact sub1015637 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015627 hs1015634

theorem sub1015623 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    (hs1015057 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l1015621 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
  have l1015622 := L8 (0) (s 4 + q - 1) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
  have A1015624 := loc2t (s 5 + q)
  have w1015625 := Wc (s 5) (s 5 + q) (by ring)
  have w1015626 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs1015627 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015624 (by clear * - m4 hs1015057; omega) (by clear * - m5 hs1015050; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p5 p9 p0 g1 g3 g9 w1014628 l1015030 w1015056 l1015622 w1015626 hR; omega)
  clear A1015624
  rcases hs1015627 with hs1015627 | hs1015627
  ·
    have l1015628 := L8 (0) (s 5 + q) (by clear * - hs1015627; omega) (by clear * - hs1015627; omega)
    have l1015629 := L8 (0) (s 5 + q - 1) (by clear * - hs1015627; omega) (by clear * - hs1015627; omega)
    exact sub1015630 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057 hs1015627
  ·
    have l1015813 := L9 (0) (s 5 + q) (by clear * - hs1015627; omega) (by clear * - m5 hs1015043; omega)
    have l1015814 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015057; omega) (by clear * - hs1015627; omega)
    have A1015815 := loc2u (s 9 - q)
    have w1015816 := Wc (s 9 - q) (s 9) (by ring)
    have w1015817 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1015818 : s 9 - q = (s 5 + 0 * K) := by clear * - hs1015627; omega
    clear A1015815
    have l1015819 := L5 (0) (s 9 - q) (by clear * - hs1015627; omega) (by clear * - m9 hlast hs1015043; omega)
    have l1015820 := L4 (0) (s 9 - q - 1) (by clear * - hs1015057; omega) (by clear * - hs1015627; omega)
    have A1015821 := loc2t (s 8 + q)
    have w1015822 := Wc (s 8) (s 8 + q) (by ring)
    have w1015823 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1015824 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015821 (by clear * - m6 m7 hs1015043; omega) (by clear * - hq1 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 g1 g3 g8 w1014629 l1015031 w1015056 l1015622 w1015823 hR; omega); (next => clear * - j1 j8 p1 g1 g8 w1015822 w1015823 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w1015056 l1015622 w1015823 hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w1015056 l1015622 w1015823 hR; omega); (next => clear * - hR; omega)
    clear A1015821
    rcases hs1015824 with hs1015824 | hs1015824 | hs1015824
    ·
      have l1015825 := L1 (1) (s 8 + q) (by clear * - hs1015824; omega) (by clear * - hs1015824; omega)
      have l1015826 := L1 (1) (s 8 + q - 1) (by clear * - hs1015824; omega) (by clear * - hs1015824; omega)
      have A1015827 := loc2u (s 2 - q)
      have w1015828 := Wc (s 2 - q) (s 2) (by ring)
      have w1015829 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1015830 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015827 (by clear * - hs1015824; omega) (by clear * - m2 m3 hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w1015056 l1015622 w1015828 hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w1015056 l1015622 w1015828 hR; omega)
      clear A1015827
      have l1015831 := L8 (-1) (s 2 - q) (by clear * - hs1015824; omega) (by clear * - hs1015830; omega)
      have l1015832 := L8 (-1) (s 2 - q - 1) (by clear * - hs1015824; omega) (by clear * - hs1015830; omega)
      have A1015833 := loc2u (s 5 - q)
      have w1015834 := Wc (s 5 - q) (s 5) (by ring)
      have w1015835 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs1015836 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) ∨ s 5 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015833 (by clear * - m4 hs1014630; omega) (by clear * - m5 m6 m7 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p5 g1 g5 w1015055 l1015621 w1015822 l1015825 w1015834 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w1015055 l1015621 w1015822 l1015825 w1015834 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w1015055 l1015621 w1015822 l1015825 w1015834 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1015833
      rcases hs1015836 with hs1015836 | hs1015836 | hs1015836 | hs1015836
      ·
        have l1015837 := L1 (0) (s 5 - q) (by clear * - hs1015836; omega) (by clear * - m1 hs1015836; omega)
        have l1015838 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1014630; omega) (by clear * - hs1015836; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015839 | h1015839
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015839; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015822 l1015825 w1015834 l1015837; omega
          have e6 : v 6 = -2 := by clear * - h1015839; omega
          have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015822 w1015823 l1015825 l1015826 w1015834 l1015837 h1015839; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015822 l1015825; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015822 l1015825 w1015834 l1015837; omega
          have e6 : v 6 = -1 := by clear * - h1015839; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015822 w1015823 l1015825 l1015826 h1015839; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015840 := L1 (0) (s 5 - q) (by clear * - hs1015836; omega) (by clear * - hs1015836; omega)
        have l1015841 := L1 (0) (s 5 - q - 1) (by clear * - hs1015836; omega) (by clear * - hs1015836; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015842 | h1015842
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015842; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015822 l1015825 w1015834 l1015840; omega
          have e6 : v 6 = -2 := by clear * - h1015842; omega
          have e7 : v 7 = 2 := by clear * - j6 j7 j8 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 l1015621 w1015822 w1015823 l1015825 l1015826 w1015834 l1015840 h1015842; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015822 l1015825; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015055 l1015621 w1015822 l1015825 w1015834 l1015840; omega
          have e6 : v 6 = -1 := by clear * - h1015842; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015822 w1015823 l1015825 l1015826 h1015842; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015843 := L3 (0) (s 5 - q) (by clear * - hs1015836; omega) (by clear * - m5 m6 m7 hs1015057; omega)
        have l1015844 := L2 (0) (s 5 - q - 1) (by clear * - m2 hs1015836; omega) (by clear * - hs1015836; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015845 | h1015845
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015845; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015834 l1015843; omega
          have e6 : v 6 = -2 := by clear * - h1015845; omega
          have e7 : v 7 = 2 := by clear * - j6 j7 j8 p4 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 w1015822 w1015823 l1015825 l1015826 w1015834 l1015843 h1015845; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015822 l1015825; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015834 l1015843; omega
          have e6 : v 6 = -1 := by clear * - h1015845; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015822 w1015823 l1015825 l1015826 h1015845; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015846 := L3 (0) (s 5 - q) (by clear * - hs1015836; omega) (by clear * - hs1015836; omega)
        have l1015847 := L3 (0) (s 5 - q - 1) (by clear * - hs1015836; omega) (by clear * - hs1015836; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015848 | h1015848
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015848; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015834 l1015846; omega
          have e6 : v 6 = -2 := by clear * - h1015848; omega
          have e7 : v 7 = 2 := by clear * - j6 j7 j8 p4 p6 p7 p8 g8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 w1015822 w1015823 l1015825 l1015826 w1015834 l1015846 h1015848; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p4 p9 p0 g1 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015822 l1015825; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1015030 w1015055 l1015621 w1015822 l1015825; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1015822 l1015825 w1015828 l1015831; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015828 l1015831; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015834 l1015846; omega
          have e6 : v 6 = -1 := by clear * - h1015848; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1015055 l1015621 w1015822 w1015823 l1015825 l1015826 h1015848; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1015822 w1015823 l1015825 l1015826; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015849 := L2 (1) (s 8 + q) (by clear * - hs1015824; omega) (by clear * - m2 hs1015824; omega)
      have l1015850 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs1015824; omega) (by clear * - hs1015824; omega)
      have A1015851 := loc2u (s 2 - q)
      have w1015852 := Wc (s 2 - q) (s 2) (by ring)
      have w1015853 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1015854 : s 2 - q = (s 8 - 1 * K) := by clear * - hs1015824; omega
      clear A1015851
      have l1015855 := L8 (-1) (s 2 - q) (by clear * - hs1015854; omega) (by clear * - hs1015057 hs1015824; omega)
      have l1015856 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs1015824; omega) (by clear * - hs1015854; omega)
      have A1015857 := loc2u (s 8 - q)
      have w1015858 := Wc (s 8 - q) (s 8) (by ring)
      have w1015859 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      have hs1015860 : ((s 3 + 0 * K) < s 8 - q ∧ s 8 - q < (s 4 + 0 * K)) := by have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015857 (by clear * - hq1 hs1015824; omega) (by clear * - hs1015057; omega); rcases hR with hR | hR | hR; (next => clear * - j3 j8 p3 p4 g3 g8 w1015056 l1015622 w1015859 hR; omega); (next => clear * - j3 j8 p3 p4 g3 g8 w1015056 l1015622 w1015859 hR; omega); (next => clear * - hR; omega)
      clear A1015857
      have l1015861 := L3 (0) (s 8 - q) (by clear * - hs1015860; omega) (by clear * - hs1015057; omega)
      have l1015862 := L3 (0) (s 8 - q - 1) (by clear * - hs1015860; omega) (by clear * - hs1015057; omega)
      have A1015863 := loc2u (s 5 - q)
      have w1015864 := Wc (s 5 - q) (s 5) (by ring)
      have w1015865 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs1015866 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) ∨ s 5 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015863 (by clear * - m4 hs1014630; omega) (by clear * - m5 m6 m7 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g1 g3 g5 w1014629 l1015031 w1015055 w1015056 l1015621 l1015622 w1015864 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015864 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015864 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1015863
      rcases hs1015866 with hs1015866 | hs1015866 | hs1015866 | hs1015866
      ·
        have l1015867 := L1 (0) (s 5 - q) (by clear * - hs1015866; omega) (by clear * - m1 hs1015866; omega)
        have l1015868 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1014630; omega) (by clear * - hs1015866; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 p4 g1 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 w1015859 l1015862; omega) with h1015869 | h1015869
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015870 | h1015870
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015870; omega
            have e1 : v 1 = 1 := by clear * - h1015869; omega
            have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015822 l1015849 h1015869; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j0 j1 j5 k6 p1 p4 p5 g5 w1014629 l1015031 w1015055 w1015056 l1015621 l1015622 w1015864 l1015867 h1015869 h1015870; omega
            have e6 : v 6 = -2 := by clear * - h1015870; omega
            have e7 : v 7 = 2 := by clear * - j0 j1 j6 j7 j8 k6 p1 p4 p6 p7 p8 g8 w1014629 l1015031 w1015041 l1015044 w1015056 l1015622 w1015823 l1015850 w1015864 l1015867 h1015869 h1015870; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 j8 k6 p1 p4 g8 w1014629 l1015031 w1015056 l1015622 w1015823 l1015850 h1015869 h1015870; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega
            have e1 : v 1 = 1 := by clear * - h1015869; omega
            have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015822 l1015849 h1015869; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g3 g5 w1014629 l1015031 w1015055 w1015056 l1015621 l1015622 w1015864 l1015867 h1015869; omega
            have e6 : v 6 = -1 := by clear * - h1015870; omega
            have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p8 g3 g5 g7 w1014629 l1015031 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 h1015869 h1015870; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 j8 k8 p1 p4 g8 w1014629 l1015031 w1015056 l1015622 w1015823 l1015850 h1015869; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p4 p5 g5 w1014629 l1015031 w1015042 l1015045 w1015055 w1015056 l1015621 l1015622; omega) with h1015871 | h1015871
          ·
            rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015872 | h1015872
            ·
              have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015872; omega
              have e1 : v 1 = 2 := by clear * - h1015869; omega
              have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015869; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - h1015871; omega
              have e6 : v 6 = -2 := by clear * - h1015872; omega
              have e7 : v 7 = 2 := by clear * - j1 j5 j6 j7 p1 p4 p5 p6 p7 p8 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 w1015859 l1015862 h1015869 h1015871 h1015872; omega
              have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
              have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T18
            ·
              have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015869; omega
              have e1 : v 1 = 2 := by clear * - h1015869; omega
              have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015869; omega
              have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
              have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
              have e5 : v 5 = 1 := by clear * - h1015871; omega
              have e6 : v 6 = -1 := by clear * - h1015872; omega
              have e7 : v 7 = 1 := by clear * - j1 j6 j7 p1 p4 p6 p7 p8 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015859 l1015862 w1015864 l1015867 h1015869 h1015872; omega
              have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
              have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
              rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015869; omega
            have e1 : v 1 = 2 := by clear * - h1015869; omega
            have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015869; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 2 := by clear * - h1015871; omega
            have e6 : v 6 = -2 := by clear * - j0 j1 j2 j3 j5 j6 k2 k6 p1 p2 p3 p4 p5 p6 g3 w1014628 w1014629 l1015030 l1015031 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 h1015869 h1015871; omega
            have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 p8 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015859 l1015862 h1015871; omega
            have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T21
      ·
        have l1015873 := L1 (0) (s 5 - q) (by clear * - hs1015866; omega) (by clear * - hs1015866; omega)
        have l1015874 := L1 (0) (s 5 - q - 1) (by clear * - hs1015866; omega) (by clear * - hs1015866; omega)
        rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015875 | h1015875
        ·
          have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015875; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p5 g1 w1014628 l1015030 w1015865 l1015874; omega
          have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 p5 g2 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015822 l1015849 w1015865 l1015874; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1015864 w1015865 l1015873 l1015874; omega
          have e6 : v 6 = -2 := by clear * - h1015875; omega
          have e7 : v 7 = 2 := by clear * - j0 j6 j7 j8 k6 p4 p5 p6 p7 p8 g8 w1014628 w1014629 l1015030 l1015031 w1015041 l1015044 w1015056 l1015622 w1015823 l1015850 w1015864 w1015865 l1015873 l1015874 h1015875; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j4 j9 p1 p4 p5 p9 p0 g1 g4 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015865 l1015874; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p5 g1 w1014628 l1015030 w1015865 l1015874; omega
          have e2 : v 2 = -1 := by clear * - j0 j2 k2 p2 p4 p5 g2 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015822 l1015849 w1015865 l1015874; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
          have e5 : v 5 = 1 := by clear * - j5 g5 w1015864 w1015865 l1015873 l1015874; omega
          have e6 : v 6 = -1 := by clear * - h1015875; omega
          have e7 : v 7 = 1 := by clear * - j5 j6 j7 p6 p7 p8 g5 g7 w1015823 l1015850 w1015865 l1015874 h1015875; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p5 g8 w1014628 w1014629 l1015030 l1015031 w1015056 l1015622 w1015823 l1015850 w1015865 l1015874; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015876 := L3 (0) (s 5 - q) (by clear * - hs1015866; omega) (by clear * - m5 m6 m7 hs1015057; omega)
        have l1015877 := L2 (0) (s 5 - q - 1) (by clear * - m2 hs1015866; omega) (by clear * - hs1015866; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 p4 g1 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 w1015859 l1015862; omega) with h1015878 | h1015878
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015879 | h1015879
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015879; omega
            have e1 : v 1 = 1 := by clear * - h1015878; omega
            have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015822 l1015849 h1015878; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015876; omega
            have e6 : v 6 = -2 := by clear * - h1015879; omega
            have e7 : v 7 = 2 := by clear * - j1 j6 j7 j8 p1 p4 p6 p7 p8 g8 w1015041 l1015044 w1015056 l1015622 w1015823 l1015850 w1015864 l1015876 h1015878 h1015879; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 j8 k6 p1 p4 g8 w1014629 l1015031 w1015056 l1015622 w1015823 l1015850 h1015878 h1015879; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j6 j9 k2 p1 p2 p3 p4 p6 p9 p0 g1 g3 g9 w1015041 w1015042 l1015044 l1015045 w1015056 l1015622 h1015879; omega
            have e1 : v 1 = 1 := by clear * - h1015878; omega
            have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015822 l1015849 h1015878; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015876; omega
            have e6 : v 6 = -1 := by clear * - h1015879; omega
            have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p8 g3 g5 g7 w1014629 l1015031 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 h1015878 h1015879; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 j8 k8 p1 p4 g8 w1014629 l1015031 w1015056 l1015622 w1015823 l1015850 h1015878; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015880 | h1015880
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015880; omega
            have e1 : v 1 = 2 := by clear * - h1015878; omega
            have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015878; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015876; omega
            have e6 : v 6 = -2 := by clear * - h1015880; omega
            have e7 : v 7 = 2 := by clear * - j1 j6 j7 p1 p4 p6 p7 p8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 w1015859 l1015862 w1015864 l1015876 h1015878 h1015880; omega
            have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T18
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015878; omega
            have e1 : v 1 = 2 := by clear * - h1015878; omega
            have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015878; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015876; omega
            have e6 : v 6 = -1 := by clear * - h1015880; omega
            have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j6 j7 k2 p1 p2 p3 p4 p6 p7 p8 g3 g7 w1014628 l1015030 w1015042 l1015045 w1015055 w1015056 l1015621 l1015622 w1015859 l1015862 h1015878 h1015880; omega
            have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
      ·
        have l1015881 := L3 (0) (s 5 - q) (by clear * - hs1015866; omega) (by clear * - hs1015866; omega)
        have l1015882 := L3 (0) (s 5 - q - 1) (by clear * - hs1015866; omega) (by clear * - hs1015866; omega)
        rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j1 p1 p4 g1 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 w1015859 l1015862; omega) with h1015883 | h1015883
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015884 | h1015884
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015884; omega
            have e1 : v 1 = 1 := by clear * - h1015883; omega
            have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015822 l1015849 h1015883; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015881; omega
            have e6 : v 6 = -2 := by clear * - h1015884; omega
            have e7 : v 7 = 2 := by clear * - j1 j6 j7 j8 p1 p4 p6 p7 p8 g8 w1015041 l1015044 w1015056 l1015622 w1015823 l1015850 w1015864 l1015881 h1015883 h1015884; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 j8 k6 p1 p4 g8 w1014629 l1015031 w1015056 l1015622 w1015823 l1015850 h1015883 h1015884; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j6 j9 k2 p1 p2 p3 p4 p6 p9 p0 g1 g3 g9 w1015041 w1015042 l1015044 l1015045 w1015056 l1015622 h1015884; omega
            have e1 : v 1 = 1 := by clear * - h1015883; omega
            have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015622 w1015822 l1015849 h1015883; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015881; omega
            have e6 : v 6 = -1 := by clear * - h1015884; omega
            have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p8 g3 g5 g7 w1014629 l1015031 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 h1015883 h1015884; omega
            have e8 : v 8 = -1 := by clear * - j0 j1 j8 k8 p1 p4 g8 w1014629 l1015031 w1015056 l1015622 w1015823 l1015850 h1015883; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p4 g6 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622; omega) with h1015885 | h1015885
          ·
            have e0 : v 0 = -2 := by clear * - j0 k6 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015885; omega
            have e1 : v 1 = 2 := by clear * - h1015883; omega
            have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015883; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015881; omega
            have e6 : v 6 = -2 := by clear * - h1015885; omega
            have e7 : v 7 = 2 := by clear * - j1 j6 j7 p1 p4 p6 p7 p8 w1014628 l1015030 w1015041 l1015044 w1015055 w1015056 l1015621 l1015622 w1015823 l1015850 w1015859 l1015862 w1015864 l1015881 h1015883 h1015885; omega
            have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T18
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015883; omega
            have e1 : v 1 = 2 := by clear * - h1015883; omega
            have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 h1015883; omega
            have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015622 w1015822 l1015849; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015864 l1015881; omega
            have e6 : v 6 = -1 := by clear * - h1015885; omega
            have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j6 j7 k2 p1 p2 p3 p4 p6 p7 p8 g3 g7 w1014628 l1015030 w1015042 l1015045 w1015055 w1015056 l1015621 l1015622 w1015859 l1015862 h1015883 h1015885; omega
            have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015859 l1015862; omega
            have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
    ·
      have l1015886 := L3 (1) (s 8 + q) (by clear * - hs1015824; omega) (by clear * - hs1015824; omega)
      have l1015887 := L3 (1) (s 8 + q - 1) (by clear * - hs1015824; omega) (by clear * - hs1015824; omega)
      have A1015888 := loc2t (s 9 + q)
      have w1015889 := Wc (s 9) (s 9 + q) (by ring)
      have w1015890 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
      have hs1015891 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m8 m9 hlast hs1014630 hs1015824; omega
      clear A1015888
      have l1015892 := L3 (1) (s 9 + q) (by clear * - hs1015891; omega) (by clear * - hs1015891; omega)
      have l1015893 := L3 (1) (s 9 + q - 1) (by clear * - hs1015891; omega) (by clear * - hs1015891; omega)
      have A1015894 := loc2u (s 2 - q)
      have w1015895 := Wc (s 2 - q) (s 2) (by ring)
      have w1015896 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs1015897 : ((s 6 - 1 * K) < s 2 - q ∧ s 2 - q < (s 7 - 1 * K)) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015894 (by clear * - m0 m1 hs1015043; omega) (by clear * - m2 hs1015824; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j7 p7 g2 g7 w1015895 w1015896 hR; omega); (next => clear * - j3 j8 p3 p4 p8 g3 g8 w1015056 l1015622 w1015895 hR; omega)
      clear A1015894
      have l1015898 := L6 (-1) (s 2 - q) (by clear * - hs1015897; omega) (by clear * - hs1015897; omega)
      have l1015899 := L6 (-1) (s 2 - q - 1) (by clear * - hs1015897; omega) (by clear * - hs1015897; omega)
      have A1015900 := loc2u (s 1 - q)
      have w1015901 := Wc (s 1 - q) (s 1) (by ring)
      have w1015902 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs1015903 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 hs1015043 hs1015897; omega
      clear A1015900
      have l1015904 := L6 (-1) (s 1 - q) (by clear * - hs1015903; omega) (by clear * - hs1015903; omega)
      have l1015905 := L6 (-1) (s 1 - q - 1) (by clear * - hs1015903; omega) (by clear * - hs1015903; omega)
      have A1015906 := loc2u (s 5 - q)
      have w1015907 := Wc (s 5 - q) (s 5) (by ring)
      have w1015908 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs1015909 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) ∨ s 5 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015906 (by clear * - m4 hs1014630; omega) (by clear * - m0 m1 m2 m5 hs1015043 hs1015057 hs1015824; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j3 j5 p1 p2 p3 p4 p5 g1 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899 w1015907 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015907 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015907 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1015906
      rcases hs1015909 with hs1015909 | hs1015909 | hs1015909 | hs1015909
      ·
        have l1015910 := L1 (0) (s 5 - q) (by clear * - hs1015909; omega) (by clear * - m1 hs1015909; omega)
        have l1015911 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1014630; omega) (by clear * - hs1015909; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015896 l1015899; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1015895 w1015896 l1015898 l1015899; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j3 j5 p2 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899 w1015907 l1015910; omega
        have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w1015896 l1015899 w1015907 l1015910; omega
        have e7 : v 7 = 1 := by clear * - j1 j7 p1 p2 p4 p7 p8 g1 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015887 w1015896 l1015899; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015823 l1015887; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015912 := L1 (0) (s 5 - q) (by clear * - hs1015909; omega) (by clear * - hs1015909; omega)
        have l1015913 := L1 (0) (s 5 - q - 1) (by clear * - hs1015909; omega) (by clear * - hs1015909; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015896 l1015899; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1015895 w1015896 l1015898 l1015899; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j3 j5 p2 p3 p4 p5 g3 g5 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899 w1015907 l1015912; omega
        have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w1015896 l1015899 w1015907 l1015912; omega
        have e7 : v 7 = 1 := by clear * - j1 j7 p1 p2 p4 p7 p8 g1 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015887 w1015896 l1015899; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015823 l1015887; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015914 := L3 (0) (s 5 - q) (by clear * - hs1015909; omega) (by clear * - m0 m1 m2 m5 hs1015043 hs1015057 hs1015824; omega)
        have l1015915 := L2 (0) (s 5 - q - 1) (by clear * - m2 hs1015909; omega) (by clear * - hs1015909; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015896 l1015899; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1015895 w1015896 l1015898 l1015899; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015907 l1015914; omega
        have e6 : v 6 = -1 := by clear * - j2 j6 p4 p5 p6 g2 g6 w1015055 w1015056 l1015621 l1015622 w1015896 l1015899 w1015907 w1015908 l1015914 l1015915; omega
        have e7 : v 7 = 1 := by clear * - j1 j7 p1 p2 p4 p7 p8 g1 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015887 w1015896 l1015899; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015823 l1015887; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015916 := L3 (0) (s 5 - q) (by clear * - hs1015909; omega) (by clear * - hs1015909; omega)
        have l1015917 := L3 (0) (s 5 - q - 1) (by clear * - hs1015909; omega) (by clear * - hs1015909; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j9 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015896 l1015899; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1015895 w1015896 l1015898 l1015899; omega
        have e3 : v 3 = 1 := by clear * - j1 j3 p1 p2 p3 p4 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015895 w1015896 l1015898 l1015899; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015621 l1015622; omega
        have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w1015055 w1015056 l1015621 l1015622 w1015907 l1015916; omega
        have e6 : v 6 = -1 := by clear * - j1 j6 p1 p2 p4 p6 g1 g6 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015896 l1015899 w1015907 l1015916; omega
        have e7 : v 7 = 1 := by clear * - j1 j7 p1 p2 p4 p7 p8 g1 g7 w1014628 l1015030 w1015055 w1015056 l1015621 l1015622 w1015823 l1015887 w1015896 l1015899; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 g8 w1015056 l1015622 w1015823 l1015887; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015056 l1015622; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11

theorem sub1015053 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    (hs1015050 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  have A1015054 := loc2t (s 4 + q)
  have w1015055 := Wc (s 4) (s 4 + q) (by ring)
  have w1015056 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1015057 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015054 (by clear * - hA m0 m1 m2 m3 hs1014630 hs1015043; omega) (by clear * - m4 m5 hs1015043; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 g1 g3 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 l1015030 w1015055 w1015056 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1014628 l1015030 w1015055 hR; omega)
  clear A1015054
  rcases hs1015057 with hs1015057 | hs1015057 | hs1015057 | hs1015057
  ·
    have l1015058 := L6 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
    have l1015059 := L6 (0) (s 4 + q - 1) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
    have A1015060 := loc2u (s 8 - q)
    have w1015061 := Wc (s 8 - q) (s 8) (by ring)
    have w1015062 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs1015063 : ((s 5 + 0 * K) < s 8 - q ∧ s 8 - q < (s 6 + 0 * K)) := by have hR := rU_30_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015060 (by clear * - m7 hs1015057; omega) (by clear * - m8 m9 hlast hs1015043; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 p8 g1 g3 g7 w1014628 w1014629 l1015030 l1015031 w1015056 l1015059 w1015062 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 p8 g1 g3 g7 w1014628 w1014629 l1015030 l1015031 w1015056 l1015059 w1015062 hR; omega); (next => clear * - hR; omega)
    clear A1015060
    have l1015064 := L5 (0) (s 8 - q) (by clear * - hs1015063; omega) (by clear * - hs1015063; omega)
    have l1015065 := L5 (0) (s 8 - q - 1) (by clear * - hs1015063; omega) (by clear * - hs1015063; omega)
    have A1015066 := loc2t (s 2 + q)
    have w1015067 := Wc (s 2) (s 2 + q) (by ring)
    have w1015068 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015069 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015066 (by clear * - m0 m1 hs1014630; omega) (by clear * - m2 m3 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p5 g2 g5 w1015067 w1015068 hR; omega); (next => clear * - j3 j5 p3 p4 p5 g3 g5 w1015055 w1015056 l1015058 l1015059 w1015067 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1015066
    rcases hs1015069 with hs1015069 | hs1015069 | hs1015069
    ·
      have l1015070 := L4 (0) (s 2 + q) (by clear * - hs1015069; omega) (by clear * - hs1015069; omega)
      have l1015071 := L4 (0) (s 2 + q - 1) (by clear * - hs1015069; omega) (by clear * - hs1015069; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w1014629 l1015031 w1015041 l1015044 w1015056 l1015059 w1015061 l1015064 w1015068 l1015071; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015068 l1015071; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w1015067 w1015068 l1015070 l1015071; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015055 w1015056 l1015058 l1015059 w1015067 l1015070; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015058 l1015059; omega
      have e5 : v 5 = 1 := by clear * - j5 j9 p4 p5 p9 p0 g5 g9 w1014629 l1015031 w1015055 w1015056 l1015058 l1015059 w1015061 l1015064; omega
      have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w1014629 l1015031 w1015056 l1015059 w1015061 l1015064; omega
      have e7 : v 7 = 1 := by clear * - j7 j9 p4 p7 p8 p9 p0 g7 g9 w1014629 l1015031 w1015056 l1015059 w1015061 w1015062 l1015064 l1015065; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1015061 w1015062 l1015064 l1015065; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015061 l1015064; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015072 := L6 (0) (s 2 + q) (by clear * - hs1015069; omega) (by clear * - m2 m3 hs1015057; omega)
      have l1015073 := L5 (0) (s 2 + q - 1) (by clear * - hs1015063 hs1015069; omega) (by clear * - hs1015069; omega)
      rcases (show v 1 = 1 ∨ v 1 = 2 from by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g1 g3 w1014629 l1015031 w1015041 l1015044 w1015056 l1015059; omega) with h1015074 | h1015074
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j5 j9 k2 p1 p2 p3 p4 p5 p9 p0 g1 g3 g5 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015058 l1015059 w1015061 l1015064; omega
        have e1 : v 1 = 1 := by clear * - h1015074; omega
        have e2 : v 2 = -1 := by clear * - j0 j1 j2 k2 p1 p2 p4 g2 w1014629 l1015031 w1015056 l1015059 w1015067 l1015072 h1015074; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015059 w1015067 l1015072; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015058 l1015059; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 g3 g5 w1014629 l1015031 w1015055 w1015056 l1015058 l1015059 w1015068 l1015073 h1015074; omega
        have e6 : v 6 = -1 := by clear * - j0 j1 j6 k6 p1 p2 p4 p6 g6 w1014629 l1015031 w1015056 l1015059 w1015068 l1015073 h1015074; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 p8 g3 g7 w1014629 l1015031 w1015056 l1015059 w1015062 l1015065 w1015068 l1015073 h1015074; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015061 w1015062 l1015064 l1015065; omega
        have e9 : v 9 = 1 := by clear * - j5 j9 p4 p5 p9 p0 g5 g9 w1014629 l1015031 w1015055 w1015056 l1015058 l1015059 w1015061 l1015064; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014629 l1015031 w1015041 l1015044 w1015056 l1015059 h1015074; omega
        have e1 : v 1 = 2 := by clear * - h1015074; omega
        have e2 : v 2 = -2 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 g3 w1014629 l1015031 w1015041 l1015044 w1015056 l1015059 h1015074; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015059 w1015067 l1015072; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015058 l1015059; omega
        have e5 : v 5 = 1 := by clear * - j5 j9 p4 p5 p9 p0 g5 g9 w1014629 l1015031 w1015055 w1015056 l1015058 l1015059 w1015061 l1015064; omega
        have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w1014629 l1015031 w1015056 l1015059 w1015061 l1015064; omega
        have e7 : v 7 = 1 := by clear * - j7 j9 p4 p7 p8 p9 p0 g7 g9 w1014629 l1015031 w1015056 l1015059 w1015061 w1015062 l1015064 l1015065; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1015061 w1015062 l1015064 l1015065; omega
        have e9 : v 9 = 1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w1014629 l1015031 w1015056 l1015059 w1015061 l1015064; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T19
    ·
      have l1015075 := L6 (0) (s 2 + q) (by clear * - hs1015069; omega) (by clear * - hs1015069; omega)
      have l1015076 := L6 (0) (s 2 + q - 1) (by clear * - hs1015069; omega) (by clear * - hs1015069; omega)
      have e0 : v 0 = -2 := by clear * - j0 j1 j5 j9 p1 p2 p4 p5 p9 p0 g1 g5 g9 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015058 l1015059 w1015061 l1015064 w1015068 l1015076; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015044 w1015068 l1015076; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w1015067 w1015068 l1015075 l1015076; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015059 w1015067 l1015075; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015058 l1015059; omega
      have e5 : v 5 = 1 := by clear * - j5 j9 p4 p5 p9 p0 g5 g9 w1014629 l1015031 w1015055 w1015056 l1015058 l1015059 w1015061 l1015064; omega
      have e6 : v 6 = -1 := by clear * - j6 j9 p4 p6 p9 p0 g6 g9 w1014629 l1015031 w1015056 l1015059 w1015061 l1015064; omega
      have e7 : v 7 = 1 := by clear * - j7 j9 p4 p7 p8 p9 p0 g7 g9 w1014629 l1015031 w1015056 l1015059 w1015061 w1015062 l1015064 l1015065; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1015061 w1015062 l1015064 l1015065; omega
      have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1015042 l1015045 w1015061 l1015064; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
  ·
    have l1015077 := L7 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
    have l1015078 := L7 (0) (s 4 + q - 1) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
    have A1015079 := loc2u (s 6 - q)
    have w1015080 := Wc (s 6 - q) (s 6) (by ring)
    have w1015081 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs1015082 : s 6 - q = (s 2 + 0 * K) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015079 (by clear * - hq1 hs1015043; omega) (by clear * - m6 hs1015057; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1014629 l1015031 w1015055 w1015056 l1015077 l1015078 w1015081 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 p6 g1 g3 g5 w1014629 l1015031 w1015055 w1015056 l1015077 l1015078 w1015081 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1014628 l1015030 w1015055 l1015077 w1015080 hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j5 p3 p4 p5 p6 g3 g5 w1015055 w1015056 l1015077 l1015078 w1015081 hR; omega); (next => clear * - j3 j5 p3 p4 p5 p6 g3 g5 w1015055 w1015056 l1015077 l1015078 w1015081 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 g1 g3 g7 w1014628 w1014629 l1015030 l1015031 w1015055 l1015077 w1015080 hR; omega)
    clear A1015079
    have l1015083 := L2 (0) (s 6 - q) (by clear * - hs1015082; omega) (by clear * - m2 hs1015082; omega)
    have l1015084 := L1 (0) (s 6 - q - 1) (by clear * - m1 hs1015082; omega) (by clear * - hs1015082; omega)
    have A1015085 := loc2t (s 2 + q)
    have w1015086 := Wc (s 2) (s 2 + q) (by ring)
    have w1015087 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1015088 : s 2 + q = (s 6 + 0 * K) := by clear * - hs1015082; omega
    clear A1015085
    have l1015089 := L6 (0) (s 2 + q) (by clear * - hs1015082; omega) (by clear * - m6 hs1015082; omega)
    have l1015090 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1015082; omega) (by clear * - hs1015082; omega)
    have A1015091 := loc2t (s 9 + q)
    have w1015092 := Wc (s 9) (s 9 + q) (by ring)
    have w1015093 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1015094 : s 9 + q = (s 3 + 1 * K) := by have hR := rT_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015091 (by clear * - hA m8 hs1014630 hs1015043 hs1015057 hs1015082; omega) (by clear * - m9 hlast hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j3 j5 j6 j7 k6 p3 p4 p5 p6 p7 p0 g3 g5 g7 w1014628 l1015030 w1015055 w1015056 l1015077 l1015078 w1015092 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 p9 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 l1015077 w1015093 hR; omega)
    clear A1015091
    have l1015095 := L3 (1) (s 9 + q) (by clear * - hs1015094; omega) (by clear * - m3 hs1015094; omega)
    have l1015096 := L2 (1) (s 9 + q - 1) (by clear * - m2 hs1015094; omega) (by clear * - hs1015094; omega)
    have A1015097 := loc2u (s 2 - q)
    have w1015098 := Wc (s 2 - q) (s 2) (by ring)
    have w1015099 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1015100 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) ∨ s 2 - q = (s 8 - 1 * K) := by have hR := rU_14_17 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015097 (by clear * - m0 m1 hs1015043; omega) (by clear * - hA hs1014630 hs1015043 hs1015057 hs1015082; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j1 j7 p1 p2 p7 g1 g7 w1014628 l1015030 w1015055 l1015077 w1015099 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w1014628 l1015030 w1015055 l1015077 w1015099 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A1015097
    rcases hs1015100 with hs1015100 | hs1015100
    ·
      have l1015101 := L7 (-1) (s 2 - q) (by clear * - hs1015100; omega) (by clear * - hs1015100; omega)
      have l1015102 := L7 (-1) (s 2 - q - 1) (by clear * - hs1015100; omega) (by clear * - hs1015100; omega)
      have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015077 w1015099 l1015102; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w1015098 w1015099 l1015101 l1015102; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015056 l1015078 w1015098 l1015101; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015077 l1015078; omega
      have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015077 w1015081 l1015084 w1015099 l1015102; omega
      have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1014628 l1015030 w1015041 l1015044 w1015055 l1015077; omega
      have e8 : v 8 = -1 := by clear * - j8 p8 p9 g8 w1015093 l1015096 w1015098 l1015101; omega
      have e9 : v 9 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k6 p4 p5 p6 p7 p8 p9 p0 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078 w1015093 l1015096 w1015098 l1015101; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
    ·
      have l1015103 := L8 (-1) (s 2 - q) (by clear * - hs1015100; omega) (by clear * - m2 hs1015094; omega)
      have l1015104 := L7 (-1) (s 2 - q - 1) (by clear * - hs1015057 hs1015100; omega) (by clear * - hs1015100; omega)
      have A1015105 := loc2t (s 3 + q)
      have w1015106 := Wc (s 3) (s 3 + q) (by ring)
      have w1015107 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1015108 : s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015105 (by clear * - hA m8 hs1014630 hs1015050 hs1015057 hs1015094; omega) (by clear * - m3 hs1015057; omega); rcases hR with hR | hR | hR; (next => clear * - j4 j7 p4 p7 g4 g7 w1015055 l1015077 w1015106 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1015105
      rcases hs1015108 with hs1015108 | hs1015108
      ·
        have l1015109 := L7 (0) (s 3 + q) (by clear * - hs1015108; omega) (by clear * - m3 hs1015057; omega)
        have l1015110 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs1015082; omega) (by clear * - hs1015108; omega)
        have A1015111 := loc2t (s 5 + q)
        have w1015112 := Wc (s 5) (s 5 + q) (by ring)
        have w1015113 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        have hs1015114 : s 5 + q = (s 9 + 0 * K) := by have hR := rT_17_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015111 (by clear * - hA m4 hs1014630 hs1015043 hs1015082 hs1015100; omega) (by clear * - m5 hs1015043; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j5 j8 p5 p8 g5 g8 w1015055 l1015077 w1015112 hR; omega); (next => clear * - j5 j8 p5 p8 g5 g8 w1015055 l1015077 w1015112 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 k6 p6 p7 p0 g5 g7 w1014628 l1015030 w1015055 l1015077 w1015113 hR; omega)
        clear A1015111
        have l1015115 := L9 (0) (s 5 + q) (by clear * - hs1015114; omega) (by clear * - m5 hs1015050; omega)
        have l1015116 := L8 (0) (s 5 + q - 1) (by clear * - m8 hs1015114; omega) (by clear * - hs1015114; omega)
        rcases (show v 2 = -2 ∨ v 2 = -1 from by clear * - j0 k2 p4 g2 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078; omega) with h1015117 | h1015117
        ·
          have e0 : v 0 = -2 := by clear * - j0 k2 p4 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078 h1015117; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015077 w1015099 l1015104; omega
          have e2 : v 2 = -2 := by clear * - h1015117; omega
          have e3 : v 3 = 2 := by clear * - j0 j2 j3 j6 k2 k6 p3 p4 p6 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 w1015056 l1015077 l1015078 w1015080 l1015083 w1015099 l1015104 h1015117; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015077 l1015078; omega
          have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015077 w1015081 l1015084 w1015099 l1015104; omega
          have e6 : v 6 = -2 := by clear * - j0 j2 j6 k2 k6 p4 p6 w1014628 w1014629 l1015030 l1015031 w1015042 l1015045 w1015055 w1015056 l1015077 l1015078 w1015080 l1015083 w1015099 l1015104 h1015117; omega
          have e7 : v 7 = 1 := by clear * - j0 j6 j7 k6 p6 p7 g7 w1014628 l1015030 w1015042 l1015045 w1015055 l1015077; omega
          have e8 : v 8 = -1 := by clear * - j8 p5 p8 g8 w1015055 l1015077 w1015113 l1015116; omega
          have e9 : v 9 = 2 := by clear * - j0 j2 j9 k2 p4 p5 p9 p0 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078 w1015093 l1015096 w1015099 l1015104 w1015113 l1015116 h1015117; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T1
        ·
          have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015077 w1015099 l1015104; omega
          have e2 : v 2 = -1 := by clear * - h1015117; omega
          have e3 : v 3 = 1 := by clear * - j1 j2 j3 p1 p2 p3 p4 g1 g3 w1014628 l1015030 w1015055 w1015056 l1015077 l1015078 h1015117; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015077 l1015078; omega
          have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015077 w1015081 l1015084 w1015099 l1015104; omega
          have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1014628 l1015030 w1015041 l1015044 w1015055 l1015077; omega
          have e8 : v 8 = -1 := by clear * - j0 j2 j8 k8 p2 p6 p8 p9 g8 w1014628 l1015030 w1015042 l1015045 w1015055 l1015077 w1015081 l1015084 w1015093 l1015096 h1015117; omega
          have e9 : v 9 = 2 := by clear * - j0 j2 j5 j6 j7 j8 j9 k6 p2 p4 p5 p6 p7 p8 p9 p0 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078 w1015081 l1015084 w1015093 l1015096 h1015117; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
      ·
        have l1015118 := L7 (0) (s 3 + q) (by clear * - hs1015108; omega) (by clear * - hs1015108; omega)
        have l1015119 := L7 (0) (s 3 + q - 1) (by clear * - hs1015108; omega) (by clear * - hs1015108; omega)
        have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1014628 l1015030 w1015055 l1015077 w1015099 l1015104; omega
        have e2 : v 2 = -1 := by clear * - j2 p3 g2 w1015099 l1015104 w1015107 l1015119; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w1015056 l1015078 w1015107 l1015119; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015055 w1015056 l1015077 l1015078; omega
        have e5 : v 5 = 1 := by clear * - j5 p2 p5 p6 g5 w1015055 l1015077 w1015081 l1015084 w1015099 l1015104; omega
        have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1014628 l1015030 w1015041 l1015044 w1015055 l1015077; omega
        have e8 : v 8 = -1 := by clear * - j8 p3 p8 p9 g8 w1015093 l1015096 w1015107 l1015119; omega
        have e9 : v 9 = 2 := by clear * - j0 j5 j6 j7 j8 j9 k6 p3 p4 p5 p6 p7 p8 p9 p0 g5 g7 g8 w1014628 w1014629 l1015030 l1015031 w1015055 w1015056 l1015077 l1015078 w1015093 l1015096 w1015107 l1015119; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T7
  ·
    have l1015120 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - m8 hs1015057; omega)
    have l1015121 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1015057; omega) (by clear * - hs1015057; omega)
    exact sub1015122 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057
  ·
    have l1015621 := L8 (0) (s 4 + q) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
    have l1015622 := L8 (0) (s 4 + q - 1) (by clear * - hs1015057; omega) (by clear * - hs1015057; omega)
    exact sub1015623 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050 hs1015057

theorem sub1015046 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    (hs1015043 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
  have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
  have A1015047 := loc2t (s 6 + q)
  have w1015048 := Wc (s 6) (s 6 + q) (by ring)
  have w1015049 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1015050 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1015043; omega
  clear A1015047
  have l1015051 := L0 (1) (s 6 + q) (by clear * - hs1015050; omega) (by clear * - m0 hs1015050; omega)
  have l1015052 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1015050; omega) (by clear * - hs1015043; omega)
  exact sub1015053 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043 hs1015050

end J10CycleWords
