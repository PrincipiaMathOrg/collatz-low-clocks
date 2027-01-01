import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 14

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-+--+ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub8740 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 2 + 0 * K))
    (hs8721 : s 2 - q = (s 0 + 0 * K))
    (hs8728 : s 8 + q = (s 1 + 1 * K))
    (hs8737 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8715 := L2 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m2 hs8712; omega)
  have l8716 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8712; omega) (by clear * - hs8712; omega)
  have w8719 := Wc (s 2 - q) (s 2) (by ring)
  have w8720 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8722 := L0 (0) (s 2 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8723 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8726 := Wc (s 8) (s 8 + q) (by ring)
  have w8727 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l8731 := L1 (1) (s 8 + q) (by clear * - hs8728; omega) (by clear * - m1 hs8728; omega)
  have l8732 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs8728; omega) (by clear * - hs8728; omega)
  have w8735 := Wc (s 1 - q) (s 1) (by ring)
  have w8736 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l8738 := L8 (-1) (s 1 - q) (by clear * - hs8728; omega) (by clear * - m8 hlast hs8737; omega)
  have l8739 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs8737; omega) (by clear * - hs8728; omega)
  have A8741 := loc2t (s 5 + q)
  have w8742 := Wc (s 5) (s 5 + q) (by ring)
  have w8743 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs8744 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 m8 hlast j5 j6 j7 p6 p7 p8 g5 g6 g7 hs8712 w8727 hs8728 l8732 w8742 w8743 A8741; rcases A8741 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8741
  rcases hs8744 with hs8744 | hs8744 | hs8744
  ·
    have l8745 := L6 (0) (s 5 + q) (by clear * - hs8744; omega) (by clear * - hs8744; omega)
    have l8746 := L6 (0) (s 5 + q - 1) (by clear * - hs8744; omega) (by clear * - hs8744; omega)
    have A8747 := loc2t (s 1 + q)
    have w8748 := Wc (s 1) (s 1 + q) (by ring)
    have w8749 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8750 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m7 m8 hlast j6 j7 p1 p6 p7 p8 g6 g7 hs8712 w8727 l8732 hs8737 hs8744 w8749 A8747; rcases A8747 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8747
    have l8751 := L6 (0) (s 1 + q) (by clear * - hs8750; omega) (by clear * - hs8750; omega)
    have l8752 := L6 (0) (s 1 + q - 1) (by clear * - hs8750; omega) (by clear * - hs8750; omega)
    have A8753 := loc2t (s 2 + q)
    have w8754 := Wc (s 2) (s 2 + q) (by ring)
    have w8755 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8756 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 hs8744 hs8750; omega
    clear A8753
    have l8757 := L6 (0) (s 2 + q) (by clear * - hs8756; omega) (by clear * - hs8756; omega)
    have l8758 := L6 (0) (s 2 + q - 1) (by clear * - hs8756; omega) (by clear * - hs8756; omega)
    have A8759 := loc2t (s 3 + q)
    have w8760 := Wc (s 3) (s 3 + q) (by ring)
    have w8761 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8762 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 hs8744 hs8750; omega
    clear A8759
    have l8763 := L6 (0) (s 3 + q) (by clear * - hs8762; omega) (by clear * - hs8762; omega)
    have l8764 := L6 (0) (s 3 + q - 1) (by clear * - hs8762; omega) (by clear * - hs8762; omega)
    rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p1 g0 w8711 l8716 w8748 w8749 l8751 l8752; omega) with h8765 | h8765
    ·
      have e0 : v 0 = -2 := by clear * - h8765; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w8748 w8749 l8751 l8752; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w8748 l8751 w8754 l8757; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w8754 l8757 w8760 l8763; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 p5 g4 w8743 l8746 w8760 l8763; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w8742 w8743 l8745 l8746; omega
      have e6 : v 6 = -1 := by clear * - j6 p6 g6 w8742 l8745; omega
      have e7 : v 7 = -1 := by clear * - j7 p1 p7 p8 g7 w8727 l8732 w8749 l8752; omega
      have e8 : v 8 = 2 := by clear * - j0 j7 j8 p1 p7 p8 p0 g7 w8727 l8732 w8749 l8752 h8765; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T2
    ·
      have e0 : v 0 = -1 := by clear * - h8765; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w8748 w8749 l8751 l8752; omega
      have e2 : v 2 = -1 := by clear * - k2 g2 h8765; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w8754 l8757 w8760 l8763; omega
      have e4 : v 4 = -1 := by clear * - k4 g4 h8765; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w8742 w8743 l8745 l8746; omega
      have e6 : v 6 = -1 := by clear * - k6 g6 h8765; omega
      have e7 : v 7 = -1 := by clear * - k7 g7 h8765; omega
      have e8 : v 8 = 1 := by clear * - j0 j8 p0 g8 w8727 l8732 h8765; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l8766 := L8 (0) (s 5 + q) (by clear * - hs8744; omega) (by clear * - m8 hlast hs8744; omega)
    have l8767 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs8744; omega) (by clear * - hs8744; omega)
    have A8768 := loc2u (s 3 - q)
    have w8769 := Wc (s 3 - q) (s 3) (by ring)
    have w8770 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs8771 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - hA m1 m2 m3 m4 hs8712 hs8728 hs8744; omega
    clear A8768
    have l8772 := L0 (0) (s 3 - q) (by clear * - hs8771; omega) (by clear * - hs8771; omega)
    have l8773 := L0 (0) (s 3 - q - 1) (by clear * - hs8771; omega) (by clear * - hs8771; omega)
    have A8774 := loc2t (s 1 + q)
    have w8775 := Wc (s 1) (s 1 + q) (by ring)
    have w8776 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8777 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m3 m4 m5 m8 hlast j0 j1 j2 j3 j4 k2 p1 p2 p3 p4 p5 p0 g1 g3 g4 hs8728 w8742 w8743 hs8744 l8766 l8767 w8769 hs8771 l8772 w8775 w8776 A8774; rcases A8774 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8774
    have l8778 := L6 (0) (s 1 + q) (by clear * - hs8777; omega) (by clear * - hs8777; omega)
    have l8779 := L6 (0) (s 1 + q - 1) (by clear * - hs8777; omega) (by clear * - hs8777; omega)
    have A8780 := loc2t (s 2 + q)
    have w8781 := Wc (s 2) (s 2 + q) (by ring)
    have w8782 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8783 : s 2 + q = (s 7 + 0 * K) := by clear * - m2 m3 m4 m5 m8 hlast j1 j3 p1 p2 p3 g1 g3 hs8712 hs8728 hs8744 w8769 l8772 hs8777 w8781 w8782 A8780; rcases A8780 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8780
    have l8784 := L7 (0) (s 2 + q) (by clear * - hs8783; omega) (by clear * - m2 m3 m4 hs8744; omega)
    have l8785 := L6 (0) (s 2 + q - 1) (by clear * - m1 hs8777; omega) (by clear * - hs8783; omega)
    have A8786 := loc2t (s 3 + q)
    have w8787 := Wc (s 3) (s 3 + q) (by ring)
    have w8788 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8789 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 m4 hs8744 hs8783; omega
    clear A8786
    have l8790 := L7 (0) (s 3 + q) (by clear * - hs8789; omega) (by clear * - hs8789; omega)
    have l8791 := L7 (0) (s 3 + q - 1) (by clear * - hs8789; omega) (by clear * - hs8789; omega)
    have A8792 := loc2t (s 4 + q)
    have w8793 := Wc (s 4) (s 4 + q) (by ring)
    have w8794 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8795 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m2 m3 m4 hs8744 hs8783; omega
    clear A8792
    have l8796 := L7 (0) (s 4 + q) (by clear * - hs8795; omega) (by clear * - hs8795; omega)
    have l8797 := L7 (0) (s 4 + q - 1) (by clear * - hs8795; omega) (by clear * - hs8795; omega)
    have A8798 := loc2t (s 6 + q)
    have w8799 := Wc (s 6) (s 6 + q) (by ring)
    have w8800 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs8801 : s 6 + q = (s 0 + 1 * K) := by clear * - m5 j0 j1 j2 j3 j6 j7 k2 p2 p3 p7 p8 p0 g1 g3 g6 g7 hs8712 w8727 hs8728 l8732 hs8744 w8769 l8772 w8776 hs8777 l8779 hs8783 hs8795 w8799 w8800 A8798; rcases A8798 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8798
    have l8802 := L0 (1) (s 6 + q) (by clear * - hs8801; omega) (by clear * - hs8728 hs8777 hs8795; omega)
    have l8803 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs8744; omega) (by clear * - hs8801; omega)
    have A8804 := loc2t (s 7 + q)
    have w8805 := Wc (s 7) (s 7 + q) (by ring)
    have w8806 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs8807 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 hs8728 hs8795 hs8801; omega
    clear A8804
    have l8808 := L0 (1) (s 7 + q) (by clear * - hs8807; omega) (by clear * - hs8807; omega)
    have l8809 := L0 (1) (s 7 + q - 1) (by clear * - hs8807; omega) (by clear * - hs8807; omega)
    have A8810 := loc2u (s 0 - q)
    have w8811 := Wc (s 0 - q) (s 0) (by ring)
    have w8812 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs8813 : s 0 - q = (s 6 - 1 * K) := by clear * - hs8801; omega
    clear A8810
    have l8814 := L6 (-1) (s 0 - q) (by clear * - hs8813; omega) (by clear * - hs8807; omega)
    have l8815 := L5 (-1) (s 0 - q - 1) (by clear * - m8 hlast hs8744; omega) (by clear * - hs8801; omega)
    have A8816 := loc2u (s 4 - q)
    have w8817 := Wc (s 4 - q) (s 4) (by ring)
    have w8818 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs8819 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - hA m3 m8 hlast hs8728 hs8771 hs8795; omega
    clear A8816
    have l8820 := L0 (0) (s 4 - q) (by clear * - hs8819; omega) (by clear * - hs8819; omega)
    have l8821 := L0 (0) (s 4 - q - 1) (by clear * - hs8819; omega) (by clear * - hs8819; omega)
    have A8822 := loc2u (s 5 - q)
    have w8823 := Wc (s 5 - q) (s 5) (by ring)
    have w8824 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 hs8712 hs8728 w8742 hs8744 l8766 w8769 l8772 hs8777 hs8795 hs8801 w8823 A8822; rcases A8822 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8825 := L8 (0) (s 5 + q) (by clear * - hs8744; omega) (by clear * - hs8744; omega)
    have l8826 := L8 (0) (s 5 + q - 1) (by clear * - hs8744; omega) (by clear * - hs8744; omega)
    have A8827 := loc2t (s 3 + q)
    have w8828 := Wc (s 3) (s 3 + q) (by ring)
    have w8829 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8830 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 j4 j6 j7 j8 p3 p4 p5 p6 p7 p8 g4 g6 g7 g8 w8710 hs8712 l8715 w8727 hs8728 l8732 w8743 hs8744 l8826 w8828 w8829 A8827; rcases A8827 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8827
    rcases hs8830 with hs8830 | hs8830 | hs8830
    ·
      have l8831 := L6 (0) (s 3 + q) (by clear * - hs8830; omega) (by clear * - hs8830; omega)
      have l8832 := L6 (0) (s 3 + q - 1) (by clear * - hs8830; omega) (by clear * - hs8830; omega)
      have e0 : v 0 = -1 := by clear * - j0 j4 p3 p4 p5 p0 g0 g4 w8710 l8715 w8743 l8826 w8828 w8829 l8831 l8832; omega
      have e1 : v 1 = 1 := by clear * - j1 j4 p1 p3 p4 p5 p0 g1 g4 w8710 w8711 l8715 l8716 w8743 l8826 w8828 w8829 l8831 l8832; omega
      have e2 : v 2 = -1 := by clear * - j0 j4 k2 p3 p4 p5 p0 g2 g4 w8710 l8715 w8743 l8826 w8828 w8829 l8831 l8832; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w8828 w8829 l8831 l8832; omega
      have e4 : v 4 = -1 := by clear * - j0 j4 k4 p3 p4 p5 p0 g4 w8710 l8715 w8743 l8826 w8828 w8829 l8831 l8832; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w8742 w8743 l8825 l8826; omega
      have e6 : v 6 = -1 := by clear * - j0 j4 k6 p3 p4 p5 p0 g4 g6 w8710 l8715 w8743 l8826 w8828 w8829 l8831 l8832; omega
      have e7 : v 7 = -1 := by clear * - j0 j4 k7 p3 p4 p5 p0 g4 g7 w8710 l8715 w8743 l8826 w8828 w8829 l8831 l8832; omega
      have e8 : v 8 = 1 := by clear * - j4 j8 p3 p4 p5 g4 g8 w8710 l8715 w8727 l8732 w8743 l8826 w8828 w8829 l8831 l8832; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
    ·
      have l8833 := L8 (0) (s 3 + q) (by clear * - hs8830; omega) (by clear * - m3 m4 hs8744; omega)
      have l8834 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs8830; omega) (by clear * - hs8830; omega)
      have A8835 := loc2t (s 4 + q)
      have w8836 := Wc (s 4) (s 4 + q) (by ring)
      have w8837 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs8838 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 hs8744 hs8830; omega
      clear A8835
      have l8839 := L8 (0) (s 4 + q) (by clear * - hs8838; omega) (by clear * - hs8838; omega)
      have l8840 := L8 (0) (s 4 + q - 1) (by clear * - hs8838; omega) (by clear * - hs8838; omega)
      have A8841 := loc2u (s 3 - q)
      have w8842 := Wc (s 3 - q) (s 3) (by ring)
      have w8843 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - hA m2 m4 m5 m6 m7 j0 j4 p4 p5 p0 g0 g4 hs8712 hs8728 w8743 hs8744 l8826 hs8830 w8842 A8841; rcases A8841 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l8844 := L8 (0) (s 3 + q) (by clear * - hs8830; omega) (by clear * - hs8830; omega)
      have l8845 := L8 (0) (s 3 + q - 1) (by clear * - hs8830; omega) (by clear * - hs8830; omega)
      have e0 : v 0 = -1 := by clear * - j0 p3 p0 g0 w8710 l8715 w8829 l8845; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p3 p0 g1 w8710 w8711 l8715 l8716 w8829 l8845; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p3 p0 g2 w8710 l8715 w8829 l8845; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w8828 w8829 l8844 l8845; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p3 p0 g4 w8710 l8715 w8829 l8845; omega
      have e5 : v 5 = 1 := by clear * - j5 g5 w8742 w8743 l8825 l8826; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p3 p0 g6 w8710 l8715 w8829 l8845; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p3 p0 g7 w8710 l8715 w8829 l8845; omega
      have e8 : v 8 = 1 := by clear * - j8 p3 g8 w8710 l8715 w8727 l8732 w8829 l8845; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

theorem sub8733 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 2 + 0 * K))
    (hs8721 : s 2 - q = (s 0 + 0 * K))
    (hs8728 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8715 := L2 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m2 hs8712; omega)
  have l8716 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8712; omega) (by clear * - hs8712; omega)
  have w8719 := Wc (s 2 - q) (s 2) (by ring)
  have w8720 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8722 := L0 (0) (s 2 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8723 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8726 := Wc (s 8) (s 8 + q) (by ring)
  have w8727 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l8731 := L1 (1) (s 8 + q) (by clear * - hs8728; omega) (by clear * - m1 hs8728; omega)
  have l8732 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs8728; omega) (by clear * - hs8728; omega)
  have A8734 := loc2u (s 1 - q)
  have w8735 := Wc (s 1 - q) (s 1) (by ring)
  have w8736 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs8737 : s 1 - q = (s 8 - 1 * K) := by clear * - hs8728; omega
  clear A8734
  have l8738 := L8 (-1) (s 1 - q) (by clear * - hs8728; omega) (by clear * - m8 hlast hs8737; omega)
  have l8739 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs8737; omega) (by clear * - hs8728; omega)
  exact sub8740 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8721 hs8728 hs8737

theorem sub8848 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 2 + 0 * K))
    (hs8721 : s 2 - q = (s 0 + 0 * K))
    (hs8728 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8715 := L2 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m2 hs8712; omega)
  have l8716 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8712; omega) (by clear * - hs8712; omega)
  have w8719 := Wc (s 2 - q) (s 2) (by ring)
  have w8720 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8722 := L0 (0) (s 2 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8723 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8726 := Wc (s 8) (s 8 + q) (by ring)
  have w8727 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l8846 := L1 (1) (s 8 + q) (by clear * - hs8728; omega) (by clear * - hs8728; omega)
  have l8847 := L1 (1) (s 8 + q - 1) (by clear * - hs8728; omega) (by clear * - hs8728; omega)
  have A8849 := loc2u (s 0 - q)
  have w8850 := Wc (s 0 - q) (s 0) (by ring)
  have w8851 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs8852 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 7 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 m6 j1 j6 j7 j8 p1 p6 p7 p8 p0 g1 g6 g7 g8 w8710 hs8712 l8715 w8727 l8847 w8850 w8851 A8849; rcases A8849 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8849
  rcases hs8852 with hs8852 | hs8852
  ·
    have l8853 := L4 (-1) (s 0 - q) (by clear * - hs8852; omega) (by clear * - m4 hs8852; omega)
    have l8854 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs8852; omega) (by clear * - hs8852; omega)
    have A8855 := loc2t (s 4 + q)
    have w8856 := Wc (s 4) (s 4 + q) (by ring)
    have w8857 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8858 : s 4 + q = (s 0 + 1 * K) := by clear * - hs8852; omega
    clear A8855
    have l8859 := L0 (1) (s 4 + q) (by clear * - hs8852; omega) (by clear * - m0 hs8852; omega)
    have l8860 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs8852; omega) (by clear * - hs8852; omega)
    have A8861 := loc2t (s 5 + q)
    have w8862 := Wc (s 5) (s 5 + q) (by ring)
    have w8863 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m6 m7 m8 hlast j1 j6 j7 p1 p6 p7 p8 g1 g6 g7 w8727 hs8728 l8847 hs8852 w8862 A8861; rcases A8861 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8864 := L7 (-1) (s 0 - q) (by clear * - hs8852; omega) (by clear * - m0 hs8728; omega)
    have l8865 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs8852; omega) (by clear * - hs8852; omega)
    have A8866 := loc2t (s 2 + q)
    have w8867 := Wc (s 2) (s 2 + q) (by ring)
    have w8868 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8869 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 j1 j8 p1 g1 g8 w8710 hs8712 l8715 w8727 hs8728 l8847 hs8852 w8867 A8866; rcases A8866 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8866
    have l8870 := L7 (0) (s 2 + q) (by clear * - hs8869; omega) (by clear * - hs8869; omega)
    have l8871 := L7 (0) (s 2 + q - 1) (by clear * - hs8869; omega) (by clear * - hs8869; omega)
    have A8872 := loc2t (s 6 + q)
    have w8873 := Wc (s 6) (s 6 + q) (by ring)
    have w8874 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs8875 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 j1 j6 j7 p1 p7 p8 g1 g6 g7 w8727 hs8728 l8847 hs8852 hs8869 w8874 A8872; rcases A8872 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8872
    have l8876 := L8 (0) (s 6 + q) (by clear * - hs8875; omega) (by clear * - hs8875; omega)
    have l8877 := L8 (0) (s 6 + q - 1) (by clear * - hs8875; omega) (by clear * - hs8875; omega)
    have A8878 := loc2t (s 7 + q)
    have w8879 := Wc (s 7) (s 7 + q) (by ring)
    have w8880 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs8881 : s 7 + q = (s 0 + 1 * K) := by clear * - hs8852; omega
    clear A8878
    have l8882 := L0 (1) (s 7 + q) (by clear * - hs8852; omega) (by clear * - m0 hs8852; omega)
    have l8883 := L8 (0) (s 7 + q - 1) (by clear * - m6 hs8875; omega) (by clear * - hs8852; omega)
    have A8884 := loc2u (s 1 - q)
    have w8885 := Wc (s 1 - q) (s 1) (by ring)
    have w8886 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs8887 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m0 hs8728 hs8852; omega
    clear A8884
    have l8888 := L7 (-1) (s 1 - q) (by clear * - hs8887; omega) (by clear * - hs8728; omega)
    have l8889 := L7 (-1) (s 1 - q - 1) (by clear * - hs8887; omega) (by clear * - hs8728; omega)
    have A8890 := loc2u (s 4 - q)
    have w8891 := Wc (s 4 - q) (s 4) (by ring)
    have w8892 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs8893 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 j1 j3 p1 p3 p4 p8 g1 g3 hs8712 w8727 hs8728 l8847 w8867 hs8869 l8870 w8892 A8890; rcases A8890 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8890
    have l8894 := L1 (0) (s 4 - q) (by clear * - hs8893; omega) (by clear * - hs8893; omega)
    have l8895 := L1 (0) (s 4 - q - 1) (by clear * - hs8893; omega) (by clear * - hs8893; omega)
    have A8896 := loc2t (s 4 + q)
    have w8897 := Wc (s 4) (s 4 + q) (by ring)
    have w8898 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8899 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m0 m2 m3 m4 m5 m6 j4 j6 j7 p7 p8 g4 g6 g7 w8727 hs8728 l8847 hs8852 hs8869 w8874 l8877 w8892 l8895 w8897 A8896; rcases A8896 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8896
    have l8900 := L7 (0) (s 4 + q) (by clear * - hs8899; omega) (by clear * - hs8899; omega)
    have l8901 := L7 (0) (s 4 + q - 1) (by clear * - hs8899; omega) (by clear * - hs8899; omega)
    have A8902 := loc2t (s 3 + q)
    have w8903 := Wc (s 3) (s 3 + q) (by ring)
    have w8904 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8905 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 hs8712 hs8852 hs8893 hs8899; omega
    clear A8902
    have l8906 := L7 (0) (s 3 + q) (by clear * - hs8905; omega) (by clear * - hs8905; omega)
    have l8907 := L7 (0) (s 3 + q - 1) (by clear * - hs8905; omega) (by clear * - hs8905; omega)
    have A8908 := loc2t (s 5 + q)
    have w8909 := Wc (s 5) (s 5 + q) (by ring)
    have w8910 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs8911 : s 5 + q = (s 8 + 0 * K) := by clear * - hA m0 m3 m4 m5 j4 j6 j7 p4 p5 p6 p7 p8 g4 g6 g7 w8727 l8847 hs8875 w8892 hs8893 l8895 hs8899 w8909 w8910 A8908; rcases A8908 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8908
    have l8912 := L8 (0) (s 5 + q) (by clear * - hs8911; omega) (by clear * - m5 m6 hs8852; omega)
    have l8913 := L7 (0) (s 5 + q - 1) (by clear * - hA m0 m4 hs8875 hs8887 hs8893; omega) (by clear * - hs8911; omega)
    have A8914 := loc2u (s 5 - q)
    have w8915 := Wc (s 5 - q) (s 5) (by ring)
    have w8916 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (clear * - hA m0 m2 m3 m5 m6 j6 j7 p6 p7 p8 g6 g7 w8727 hs8728 l8847 hs8852 hs8893 hs8899 hs8911 w8915 A8914; rcases A8914 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub8724 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 2 + 0 * K))
    (hs8721 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8715 := L2 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m2 hs8712; omega)
  have l8716 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8712; omega) (by clear * - hs8712; omega)
  have w8719 := Wc (s 2 - q) (s 2) (by ring)
  have w8720 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8722 := L0 (0) (s 2 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8723 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have A8725 := loc2t (s 8 + q)
  have w8726 := Wc (s 8) (s 8 + q) (by ring)
  have w8727 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs8728 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j8 g8 hs8712 w8727 A8725; rcases A8725 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8725
  rcases hs8728 with hs8728 | hs8728 | hs8728
  ·
    have l8729 := L0 (1) (s 8 + q) (by clear * - hs8728; omega) (by clear * - hs8728; omega)
    have l8730 := L0 (1) (s 8 + q - 1) (by clear * - hs8728; omega) (by clear * - hs8728; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8726 l8729; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8711 l8716 w8726 l8729; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8726 l8729; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8726 l8729; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8726 l8729; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8726 l8729; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w8726 l8729; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8726 l8729; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w8726 w8727 l8729 l8730; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l8731 := L1 (1) (s 8 + q) (by clear * - hs8728; omega) (by clear * - m1 hs8728; omega)
    have l8732 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs8728; omega) (by clear * - hs8728; omega)
    exact sub8733 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8721 hs8728
  ·
    have l8846 := L1 (1) (s 8 + q) (by clear * - hs8728; omega) (by clear * - hs8728; omega)
    have l8847 := L1 (1) (s 8 + q - 1) (by clear * - hs8728; omega) (by clear * - hs8728; omega)
    exact sub8848 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8721 hs8728

theorem sub8717 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8715 := L2 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m2 hs8712; omega)
  have l8716 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8712; omega) (by clear * - hs8712; omega)
  have A8718 := loc2u (s 2 - q)
  have w8719 := Wc (s 2 - q) (s 2) (by ring)
  have w8720 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs8721 : s 2 - q = (s 0 + 0 * K) := by clear * - hs8712; omega
  clear A8718
  have l8722 := L0 (0) (s 2 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8723 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  exact sub8724 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8721

theorem sub8965 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    (hs8941 : s 6 + q = (s 0 + 1 * K))
    (hs8948 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs8955 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    (hs8962 : s 5 + q = (s 8 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  have w8946 := Wc (s 4) (s 4 + q) (by ring)
  have w8947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l8949 := L6 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
  have l8950 := L6 (0) (s 4 + q - 1) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
  have w8953 := Wc (s 7 - q) (s 7) (by ring)
  have w8954 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l8956 := L4 (0) (s 7 - q) (by clear * - hs8948; omega) (by clear * - hs8955; omega)
  have l8957 := L4 (0) (s 7 - q - 1) (by clear * - hs8948; omega) (by clear * - hs8955; omega)
  have w8960 := Wc (s 5) (s 5 + q) (by ring)
  have w8961 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l8963 := L8 (0) (s 5 + q) (by clear * - hs8962; omega) (by clear * - m5 hs8932; omega)
  have l8964 := L7 (0) (s 5 + q - 1) (by clear * - hs8955; omega) (by clear * - hs8962; omega)
  have A8966 := loc2u (s 8 - q)
  have w8967 := Wc (s 8 - q) (s 8) (by ring)
  have w8968 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs8969 : s 8 - q = (s 5 + 0 * K) := by clear * - hs8962; omega
  clear A8966
  have l8970 := L5 (0) (s 8 - q) (by clear * - hs8962; omega) (by clear * - m8 hlast hs8932; omega)
  have l8971 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs8948; omega) (by clear * - hs8962; omega)
  have A8972 := loc2t (s 8 + q)
  have w8973 := Wc (s 8) (s 8 + q) (by ring)
  have w8974 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs8975 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 3 + 1 * K) := by clear * - hA m3 m5 m7 m8 hlast j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p8 g1 g3 g7 w8711 hs8712 l8920 w8930 l8935 hs8948 hs8962 w8974 A8972; rcases A8972 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8972
  rcases hs8975 with hs8975 | hs8975 | hs8975 | hs8975
  ·
    have l8976 := L0 (1) (s 8 + q) (by clear * - hs8975; omega) (by clear * - hs8975; omega)
    have l8977 := L0 (1) (s 8 + q - 1) (by clear * - hs8975; omega) (by clear * - hs8975; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8973 l8976; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w8930 l8935 w8947 l8950 w8973 l8976; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8973 l8976; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w8930 l8935 w8947 l8950 w8973 l8976; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8973 l8976; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j5 k2 p1 p2 p3 p4 p5 p0 g1 g3 g5 w8931 l8936 w8946 w8947 l8949 l8950 w8973 l8976; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w8973 l8976; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8973 l8976; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w8973 w8974 l8976 l8977; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l8978 := L1 (1) (s 8 + q) (by clear * - hs8975; omega) (by clear * - m1 hs8975; omega)
    have l8979 := L0 (1) (s 8 + q - 1) (by clear * - m6 m7 hs8941; omega) (by clear * - hs8975; omega)
    have A8980 := loc2t (s 1 + q)
    have w8981 := Wc (s 1) (s 1 + q) (by ring)
    have w8982 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8983 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m3 m7 hs8712 hs8941 hs8948 hs8975; omega
    clear A8980
    have l8984 := L6 (0) (s 1 + q) (by clear * - hs8983; omega) (by clear * - hs8983; omega)
    have l8985 := L6 (0) (s 1 + q - 1) (by clear * - hs8983; omega) (by clear * - hs8983; omega)
    have A8986 := loc2t (s 2 + q)
    have w8987 := Wc (s 2) (s 2 + q) (by ring)
    have w8988 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8989 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs8948 hs8983; omega
    clear A8986
    have l8990 := L6 (0) (s 2 + q) (by clear * - hs8989; omega) (by clear * - hs8989; omega)
    have l8991 := L6 (0) (s 2 + q - 1) (by clear * - hs8989; omega) (by clear * - hs8989; omega)
    have A8992 := loc2t (s 3 + q)
    have w8993 := Wc (s 3) (s 3 + q) (by ring)
    have w8994 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8995 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs8948 hs8983; omega
    clear A8992
    have l8996 := L6 (0) (s 3 + q) (by clear * - hs8995; omega) (by clear * - hs8995; omega)
    have l8997 := L6 (0) (s 3 + q - 1) (by clear * - hs8995; omega) (by clear * - hs8995; omega)
    have A8998 := loc2t (s 7 + q)
    have w8999 := Wc (s 7) (s 7 + q) (by ring)
    have w9000 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs9001 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - hA m1 m2 m3 m7 hs8712 hs8948 hs8975; omega
    clear A8998
    have l9002 := L0 (1) (s 7 + q) (by clear * - hs9001; omega) (by clear * - hs9001; omega)
    have l9003 := L0 (1) (s 7 + q - 1) (by clear * - hs9001; omega) (by clear * - hs9001; omega)
    have A9004 := loc2u (s 1 - q)
    have w9005 := Wc (s 1 - q) (s 1) (by ring)
    have w9006 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9007 : s 1 - q = (s 8 - 1 * K) := by clear * - hs8975; omega
    clear A9004
    have l9008 := L8 (-1) (s 1 - q) (by clear * - hs8975; omega) (by clear * - m8 hlast hs8975; omega)
    have l9009 := L7 (-1) (s 1 - q - 1) (by clear * - hs9001; omega) (by clear * - hs8975; omega)
    have A9010 := loc2u (s 2 - q)
    have w9011 := Wc (s 2 - q) (s 2) (by ring)
    have w9012 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs9013 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 m3 hs8712 hs8975; omega
    clear A9010
    have l9014 := L8 (-1) (s 2 - q) (by clear * - hs9013; omega) (by clear * - hs9013; omega)
    have l9015 := L8 (-1) (s 2 - q - 1) (by clear * - hs9013; omega) (by clear * - hs9013; omega)
    have e0 : v 0 = -1 := by clear * - j0 j2 p2 p0 g0 g2 w8930 l8935 w8981 l8984 w9011 l9014; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w8981 l8984; omega
    have e2 : v 2 = -1 := by clear * - j2 p2 g2 w8981 l8984 w8987 l8990; omega
    have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w8947 l8950 w8987 l8990; omega
    have e4 : v 4 = -1 := by clear * - j0 j2 k4 p2 p0 g2 g4 w8930 l8935 w8981 l8984 w9011 l9014; omega
    have e5 : v 5 = 1 := by clear * - j3 j5 p3 p4 p5 p0 g3 g5 w8931 l8936 w8946 w8947 l8949 l8950 w9011 l9014; omega
    have e6 : v 6 = -1 := by clear * - j0 j2 k6 p2 p0 g2 g6 w8930 l8935 w8981 l8984 w9011 l9014; omega
    have e7 : v 7 = -1 := by clear * - j0 j2 k7 p2 p0 g2 g7 w8930 l8935 w8981 l8984 w9011 l9014; omega
    have e8 : v 8 = 1 := by clear * - j3 j8 p3 p4 p8 g3 g8 w8946 w8947 l8949 l8950 w8953 l8956 w9011 l9014; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9016 := L2 (1) (s 8 + q) (by clear * - hs8975; omega) (by clear * - hs8975; omega)
    have l9017 := L2 (1) (s 8 + q - 1) (by clear * - hs8975; omega) (by clear * - hs8975; omega)
    have e0 : v 0 = -1 := by clear * - j0 j3 p3 p4 p0 g0 g3 w8930 l8935 w8947 l8950 w8973 l9016; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w8930 l8935 w8947 l8950 w8973 l9016; omega
    have e2 : v 2 = -1 := by clear * - j0 j3 k2 p3 p4 p0 g2 g3 w8930 l8935 w8947 l8950 w8973 l9016; omega
    have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w8711 l8920 w8973 l9016; omega
    have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 p4 p0 g3 g4 w8930 l8935 w8947 l8950 w8973 l9016; omega
    have e5 : v 5 = 1 := by clear * - j3 j5 p3 p4 p5 p0 g3 g5 w8931 l8936 w8946 w8947 l8949 l8950 w8973 l9016; omega
    have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 p4 p0 g3 g6 w8930 l8935 w8947 l8950 w8973 l9016; omega
    have e7 : v 7 = -1 := by clear * - j0 j3 k7 p3 p4 p0 g3 g7 w8930 l8935 w8947 l8950 w8973 l9016; omega
    have e8 : v 8 = 1 := by clear * - j3 j8 p3 p4 p8 g3 g8 w8946 w8947 l8949 l8950 w8953 l8956 w8973 l9016; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9018 := L3 (1) (s 8 + q) (by clear * - hs8975; omega) (by clear * - m3 hs8975; omega)
    have l9019 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs8975; omega) (by clear * - hs8975; omega)
    have A9020 := loc2t (s 3 + q)
    have w9021 := Wc (s 3) (s 3 + q) (by ring)
    have w9022 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs9023 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m3 m7 hs8712 hs8932 hs8948 hs8975; omega
    clear A9020
    have l9024 := L6 (0) (s 3 + q) (by clear * - hs9023; omega) (by clear * - hs9023; omega)
    have l9025 := L6 (0) (s 3 + q - 1) (by clear * - hs9023; omega) (by clear * - hs9023; omega)
    have A9026 := loc2u (s 1 - q)
    have w9027 := Wc (s 1 - q) (s 1) (by ring)
    have w9028 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9029 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 m2 m8 hlast j1 j7 p1 p7 g1 g7 hs8712 w8930 hs8932 l8935 hs8948 hs8962 hs8975 w9027 A9026; rcases A9026 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9026
    have l9030 := L6 (-1) (s 1 - q) (by clear * - hs9029; omega) (by clear * - hs9029; omega)
    have l9031 := L6 (-1) (s 1 - q - 1) (by clear * - hs9029; omega) (by clear * - hs9029; omega)
    have A9032 := loc2u (s 3 - q)
    have w9033 := Wc (s 3 - q) (s 3) (by ring)
    have w9034 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs9035 : s 3 - q = (s 8 - 1 * K) := by clear * - hs8975; omega
    clear A9032
    have l9036 := L8 (-1) (s 3 - q) (by clear * - hs8975; omega) (by clear * - m8 hlast hs8975; omega)
    have l9037 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs8975; omega) (by clear * - hs8975; omega)
    have A9038 := loc2u (s 5 - q)
    have w9039 := Wc (s 5 - q) (s 5) (by ring)
    have w9040 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs9041 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - m1 m2 m5 m7 m8 hlast j1 j2 j6 p1 p2 p6 g1 g2 g6 hs8712 hs8948 hs8955 hs9023 w9027 l9030 w9039 A9038; rcases A9038 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9038
    rcases hs9041 with hs9041 | hs9041
    ·
      have l9042 := L1 (0) (s 5 - q) (by clear * - hs9041; omega) (by clear * - m1 hs9041; omega)
      have l9043 := L0 (0) (s 5 - q - 1) (by clear * - hs8712 hs8955; omega) (by clear * - hs9041; omega)
      rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p4 g0 w8711 l8920 w8930 l8935 w8947 l8950; omega) with h9044 | h9044
      ·
        have e0 : v 0 = -2 := by clear * - h9044; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9027 l9030; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w9022 l9025 w9027 l9030; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l8950 w9022 l9025; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w8946 w8947 l8949 l8950; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w8946 l8949 w9027 l9030 w9039 l9042; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w9027 l9030 w9039 l9042; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w8946 l8949 w8953 l8956; omega
        have e8 : v 8 = 2 := by clear * - j0 j7 j8 p4 p7 p8 p0 g7 w8711 l8920 w8930 l8935 w8946 w8947 l8949 l8950 w8953 l8956 h9044; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T2
      ·
        have e0 : v 0 = -1 := by clear * - h9044; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9027 l9030; omega
        have e2 : v 2 = -1 := by clear * - k2 g2 h9044; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l8950 w9022 l9025; omega
        have e4 : v 4 = -1 := by clear * - k4 g4 h9044; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j5 p1 p5 g1 g5 w8931 l8936 w8946 l8949 w9027 l9030 h9044; omega
        have e6 : v 6 = -1 := by clear * - k6 g6 h9044; omega
        have e7 : v 7 = -1 := by clear * - k7 g7 h9044; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j7 j8 k7 p1 p7 p8 p0 g1 g8 w9027 l9030 h9044; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
    ·
      have l9045 := L1 (0) (s 5 - q) (by clear * - hs9041; omega) (by clear * - hs9041; omega)
      have l9046 := L1 (0) (s 5 - q - 1) (by clear * - hs9041; omega) (by clear * - hs9041; omega)
      rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p4 g0 w8711 l8920 w8930 l8935 w8947 l8950; omega) with h9047 | h9047
      ·
        have e0 : v 0 = -2 := by clear * - h9047; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9027 l9030; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w9022 l9025 w9027 l9030; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l8950 w9022 l9025; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w8946 w8947 l8949 l8950; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w8946 l8949 w9027 l9030 w9039 l9045; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w9027 l9030 w9039 l9045; omega
        have e7 : v 7 = -1 := by clear * - j7 p7 g7 w8946 l8949 w8953 l8956; omega
        have e8 : v 8 = 2 := by clear * - j0 j7 j8 p4 p7 p8 p0 g7 w8711 l8920 w8930 l8935 w8946 w8947 l8949 l8950 w8953 l8956 h9047; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T2
      ·
        have e0 : v 0 = -1 := by clear * - h9047; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9027 l9030; omega
        have e2 : v 2 = -1 := by clear * - k2 g2 h9047; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l8950 w9022 l9025; omega
        have e4 : v 4 = -1 := by clear * - k4 g4 h9047; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j5 p1 p5 g1 g5 w8931 l8936 w8946 l8949 w9027 l9030 h9047; omega
        have e6 : v 6 = -1 := by clear * - k6 g6 h9047; omega
        have e7 : v 7 = -1 := by clear * - k7 g7 h9047; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j7 j8 k7 p1 p7 p8 p0 g1 g8 w9027 l9030 h9047; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

theorem sub8958 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    (hs8941 : s 6 + q = (s 0 + 1 * K))
    (hs8948 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    (hs8955 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  have w8946 := Wc (s 4) (s 4 + q) (by ring)
  have w8947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l8949 := L6 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
  have l8950 := L6 (0) (s 4 + q - 1) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
  have w8953 := Wc (s 7 - q) (s 7) (by ring)
  have w8954 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l8956 := L4 (0) (s 7 - q) (by clear * - hs8948; omega) (by clear * - hs8955; omega)
  have l8957 := L4 (0) (s 7 - q - 1) (by clear * - hs8948; omega) (by clear * - hs8955; omega)
  have A8959 := loc2t (s 5 + q)
  have w8960 := Wc (s 5) (s 5 + q) (by ring)
  have w8961 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs8962 : s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m5 j6 j7 p6 p7 g6 g7 hs8712 hs8932 hs8955 w8960 A8959; rcases A8959 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8959
  rcases hs8962 with hs8962 | hs8962
  ·
    have l8963 := L8 (0) (s 5 + q) (by clear * - hs8962; omega) (by clear * - m5 hs8932; omega)
    have l8964 := L7 (0) (s 5 + q - 1) (by clear * - hs8955; omega) (by clear * - hs8962; omega)
    exact sub8965 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932 hs8941 hs8948 hs8955 hs8962
  ·
    have l9048 := L8 (0) (s 5 + q) (by clear * - hs8962; omega) (by clear * - hs8962; omega)
    have l9049 := L8 (0) (s 5 + q - 1) (by clear * - hs8962; omega) (by clear * - hs8962; omega)
    have e0 : v 0 = -1 := by clear * - j0 p5 p0 g0 w8710 l8919 w8961 l9049; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p5 p0 g1 g3 w8710 l8919 w8930 l8935 w8947 l8950 w8961 l9049; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p5 p0 g2 w8710 l8919 w8961 l9049; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p5 p0 g1 g3 w8710 l8919 w8930 l8935 w8947 l8950 w8961 l9049; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p5 p0 g4 w8710 l8919 w8961 l9049; omega
    have e5 : v 5 = 1 := by clear * - j5 p0 g5 w8931 l8936 w8961 l9049; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p5 p0 g6 w8710 l8919 w8961 l9049; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p5 p0 g7 w8710 l8919 w8961 l9049; omega
    have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w8953 l8956 w8961 l9049; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

theorem sub8951 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    (hs8941 : s 6 + q = (s 0 + 1 * K))
    (hs8948 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  have w8946 := Wc (s 4) (s 4 + q) (by ring)
  have w8947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l8949 := L6 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
  have l8950 := L6 (0) (s 4 + q - 1) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
  have A8952 := loc2u (s 7 - q)
  have w8953 := Wc (s 7 - q) (s 7) (by ring)
  have w8954 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs8955 : ((s 4 + 0 * K) < s 7 - q ∧ s 7 - q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m7 m8 hlast j5 j7 p5 p7 g5 g7 hs8941 w8946 hs8948 l8949 w8953 A8952; rcases A8952 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8952
  have l8956 := L4 (0) (s 7 - q) (by clear * - hs8948; omega) (by clear * - hs8955; omega)
  have l8957 := L4 (0) (s 7 - q - 1) (by clear * - hs8948; omega) (by clear * - hs8955; omega)
  exact sub8958 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932 hs8941 hs8948 hs8955

theorem sub9066 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    (hs8941 : s 6 + q = (s 0 + 1 * K))
    (hs8948 : s 4 + q = (s 7 + 0 * K))
    (hs9056 : s 5 + q = (s 8 + 0 * K))
    (hs9063 : s 7 - q = (s 4 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  have w8946 := Wc (s 4) (s 4 + q) (by ring)
  have w8947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l9050 := L7 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - m7 hs8948; omega)
  have l9051 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs8712 hs8932; omega) (by clear * - hs8948; omega)
  have w9054 := Wc (s 5) (s 5 + q) (by ring)
  have w9055 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l9057 := L8 (0) (s 5 + q) (by clear * - hs9056; omega) (by clear * - m5 hs8932; omega)
  have l9058 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs8948; omega) (by clear * - hs9056; omega)
  have w9061 := Wc (s 7 - q) (s 7) (by ring)
  have w9062 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l9064 := L4 (0) (s 7 - q) (by clear * - hs8948; omega) (by clear * - m4 hs8948; omega)
  have l9065 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs8948; omega) (by clear * - hs8948; omega)
  have A9067 := loc2u (s 8 - q)
  have w9068 := Wc (s 8 - q) (s 8) (by ring)
  have w9069 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs9070 : s 8 - q = (s 5 + 0 * K) := by clear * - hs9056; omega
  clear A9067
  have l9071 := L5 (0) (s 8 - q) (by clear * - hs9056; omega) (by clear * - m8 hlast hs8932; omega)
  have l9072 := L4 (0) (s 8 - q - 1) (by clear * - m7 hs8948; omega) (by clear * - hs9056; omega)
  have A9073 := loc2t (s 8 + q)
  have w9074 := Wc (s 8) (s 8 + q) (by ring)
  have w9075 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs9076 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) ∨ s 8 + q = (s 3 + 1 * K) := by clear * - m3 m5 m6 m7 j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p8 g1 g3 g7 w8711 hs8712 l8920 w8930 hs8932 l8935 hs8948 hs9056 w9075 A9073; rcases A9073 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9073
  rcases hs9076 with hs9076 | hs9076 | hs9076 | hs9076
  ·
    have l9077 := L0 (1) (s 8 + q) (by clear * - hs9076; omega) (by clear * - hs9076; omega)
    have l9078 := L0 (1) (s 8 + q - 1) (by clear * - hs9076; omega) (by clear * - hs9076; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9074 l9077; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w8930 l8935 w8947 l9051 w9074 l9077; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9074 l9077; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w8930 l8935 w8947 l9051 w9074 l9077; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9074 l9077; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w8931 l8936 w9074 l9077; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9074 l9077; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w9074 l9077; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w9074 w9075 l9077 l9078; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9079 := L1 (1) (s 8 + q) (by clear * - hs9076; omega) (by clear * - m1 hs9076; omega)
    have l9080 := L0 (1) (s 8 + q - 1) (by clear * - m6 m7 hs8932; omega) (by clear * - hs9076; omega)
    have A9081 := loc2t (s 1 + q)
    have w9082 := Wc (s 1) (s 1 + q) (by ring)
    have w9083 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs9084 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m3 m6 m7 j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w8931 hs8932 l8936 hs8948 hs9056 hs9076 w9083 A9081; rcases A9081 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9081
    have l9085 := L6 (0) (s 1 + q) (by clear * - hs9084; omega) (by clear * - hs9084; omega)
    have l9086 := L6 (0) (s 1 + q - 1) (by clear * - hs9084; omega) (by clear * - hs9084; omega)
    have A9087 := loc2t (s 2 + q)
    have w9088 := Wc (s 2) (s 2 + q) (by ring)
    have w9089 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs9090 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs8948 hs9084; omega
    clear A9087
    have l9091 := L6 (0) (s 2 + q) (by clear * - hs9090; omega) (by clear * - hs9090; omega)
    have l9092 := L6 (0) (s 2 + q - 1) (by clear * - hs9090; omega) (by clear * - hs9090; omega)
    have A9093 := loc2t (s 3 + q)
    have w9094 := Wc (s 3) (s 3 + q) (by ring)
    have w9095 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs9096 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 hs8948 hs9084; omega
    clear A9093
    have l9097 := L6 (0) (s 3 + q) (by clear * - hs9096; omega) (by clear * - hs9096; omega)
    have l9098 := L6 (0) (s 3 + q - 1) (by clear * - hs9096; omega) (by clear * - hs9096; omega)
    have A9099 := loc2t (s 7 + q)
    have w9100 := Wc (s 7) (s 7 + q) (by ring)
    have w9101 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs9102 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m7 hs8932 hs9076 hs9084; omega
    clear A9099
    have l9103 := L0 (1) (s 7 + q) (by clear * - hs9102; omega) (by clear * - hs9102; omega)
    have l9104 := L0 (1) (s 7 + q - 1) (by clear * - hs9102; omega) (by clear * - hs9102; omega)
    have A9105 := loc2u (s 1 - q)
    have w9106 := Wc (s 1 - q) (s 1) (by ring)
    have w9107 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9108 : s 1 - q = (s 8 - 1 * K) := by clear * - hs9076; omega
    clear A9105
    have l9109 := L8 (-1) (s 1 - q) (by clear * - hs9076; omega) (by clear * - m8 hlast hs9076; omega)
    have l9110 := L7 (-1) (s 1 - q - 1) (by clear * - hs9102; omega) (by clear * - hs9108; omega)
    have A9111 := loc2u (s 2 - q)
    have w9112 := Wc (s 2 - q) (s 2) (by ring)
    have w9113 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs9114 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 m3 hs8712 hs9076; omega
    clear A9111
    have l9115 := L8 (-1) (s 2 - q) (by clear * - hs9114; omega) (by clear * - hs9114; omega)
    have l9116 := L8 (-1) (s 2 - q - 1) (by clear * - hs9114; omega) (by clear * - hs9114; omega)
    have e0 : v 0 = -1 := by clear * - j0 j2 p2 p0 g0 g2 w8930 l8935 w9082 l9085 w9112 l9115; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9082 l9085; omega
    have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9082 l9085 w9088 l9091; omega
    have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w8947 l9051 w9088 l9091; omega
    have e4 : v 4 = -1 := by clear * - j0 j2 k4 p2 p0 g2 g4 w8930 l8935 w9082 l9085 w9112 l9115; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p0 g3 g5 w8930 w8931 l8935 l8936 w8947 l9051 w9112 l9115; omega
    have e6 : v 6 = -1 := by clear * - j0 j2 k6 p2 p0 g2 g6 w8930 l8935 w9082 l9085 w9112 l9115; omega
    have e7 : v 7 = -1 := by clear * - j0 j2 k7 p2 p0 g2 g7 w8930 l8935 w9082 l9085 w9112 l9115; omega
    have e8 : v 8 = 1 := by clear * - j3 j8 p3 p4 g3 g8 w8930 l8935 w8947 l9051 w9075 l9080 w9112 l9115; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9117 := L2 (1) (s 8 + q) (by clear * - hs9076; omega) (by clear * - hs9076; omega)
    have l9118 := L2 (1) (s 8 + q - 1) (by clear * - hs9076; omega) (by clear * - hs9076; omega)
    have e0 : v 0 = -1 := by clear * - j0 j3 p3 p4 p0 g0 g3 w8930 l8935 w8947 l9051 w9074 l9117; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p0 g1 g3 w8930 l8935 w8947 l9051 w9074 l9117; omega
    have e2 : v 2 = -1 := by clear * - j0 j3 k2 p3 p4 p0 g2 g3 w8930 l8935 w8947 l9051 w9074 l9117; omega
    have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w8711 l8920 w9074 l9117; omega
    have e4 : v 4 = -1 := by clear * - j0 j3 k4 p3 p4 p0 g3 g4 w8930 l8935 w8947 l9051 w9074 l9117; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p0 g3 g5 w8930 w8931 l8935 l8936 w8947 l9051 w9074 l9117; omega
    have e6 : v 6 = -1 := by clear * - j0 j3 k6 p3 p4 p0 g3 g6 w8930 l8935 w8947 l9051 w9074 l9117; omega
    have e7 : v 7 = -1 := by clear * - j0 j3 k7 p3 p4 p0 g3 g7 w8930 l8935 w8947 l9051 w9074 l9117; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j7 j8 k7 p3 p4 p7 p8 p0 g3 g8 w8930 l8935 w8947 l9051 w9074 l9117; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9119 := L3 (1) (s 8 + q) (by clear * - hs9076; omega) (by clear * - m3 hs9076; omega)
    have l9120 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs9076; omega) (by clear * - hs9076; omega)
    have A9121 := loc2t (s 3 + q)
    have w9122 := Wc (s 3) (s 3 + q) (by ring)
    have w9123 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs9124 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m6 m8 hlast j0 j3 j4 j5 k4 p4 p5 g3 g5 hs8712 w8930 w8931 hs8932 l8935 l8936 w8947 hs8948 l9051 hs9056 hs9076 w9123 A9121; rcases A9121 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9121
    have l9125 := L6 (0) (s 3 + q) (by clear * - hs9124; omega) (by clear * - hs9124; omega)
    have l9126 := L6 (0) (s 3 + q - 1) (by clear * - hs9124; omega) (by clear * - hs9124; omega)
    have A9127 := loc2u (s 1 - q)
    have w9128 := Wc (s 1 - q) (s 1) (by ring)
    have w9129 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9130 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - m0 m1 m2 m5 j1 j7 p1 p7 g1 g7 hs8712 w8930 hs8932 l8935 hs9056 hs9076 hs9124 w9128 A9127; rcases A9127 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9127
    have l9131 := L6 (-1) (s 1 - q) (by clear * - hs9130; omega) (by clear * - hs9130; omega)
    have l9132 := L6 (-1) (s 1 - q - 1) (by clear * - hs9130; omega) (by clear * - hs9130; omega)
    have A9133 := loc2u (s 3 - q)
    have w9134 := Wc (s 3 - q) (s 3) (by ring)
    have w9135 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs9136 : s 3 - q = (s 8 - 1 * K) := by clear * - hs9076; omega
    clear A9133
    have l9137 := L8 (-1) (s 3 - q) (by clear * - hs9076; omega) (by clear * - m8 hlast hs9076; omega)
    have l9138 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs9076; omega) (by clear * - hs9076; omega)
    have A9139 := loc2u (s 5 - q)
    have w9140 := Wc (s 5 - q) (s 5) (by ring)
    have w9141 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs9142 : s 5 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 5 - q ∧ s 5 - q < (s 2 + 0 * K)) := by clear * - m1 m2 m7 m8 hlast j1 j2 j6 p1 p2 p6 g1 g2 g6 hs8712 hs8932 hs8948 hs9056 hs9124 w9128 l9131 w9140 A9139; rcases A9139 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9139
    rcases hs9142 with hs9142 | hs9142
    ·
      have l9143 := L1 (0) (s 5 - q) (by clear * - hs9142; omega) (by clear * - m1 hs9142; omega)
      have l9144 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs8712; omega) (by clear * - hs9142; omega)
      rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p4 g0 w8711 l8920 w8930 l8935 w8947 l9051; omega) with h9145 | h9145
      ·
        rcases (show v 4 = -2 ∨ v 4 = -1 from by clear * - k4 g4 h9145; omega) with h9146 | h9146
        ·
          have e0 : v 0 = -2 := by clear * - h9145; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9128 l9131; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w9123 l9126 w9128 l9131; omega
          have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l9051 w9123 l9126; omega
          have e4 : v 4 = -2 := by clear * - h9146; omega
          have e5 : v 5 = 2 := by clear * - j0 j4 j5 p5 w8710 l8919 w8930 w8931 l8935 l8936 w8947 l9051 w9128 l9131 w9140 l9143 h9145 h9146; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w9128 l9131 w9140 l9143; omega
          have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w9075 l9120 w9123 l9126; omega
          have e8 : v 8 = 2 := by clear * - j0 j4 j8 p3 p8 p0 w8710 l8919 w8930 l8935 w8946 w8947 l9050 l9051 w9075 l9120 w9123 l9126 h9145 h9146; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T0
        ·
          have e0 : v 0 = -2 := by clear * - h9145; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9128 l9131; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w9123 l9126 w9128 l9131; omega
          have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l9051 w9123 l9126; omega
          have e4 : v 4 = -1 := by clear * - h9146; omega
          have e5 : v 5 = 1 := by clear * - j0 j4 j5 p4 p5 g5 w8711 l8920 w8930 l8935 w9128 l9131 w9140 l9143 h9145 h9146; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w9128 l9131 w9140 l9143; omega
          have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w9075 l9120 w9123 l9126; omega
          have e8 : v 8 = 2 := by clear * - j0 j7 j8 p3 p4 p7 p8 p0 g7 w8711 l8920 w8930 l8935 w8947 l9051 w9075 l9120 w9123 l9126 h9145; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T2
      ·
        have e0 : v 0 = -1 := by clear * - h9145; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9128 l9131; omega
        have e2 : v 2 = -1 := by clear * - k2 g2 h9145; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l9051 w9123 l9126; omega
        have e4 : v 4 = -1 := by clear * - k4 g4 h9145; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j3 j4 j5 k4 p1 p4 p5 g1 g3 g5 w8931 l8936 w9123 l9126 w9128 l9131 h9145; omega
        have e6 : v 6 = -1 := by clear * - k6 g6 h9145; omega
        have e7 : v 7 = -1 := by clear * - k7 g7 h9145; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j7 j8 k7 p1 p7 p8 p0 g1 g8 w9128 l9131 h9145; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
    ·
      have l9147 := L1 (0) (s 5 - q) (by clear * - hs9142; omega) (by clear * - hs9142; omega)
      have l9148 := L1 (0) (s 5 - q - 1) (by clear * - hs9142; omega) (by clear * - hs9142; omega)
      rcases (show v 0 = -2 ∨ v 0 = -1 from by clear * - j0 p4 g0 w8711 l8920 w8930 l8935 w8947 l9051; omega) with h9149 | h9149
      ·
        have e0 : v 0 = -2 := by clear * - h9149; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9128 l9131; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w9123 l9126 w9128 l9131; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l9051 w9123 l9126; omega
        have e4 : v 4 = -1 := by clear * - j2 j4 p2 p3 p5 g2 g4 w8947 l9051 w9123 l9126 w9141 l9148; omega
        have e5 : v 5 = 1 := by clear * - j5 g5 w9140 w9141 l9147 l9148; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w9128 l9131 w9140 l9147; omega
        have e7 : v 7 = -1 := by clear * - j7 p3 p7 p8 g7 w9075 l9120 w9123 l9126; omega
        have e8 : v 8 = 2 := by clear * - j0 j7 j8 p3 p4 p7 p8 p0 g7 w8711 l8920 w8930 l8935 w8947 l9051 w9075 l9120 w9123 l9126 h9149; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T2
      ·
        have e0 : v 0 = -1 := by clear * - h9149; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8930 l8935 w9128 l9131; omega
        have e2 : v 2 = -1 := by clear * - k2 g2 h9149; omega
        have e3 : v 3 = 1 := by clear * - j3 p4 g3 w8947 l9051 w9123 l9126; omega
        have e4 : v 4 = -1 := by clear * - k4 g4 h9149; omega
        have e5 : v 5 = 1 := by clear * - j0 j1 j5 p1 g1 g5 w8931 l8936 w9141 l9148 h9149; omega
        have e6 : v 6 = -1 := by clear * - k6 g6 h9149; omega
        have e7 : v 7 = -1 := by clear * - k7 g7 h9149; omega
        have e8 : v 8 = 1 := by clear * - j0 j1 j7 j8 k7 p1 p7 p8 p0 g1 g8 w9128 l9131 h9149; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

theorem sub9059 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    (hs8941 : s 6 + q = (s 0 + 1 * K))
    (hs8948 : s 4 + q = (s 7 + 0 * K))
    (hs9056 : s 5 + q = (s 8 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  have w8946 := Wc (s 4) (s 4 + q) (by ring)
  have w8947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l9050 := L7 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - m7 hs8948; omega)
  have l9051 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs8712 hs8932; omega) (by clear * - hs8948; omega)
  have w9054 := Wc (s 5) (s 5 + q) (by ring)
  have w9055 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l9057 := L8 (0) (s 5 + q) (by clear * - hs9056; omega) (by clear * - m5 hs8932; omega)
  have l9058 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs8948; omega) (by clear * - hs9056; omega)
  have A9060 := loc2u (s 7 - q)
  have w9061 := Wc (s 7 - q) (s 7) (by ring)
  have w9062 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs9063 : s 7 - q = (s 4 + 0 * K) := by clear * - hs8948; omega
  clear A9060
  have l9064 := L4 (0) (s 7 - q) (by clear * - hs8948; omega) (by clear * - m4 hs8948; omega)
  have l9065 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs8948; omega) (by clear * - hs8948; omega)
  exact sub9066 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932 hs8941 hs8948 hs9056 hs9063

theorem sub9052 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    (hs8941 : s 6 + q = (s 0 + 1 * K))
    (hs8948 : s 4 + q = (s 7 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  have w8946 := Wc (s 4) (s 4 + q) (by ring)
  have w8947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l9050 := L7 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - m7 hs8948; omega)
  have l9051 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs8712 hs8932; omega) (by clear * - hs8948; omega)
  have A9053 := loc2t (s 5 + q)
  have w9054 := Wc (s 5) (s 5 + q) (by ring)
  have w9055 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs9056 : s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j6 j7 p6 p7 g6 g7 hs8932 hs8948 w9054 A9053; rcases A9053 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9053
  rcases hs9056 with hs9056 | hs9056
  ·
    have l9057 := L8 (0) (s 5 + q) (by clear * - hs9056; omega) (by clear * - m5 hs8932; omega)
    have l9058 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs8948; omega) (by clear * - hs9056; omega)
    exact sub9059 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932 hs8941 hs8948 hs9056
  ·
    have l9150 := L8 (0) (s 5 + q) (by clear * - hs9056; omega) (by clear * - hs9056; omega)
    have l9151 := L8 (0) (s 5 + q - 1) (by clear * - hs9056; omega) (by clear * - hs9056; omega)
    have e0 : v 0 = -1 := by clear * - j0 p5 p0 g0 w8710 l8919 w9055 l9151; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p5 p0 g1 g3 w8710 l8919 w8930 l8935 w8947 l9051 w9055 l9151; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p5 p0 g2 w8710 l8919 w9055 l9151; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p4 p5 p0 g1 g3 w8710 l8919 w8930 l8935 w8947 l9051 w9055 l9151; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p5 p0 g4 w8710 l8919 w9055 l9151; omega
    have e5 : v 5 = 1 := by clear * - j5 p0 g5 w8931 l8936 w9055 l9151; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p5 p0 g6 w8710 l8919 w9055 l9151; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p5 p0 g7 w8710 l8919 w9055 l9151; omega
    have e8 : v 8 = 1 := by clear * - j8 p5 p8 g8 w8946 l9050 w9055 l9151; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

theorem sub8944 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    (hs8941 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  have A8945 := loc2t (s 4 + q)
  have w8946 := Wc (s 4) (s 4 + q) (by ring)
  have w8947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs8948 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j7 k2 p1 p2 p3 p4 p7 g1 g3 g7 w8711 hs8712 l8920 w8930 hs8932 l8935 w8947 A8945; rcases A8945 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8945
  rcases hs8948 with hs8948 | hs8948 | hs8948
  ·
    have l8949 := L6 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
    have l8950 := L6 (0) (s 4 + q - 1) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
    exact sub8951 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932 hs8941 hs8948
  ·
    have l9050 := L7 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - m7 hs8948; omega)
    have l9051 := L6 (0) (s 4 + q - 1) (by clear * - hA m0 m1 m2 m3 hs8712 hs8932; omega) (by clear * - hs8948; omega)
    exact sub9052 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932 hs8941 hs8948
  ·
    have l9152 := L8 (0) (s 4 + q) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
    have l9153 := L8 (0) (s 4 + q - 1) (by clear * - hs8948; omega) (by clear * - hs8948; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8710 l8919 w8946 l9152; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8710 w8711 l8919 l8920 w8946 l9152; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8710 l8919 w8946 l9152; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8710 w8711 l8919 l8920 w8946 l9152; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8710 l8919 w8946 l9152; omega
    have e5 : v 5 = 1 := by clear * - j5 p5 p0 g5 w8931 l8936 w8946 l9152; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w8710 l8919 w8946 l9152; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8710 l8919 w8946 l9152; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w8710 l8919 w8946 l9152; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

theorem sub8937 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    (hs8932 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
  have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
  have A8938 := loc2t (s 6 + q)
  have w8939 := Wc (s 6) (s 6 + q) (by ring)
  have w8940 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs8941 : s 6 + q = (s 0 + 1 * K) := by clear * - hs8932; omega
  clear A8938
  have l8942 := L0 (1) (s 6 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
  have l8943 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs8932; omega) (by clear * - hs8932; omega)
  exact sub8944 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932 hs8941

theorem sub8928 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    (hs8925 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  have A8929 := loc2u (s 0 - q)
  have w8930 := Wc (s 0 - q) (s 0) (by ring)
  have w8931 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs8932 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p8 p0 g1 g3 g5 g8 hs8712 w8930 w8931 A8929; rcases A8929 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8929
  rcases hs8932 with hs8932 | hs8932 | hs8932 | hs8932 | hs8932
  ·
    have l8933 := L4 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - hs8932; omega)
    have l8934 := L4 (-1) (s 0 - q - 1) (by clear * - hs8932; omega) (by clear * - hs8932; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8710 l8919 w8931 l8934; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8710 w8711 l8919 l8920 w8931 l8934; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8710 l8919 w8931 l8934; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8710 w8711 l8919 l8920 w8931 l8934; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8710 l8919 w8931 l8934; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w8710 l8919 w8931 l8934; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8710 l8919 w8931 l8934; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8710 l8919 w8931 l8934; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w8710 l8919 w8931 l8934; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l8935 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m6 hs8932; omega)
    have l8936 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs8932; omega) (by clear * - hs8932; omega)
    exact sub8937 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925 hs8932
  ·
    have l9154 := L6 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - hs8932; omega)
    have l9155 := L6 (-1) (s 0 - q - 1) (by clear * - hs8932; omega) (by clear * - hs8932; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8930 w8931 l9154 l9155; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8711 l8920 w8930 w8931 l9154 l9155; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8930 w8931 l9154 l9155; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8711 l8920 w8930 w8931 l9154 l9155; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8930 w8931 l9154 l9155; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w8930 w8931 l9154 l9155; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8930 w8931 l9154 l9155; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8930 w8931 l9154 l9155; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w8930 w8931 l9154 l9155; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9156 := L7 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - m7 hs8932; omega)
    have l9157 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs8932; omega) (by clear * - hs8932; omega)
    have A9158 := loc2t (s 4 + q)
    have w9159 := Wc (s 4) (s 4 + q) (by ring)
    have w9160 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9161 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j4 j8 p8 g4 g8 hs8712 hs8932 w9159 w9160 A9158; rcases A9158 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9158
    rcases hs9161 with hs9161 | hs9161
    ·
      have l9162 := L7 (0) (s 4 + q) (by clear * - hs9161; omega) (by clear * - hs9161; omega)
      have l9163 := L7 (0) (s 4 + q - 1) (by clear * - hs9161; omega) (by clear * - hs9161; omega)
      have A9164 := loc2t (s 5 + q)
      have w9165 := Wc (s 5) (s 5 + q) (by ring)
      have w9166 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs9167 : s 5 + q = (s 8 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 j4 j6 j7 p5 p6 p7 g4 g6 g7 hs8932 w9160 hs9161 l9163 w9165 w9166 A9164; rcases A9164 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9164
      have l9168 := L8 (0) (s 5 + q) (by clear * - hs9167; omega) (by clear * - m5 m6 hs8932; omega)
      have l9169 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs9161; omega) (by clear * - hs9167; omega)
      have A9170 := loc2t (s 6 + q)
      have w9171 := Wc (s 6) (s 6 + q) (by ring)
      have w9172 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs9173 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs8932 hs9167; omega
      clear A9170
      have l9174 := L8 (0) (s 6 + q) (by clear * - hs9173; omega) (by clear * - hs9173; omega)
      have l9175 := L8 (0) (s 6 + q - 1) (by clear * - hs9173; omega) (by clear * - hs9173; omega)
      have A9176 := loc2t (s 7 + q)
      have w9177 := Wc (s 7) (s 7 + q) (by ring)
      have w9178 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs9179 : s 7 + q = (s 0 + 1 * K) := by clear * - hs8932; omega
      clear A9176
      have l9180 := L0 (1) (s 7 + q) (by clear * - hs8932; omega) (by clear * - m0 hs8932; omega)
      have l9181 := L8 (0) (s 7 + q - 1) (by clear * - m6 hs9173; omega) (by clear * - hs9179; omega)
      have A9182 := loc2u (s 2 - q)
      have w9183 := Wc (s 2 - q) (s 2) (by ring)
      have w9184 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs9185 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - m0 m1 m2 m3 m5 j3 j6 j7 p3 p4 p6 p7 g3 g6 g7 hs8712 hs8932 w9160 hs9161 l9163 w9165 l9168 hs9173 w9183 A9182; rcases A9182 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9182
      have l9186 := L7 (-1) (s 2 - q) (by clear * - hs9185; omega) (by clear * - hs9185; omega)
      have l9187 := L7 (-1) (s 2 - q - 1) (by clear * - hs9185; omega) (by clear * - hs9185; omega)
      have A9188 := loc2u (s 1 - q)
      have w9189 := Wc (s 1 - q) (s 1) (by ring)
      have w9190 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs9191 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m0 m1 hs8932 hs9185; omega
      clear A9188
      have l9192 := L7 (-1) (s 1 - q) (by clear * - hs9191; omega) (by clear * - hs9191; omega)
      have l9193 := L7 (-1) (s 1 - q - 1) (by clear * - hs9191; omega) (by clear * - hs9191; omega)
      have A9194 := loc2u (s 5 - q)
      have w9195 := Wc (s 5 - q) (s 5) (by ring)
      have w9196 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (clear * - m1 m3 m6 j1 j2 j6 j7 p1 p2 p4 p6 p7 g1 g2 g6 g7 hs8712 w9160 hs9161 l9163 hs9167 hs9173 w9184 hs9185 l9187 w9195 A9194; rcases A9194 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l9197 := L8 (0) (s 4 + q) (by clear * - hs9161; omega) (by clear * - hs9161; omega)
      have l9198 := L8 (0) (s 4 + q - 1) (by clear * - hs9161; omega) (by clear * - hs9161; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8710 l8919 w9159 l9197; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8710 w8711 l8919 l8920 w9159 l9197; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8710 l8919 w9159 l9197; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8710 w8711 l8919 l8920 w9159 l9197; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8710 l8919 w9159 l9197; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w8710 l8919 w9159 l9197; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w8710 l8919 w9159 l9197; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8710 l8919 w9159 l9197; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w8710 l8919 w8930 l9156 w9159 l9197; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9199 := L8 (-1) (s 0 - q) (by clear * - hs8932; omega) (by clear * - hs8932; omega)
    have l9200 := L8 (-1) (s 0 - q - 1) (by clear * - hs8932; omega) (by clear * - hs8932; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8930 l9199; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8711 l8920 w8930 l9199; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8930 l9199; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8711 l8920 w8930 l9199; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8930 l9199; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8930 l9199; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w8930 l9199; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8930 l9199; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8930 l9199; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

theorem sub8921 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8712 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
  have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
  have A8922 := loc2u (s 4 - q)
  have w8923 := Wc (s 4 - q) (s 4) (by ring)
  have w8924 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs8925 : s 4 - q = (s 0 + 0 * K) := by clear * - hs8712; omega
  clear A8922
  have l8926 := L0 (0) (s 4 - q) (by clear * - hs8712; omega) (by clear * - m0 hs8712; omega)
  have l8927 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs8712; omega) (by clear * - hs8712; omega)
  exact sub8928 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712 hs8925

theorem sub8708 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A8709 := loc2t (s 0 + q)
  have w8710 := Wc (s 0) (s 0 + q) (by ring)
  have w8711 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs8712 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p8 p0 g1 g3 g5 g8 w8710 w8711 A8709; rcases A8709 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8709
  rcases hs8712 with hs8712 | hs8712 | hs8712 | hs8712 | hs8712 | hs8712 | hs8712 | hs8712 | hs8712
  ·
    have l8713 := L0 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have l8714 := L0 (0) (s 0 + q - 1) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8711 l8714; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8711 l8714; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8711 l8714; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8711 l8714; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8711 l8714; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8711 l8714; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8711 l8714; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8711 l8714; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8711 l8714; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l8715 := L2 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m2 hs8712; omega)
    have l8716 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8712; omega) (by clear * - hs8712; omega)
    exact sub8717 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712
  ·
    have l8917 := L2 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have l8918 := L2 (0) (s 0 + q - 1) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8710 w8711 l8917 l8918; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w8710 w8711 l8917 l8918; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8710 w8711 l8917 l8918; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g8 w8710 w8711 l8917 l8918; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8710 w8711 l8917 l8918; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g8 w8710 w8711 l8917 l8918; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8710 w8711 l8917 l8918; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8710 w8711 l8917 l8918; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k7 p3 p4 p5 p6 p7 p8 p0 g3 g5 g8 w8710 w8711 l8917 l8918; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l8919 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m4 hs8712; omega)
    have l8920 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8712; omega) (by clear * - hs8712; omega)
    exact sub8921 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8712
  ·
    have l9201 := L4 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have l9202 := L4 (0) (s 0 + q - 1) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8710 w8711 l9201 l9202; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w8710 w8711 l9201 l9202; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8710 w8711 l9201 l9202; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w8710 w8711 l9201 l9202; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8710 w8711 l9201 l9202; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w8710 w8711 l9201 l9202; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8710 w8711 l9201 l9202; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8710 w8711 l9201 l9202; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w8710 w8711 l9201 l9202; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9203 := L6 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m6 hs8712; omega)
    have l9204 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs8712; omega) (by clear * - hs8712; omega)
    have A9205 := loc2u (s 0 - q)
    have w9206 := Wc (s 0 - q) (s 0) (by ring)
    have w9207 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9208 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j8 p8 p0 g8 hs8712 w9207 A9205; rcases A9205 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9205
    rcases hs9208 with hs9208 | hs9208 | hs9208
    ·
      have l9209 := L6 (-1) (s 0 - q) (by clear * - hs9208; omega) (by clear * - hs9208; omega)
      have l9210 := L6 (-1) (s 0 - q - 1) (by clear * - hs9208; omega) (by clear * - hs9208; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8710 l9203 w9207 l9210; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w8710 w8711 l9203 l9204 w9207 l9210; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8710 l9203 w9207 l9210; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w8710 w8711 l9203 l9204 w9207 l9210; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8710 l9203 w9207 l9210; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w8710 w8711 l9203 l9204 w9207 l9210; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8710 l9203 w9207 l9210; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8710 l9203 w9207 l9210; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w8710 l9203 w9207 l9210; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
    ·
      have l9211 := L7 (-1) (s 0 - q) (by clear * - hs9208; omega) (by clear * - m7 hs9208; omega)
      have l9212 := L6 (-1) (s 0 - q - 1) (by clear * - hq1 hs8712; omega) (by clear * - hs9208; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8710 l9203 w9207 l9212; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w8710 w8711 l9203 l9204 w9207 l9212; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8710 l9203 w9207 l9212; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w8710 w8711 l9203 l9204 w9207 l9212; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8710 l9203 w9207 l9212; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w8710 w8711 l9203 l9204 w9207 l9212; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8710 l9203 w9207 l9212; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8710 l9203 w9207 l9212; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w8710 l9203 w9206 w9207 l9211 l9212; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
    ·
      have l9213 := L8 (-1) (s 0 - q) (by clear * - hs9208; omega) (by clear * - hs9208; omega)
      have l9214 := L8 (-1) (s 0 - q - 1) (by clear * - hs9208; omega) (by clear * - hs9208; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9206 l9213; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w8711 l9204 w9206 l9213; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9206 l9213; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w8711 l9204 w9206 l9213; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9206 l9213; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w8711 l9204 w9206 l9213; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9206 l9213; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w9206 l9213; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w9206 l9213; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9215 := L6 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have l9216 := L6 (0) (s 0 + q - 1) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8710 w8711 l9215 l9216; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w8710 w8711 l9215 l9216; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8710 w8711 l9215 l9216; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w8710 w8711 l9215 l9216; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8710 w8711 l9215 l9216; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w8710 w8711 l9215 l9216; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w8710 w8711 l9215 l9216; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8710 w8711 l9215 l9216; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w8710 w8711 l9215 l9216; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34
  ·
    have l9217 := L7 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - m7 hs8712; omega)
    have l9218 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs8712; omega) (by clear * - hs8712; omega)
    have A9219 := loc2t (s 6 + q)
    have w9220 := Wc (s 6) (s 6 + q) (by ring)
    have w9221 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs9222 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j6 j8 p8 p0 g6 g8 w8711 hs8712 l9218 w9221 A9219; rcases A9219 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9219
    have l9223 := L8 (0) (s 6 + q) (by clear * - hs9222; omega) (by clear * - hs9222; omega)
    have l9224 := L8 (0) (s 6 + q - 1) (by clear * - hs9222; omega) (by clear * - hs9222; omega)
    have A9225 := loc2t (s 7 + q)
    have w9226 := Wc (s 7) (s 7 + q) (by ring)
    have w9227 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j6 j7 p7 g6 g7 hs8712 w9221 hs9222 l9224 w9226 A9225; rcases A9225 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9228 := L8 (0) (s 0 + q) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have l9229 := L8 (0) (s 0 + q - 1) (by clear * - hs8712; omega) (by clear * - hs8712; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8710 l9228; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8710 l9228; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8710 l9228; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8710 l9228; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8710 l9228; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8710 l9228; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w8710 l9228; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8710 l9228; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g8 w8710 l9228; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T34

end J9CycleWords
