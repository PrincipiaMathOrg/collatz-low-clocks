import Collatz.Community.Ledger.J10CycleWordsLoc3

/-!
# `J = 10` cycle words: generated case analysis, part 25

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-++--+-+-+, -++--+-++-, -++--+-+++, -++--++---, -++--++--+, -++--++-+-, -++--++-++, -++--+++--, -++--+++-+, -++--++++-, -++--+++++, -++-+-----, -++-+----+, -++-+---+-, -++-+---++, -++-+--+-- of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub1018690 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    (hs1018557 : s 4 - q = (s 0 + 0 * K))
    (hs1018564 : s 0 - q = (s 6 - 1 * K))
    (hs1018571 : s 6 + q = (s 0 + 1 * K))
    (hs1018578 : s 3 - q = (s 8 - 1 * K))
    (hs1018680 : s 8 + q = (s 3 + 1 * K))
    (hs1018687 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018562 := Wc (s 0 - q) (s 0) (by ring)
  have w1018563 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1018565 := L6 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m6 hs1018564; omega)
  have l1018566 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018569 := Wc (s 6) (s 6 + q) (by ring)
  have w1018570 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1018572 := L0 (1) (s 6 + q) (by clear * - hs1018564; omega) (by clear * - m0 hs1018564; omega)
  have l1018573 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018576 := Wc (s 3 - q) (s 3) (by ring)
  have w1018577 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1018674 := L8 (-1) (s 3 - q) (by clear * - hs1018578; omega) (by clear * - m8 hs1018578; omega)
  have l1018675 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs1018578; omega) (by clear * - hs1018578; omega)
  have w1018678 := Wc (s 8) (s 8 + q) (by ring)
  have w1018679 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1018681 := L3 (1) (s 8 + q) (by clear * - hs1018578; omega) (by clear * - m3 hs1018578; omega)
  have l1018682 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs1018578; omega) (by clear * - hs1018578; omega)
  have w1018685 := Wc (s 9) (s 9 + q) (by ring)
  have w1018686 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have l1018688 := L3 (1) (s 9 + q) (by clear * - hs1018687; omega) (by clear * - hs1018687; omega)
  have l1018689 := L3 (1) (s 9 + q - 1) (by clear * - hs1018687; omega) (by clear * - hs1018687; omega)
  have A1018691 := loc2u (s 1 - q)
  have w1018692 := Wc (s 1 - q) (s 1) (by ring)
  have w1018693 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs1018694 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) ∨ s 1 - q = (s 7 - 1 * K) := by have hR := rU_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018691 (by clear * - m0 hs1018564; omega) (by clear * - m1 m2 hs1018578; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w1018577 l1018675 w1018693 hR; omega)
  clear A1018691
  rcases hs1018694 with hs1018694 | hs1018694
  ·
    have l1018695 := L6 (-1) (s 1 - q) (by clear * - hs1018694; omega) (by clear * - hs1018694; omega)
    have l1018696 := L6 (-1) (s 1 - q - 1) (by clear * - hs1018694; omega) (by clear * - hs1018694; omega)
    have A1018697 := loc2t (s 4 + q)
    have w1018698 := Wc (s 4) (s 4 + q) (by ring)
    have w1018699 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1018700 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018697 (by clear * - hA m0 m1 m2 hs1018504 hs1018564 hs1018687; omega) (by clear * - m4 m5 hs1018564; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018675 w1018698 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018675 w1018698 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 l1018551 w1018576 l1018674 w1018698 hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 l1018551 w1018576 l1018674 w1018698 hR; omega)
    clear A1018697
    rcases hs1018700 with hs1018700 | hs1018700 | hs1018700
    ·
      have l1018701 := L6 (0) (s 4 + q) (by clear * - hs1018700; omega) (by clear * - hs1018700; omega)
      have l1018702 := L6 (0) (s 4 + q - 1) (by clear * - hs1018700; omega) (by clear * - hs1018700; omega)
      have A1018703 := loc2t (s 3 + q)
      have w1018704 := Wc (s 3) (s 3 + q) (by ring)
      have w1018705 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018703 (by clear * - hA m7 hs1018504 hs1018571 hs1018578 hs1018700; omega) (by clear * - hs1018687 hs1018700; omega); clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018565 w1018705 hR; omega)
    ·
      have l1018706 := L8 (0) (s 4 + q) (by clear * - hs1018700; omega) (by clear * - m8 hs1018700; omega)
      have l1018707 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1018700; omega) (by clear * - hs1018700; omega)
      rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018576 l1018674 w1018698 l1018706; omega) with h1018708 | h1018708
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p4 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018674 l1018675 w1018699 l1018707 h1018708; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018692 l1018695; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018698 w1018699 l1018706 l1018707; omega
        have e3 : v 3 = -1 := by clear * - j3 p4 g3 w1018577 l1018675 w1018699 l1018707; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018698 l1018706; omega
        have e5 : v 5 = 1 := by clear * - h1018708; omega
        have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 g1 g6 w1018502 l1018551 w1018692 l1018695 h1018708; omega
        have e7 : v 7 = 1 := by clear * - j1 j7 p1 p4 p7 g1 g7 w1018502 l1018551 w1018576 l1018674 w1018692 l1018695 w1018698 w1018699 l1018706 l1018707; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1018576 l1018674 w1018699 l1018707; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 p1 p2 p3 p4 p5 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018563 l1018566 w1018576 w1018577 l1018674 l1018675 w1018698 w1018699 l1018706 l1018707 h1018708; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018692 l1018695; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018698 w1018699 l1018706 l1018707; omega
        have e3 : v 3 = -1 := by clear * - j3 p4 g3 w1018577 l1018675 w1018699 l1018707; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018698 l1018706; omega
        have e5 : v 5 = 2 := by clear * - h1018708; omega
        have e6 : v 6 = -2 := by clear * - j1 j2 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 w1018502 l1018551 w1018562 l1018565 w1018576 w1018577 l1018674 l1018675 w1018692 l1018695 w1018698 w1018699 l1018706 l1018707 h1018708; omega
        have e7 : v 7 = 1 := by clear * - j1 j7 p1 p4 p7 g1 g7 w1018502 l1018551 w1018576 l1018674 w1018692 l1018695 w1018698 w1018699 l1018706 l1018707; omega
        have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1018576 l1018674 w1018699 l1018707; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
    ·
      have l1018709 := L8 (0) (s 4 + q) (by clear * - hs1018700; omega) (by clear * - hs1018700; omega)
      have l1018710 := L8 (0) (s 4 + q - 1) (by clear * - hs1018700; omega) (by clear * - hs1018700; omega)
      have A1018711 := loc2t (s 7 + q)
      have w1018712 := Wc (s 7) (s 7 + q) (by ring)
      have w1018713 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1018714 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018711 (by clear * - hs1018694; omega) (by clear * - m7 hs1018578; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w1018562 l1018565 w1018713 hR; omega)
      clear A1018711
      rcases hs1018714 with hs1018714 | hs1018714
      ·
        have l1018715 := L1 (1) (s 7 + q) (by clear * - hs1018694; omega) (by clear * - hs1018714; omega)
        have l1018716 := L1 (1) (s 7 + q - 1) (by clear * - hs1018694; omega) (by clear * - hs1018714; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018576 l1018674 w1018698 l1018709; omega) with h1018717 | h1018717
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j4 j5 j6 j9 p1 p4 p5 p6 p9 p0 g1 g4 g6 g9 w1018502 l1018551 w1018563 l1018566 w1018576 l1018674 w1018692 l1018695 h1018717; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018692 l1018695; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018712 l1018715; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018695 w1018712 l1018715; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018698 l1018709; omega
          have e5 : v 5 = 1 := by clear * - h1018717; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 g1 g6 w1018502 l1018551 w1018692 l1018695 h1018717; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018695 w1018712 l1018715; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018695 w1018712 l1018715; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j5 j6 k3 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 l1018674 w1018698 l1018709 h1018717; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018692 l1018695; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018712 l1018715; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018695 w1018712 l1018715; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018698 l1018709; omega
          have e5 : v 5 = 2 := by clear * - h1018717; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j2 j3 j5 j6 k3 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 l1018674 w1018698 l1018709 h1018717; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018695 w1018712 l1018715; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018695 w1018712 l1018715; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
      ·
        have l1018718 := L2 (1) (s 7 + q) (by clear * - hs1018714; omega) (by clear * - m7 hs1018578; omega)
        have l1018719 := L1 (1) (s 7 + q - 1) (by clear * - hs1018694; omega) (by clear * - hs1018714; omega)
        have A1018720 := loc2u (s 2 - q)
        have w1018721 := Wc (s 2 - q) (s 2) (by ring)
        have w1018722 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        have hs1018723 : s 2 - q = (s 7 - 1 * K) := by clear * - hs1018714; omega
        clear A1018720
        have l1018724 := L7 (-1) (s 2 - q) (by clear * - hs1018714; omega) (by clear * - m2 hs1018578; omega)
        have l1018725 := L6 (-1) (s 2 - q - 1) (by clear * - m1 hs1018694; omega) (by clear * - hs1018714; omega)
        have A1018726 := loc2u (s 7 - q)
        have w1018727 := Wc (s 7 - q) (s 7) (by ring)
        have w1018728 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
        have hs1018729 : ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by have hR := rU_26_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018726 (by clear * - hq1 hs1018714; omega) (by clear * - m7 hs1018700; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p7 g1 g2 w1018562 l1018565 w1018728 hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w1018562 l1018565 w1018728 hR; omega); (next => clear * - hR; omega)
        clear A1018726
        have l1018730 := L3 (0) (s 7 - q) (by clear * - hs1018729; omega) (by clear * - hs1018729; omega)
        have l1018731 := L3 (0) (s 7 - q - 1) (by clear * - hs1018729; omega) (by clear * - hs1018729; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018576 l1018674 w1018698 l1018709; omega) with h1018732 | h1018732
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018674 l1018675 w1018727 l1018730 h1018732; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018692 l1018695; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018698 l1018709 w1018727 l1018730; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018577 l1018675 w1018727 l1018730; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018698 l1018709; omega
          have e5 : v 5 = 1 := by clear * - h1018732; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 g1 g6 w1018502 l1018551 w1018692 l1018695 h1018732; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 p7 g1 g7 w1018502 l1018551 w1018576 l1018674 w1018692 l1018695 w1018698 l1018709 w1018727 l1018730; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018674 w1018727 l1018730; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018674 l1018675 w1018698 l1018709 w1018727 l1018730 h1018732; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018692 l1018695; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018698 l1018709 w1018727 l1018730; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018577 l1018675 w1018727 l1018730; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018698 l1018709; omega
          have e5 : v 5 = 2 := by clear * - h1018732; omega
          have e6 : v 6 = -2 := by clear * - j1 j2 j5 j6 p1 p2 p3 p5 p6 g1 g2 w1018502 l1018551 w1018562 l1018565 w1018576 w1018577 l1018674 l1018675 w1018692 l1018695 w1018698 l1018709 w1018727 l1018730 h1018732; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 p7 g1 g7 w1018502 l1018551 w1018576 l1018674 w1018692 l1018695 w1018698 l1018709 w1018727 l1018730; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018674 w1018727 l1018730; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
  ·
    have l1018733 := L7 (-1) (s 1 - q) (by clear * - hs1018694; omega) (by clear * - m1 m2 hs1018578; omega)
    have l1018734 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1018564; omega) (by clear * - hs1018694; omega)
    have A1018735 := loc2t (s 7 + q)
    have w1018736 := Wc (s 7) (s 7 + q) (by ring)
    have w1018737 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1018738 : s 7 + q = (s 1 + 1 * K) := by clear * - hs1018694; omega
    clear A1018735
    have l1018739 := L1 (1) (s 7 + q) (by clear * - hs1018738; omega) (by clear * - m1 hs1018694; omega)
    have l1018740 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1018564; omega) (by clear * - hs1018694; omega)
    have A1018741 := loc2u (s 2 - q)
    have w1018742 := Wc (s 2 - q) (s 2) (by ring)
    have w1018743 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1018744 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - m1 m2 hs1018578 hs1018694; omega
    clear A1018741
    have l1018745 := L7 (-1) (s 2 - q) (by clear * - hs1018744; omega) (by clear * - hs1018744; omega)
    have l1018746 := L7 (-1) (s 2 - q - 1) (by clear * - hs1018744; omega) (by clear * - hs1018744; omega)
    have A1018747 := loc2t (s 1 + q)
    have w1018748 := Wc (s 1) (s 1 + q) (by ring)
    have w1018749 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1018750 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018747 (by clear * - m0 hs1018504; omega) (by clear * - hq1 hs1018694; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1018563 l1018566 w1018749 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1018563 l1018566 w1018749 hR; omega); (next => clear * - hR; omega)
    clear A1018747
    rcases hs1018750 with hs1018750 | hs1018750 | hs1018750
    ·
      have l1018751 := L4 (0) (s 1 + q) (by clear * - hs1018750; omega) (by clear * - hs1018750; omega)
      have l1018752 := L4 (0) (s 1 + q - 1) (by clear * - hs1018750; omega) (by clear * - hs1018750; omega)
      have A1018753 := loc2u (s 6 - q)
      have w1018754 := Wc (s 6 - q) (s 6) (by ring)
      have w1018755 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      have hs1018756 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) ∨ s 6 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 6 - q ∧ s 6 - q < (s 4 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018753 (by clear * - m5 hs1018750; omega) (by clear * - hA m0 m1 m2 hs1018504 hs1018571 hs1018687; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018754 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018754 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1018753
      rcases hs1018756 with hs1018756 | hs1018756 | hs1018756
      ·
        have l1018757 := L1 (0) (s 6 - q) (by clear * - hs1018756; omega) (by clear * - hs1018756; omega)
        have l1018758 := L1 (0) (s 6 - q - 1) (by clear * - hs1018756; omega) (by clear * - hs1018756; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j9 p1 p4 p9 p0 g1 g3 g4 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018674 l1018675 w1018692 l1018733 w1018748 l1018751; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018748 l1018751; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
        have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751; omega
        have e4 : v 4 = -1 := by clear * - j3 j4 p4 g3 g4 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1018748 l1018751 w1018755 l1018758; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1018754 w1018755 l1018757 l1018758; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018733 w1018754 l1018757; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018502 w1018503 l1018551 l1018552 w1018576 l1018674 w1018692 l1018733 w1018748 l1018751; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have l1018759 := L3 (0) (s 6 - q) (by clear * - hs1018756; omega) (by clear * - hA m0 m1 m2 hs1018504 hs1018571 hs1018687; omega)
        have l1018760 := L2 (0) (s 6 - q - 1) (by clear * - m2 hs1018756; omega) (by clear * - hs1018756; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j3 j5 p5 g3 g5 w1018503 l1018552 w1018563 l1018566 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751; omega) with h1018761 | h1018761
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j9 p1 p4 p9 p0 g1 g3 g4 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018674 l1018675 w1018692 l1018733 w1018748 l1018751; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018748 l1018751; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751; omega
          have e4 : v 4 = -1 := by clear * - j1 j4 p1 p4 g1 g4 w1018562 l1018565 w1018748 l1018751 w1018754 l1018759; omega
          have e5 : v 5 = 1 := by clear * - h1018761; omega
          have e6 : v 6 = -1 := by clear * - j0 j5 j6 k6 p5 p6 g6 w1018502 w1018503 l1018551 l1018552 w1018754 l1018759 h1018761; omega
          have e7 : v 7 = 1 := by clear * - j0 j2 j3 j7 k3 p2 p3 p7 g2 g7 w1018502 w1018503 l1018551 l1018552 w1018692 l1018733 w1018748 l1018751 w1018754 l1018759; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018502 w1018503 l1018551 l1018552 w1018576 l1018674 w1018692 l1018733 w1018748 l1018751; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j3 j5 p1 p5 g1 g3 w1018502 w1018503 l1018551 l1018552 w1018563 l1018566 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751 h1018761; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018748 l1018751; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751; omega
          have e4 : v 4 = -1 := by clear * - j1 j4 p1 p4 g1 g4 w1018562 l1018565 w1018748 l1018751 w1018754 l1018759; omega
          have e5 : v 5 = 2 := by clear * - h1018761; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j3 j5 j6 k6 p1 p5 p6 g1 g3 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751 h1018761; omega
          have e7 : v 7 = 1 := by clear * - j0 j3 j5 j6 j7 k6 p5 p6 p7 g3 g7 w1018502 w1018503 l1018551 l1018552 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751 h1018761; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018502 w1018503 l1018551 l1018552 w1018576 l1018674 w1018692 l1018733 w1018748 l1018751; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
      ·
        have l1018762 := L3 (0) (s 6 - q) (by clear * - hs1018756; omega) (by clear * - hs1018756; omega)
        have l1018763 := L3 (0) (s 6 - q - 1) (by clear * - hs1018756; omega) (by clear * - hs1018756; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j3 j4 j9 p1 p4 p9 p0 g1 g3 g4 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018674 l1018675 w1018692 l1018733 w1018748 l1018751; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018748 l1018751; omega
        have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
        have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751; omega
        have e4 : v 4 = -1 := by clear * - j1 j4 p1 p4 g1 g4 w1018562 l1018565 w1018748 l1018751 w1018754 l1018762; omega
        have e5 : v 5 = 1 := by clear * - j3 j5 p5 p6 g3 g5 w1018577 l1018675 w1018692 l1018733 w1018748 l1018751 w1018755 l1018763; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1018754 w1018755 l1018762 l1018763; omega
        have e7 : v 7 = 1 := by clear * - j4 j7 p4 p7 g4 g7 w1018692 l1018733 w1018748 l1018751 w1018754 l1018762; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018502 w1018503 l1018551 l1018552 w1018576 l1018674 w1018692 l1018733 w1018748 l1018751; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
    ·
      have l1018764 := L5 (0) (s 1 + q) (by clear * - hs1018750; omega) (by clear * - m5 hs1018750; omega)
      have l1018765 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs1018504; omega) (by clear * - hs1018750; omega)
      have A1018766 := loc2u (s 5 - q)
      have w1018767 := Wc (s 5 - q) (s 5) (by ring)
      have w1018768 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      have hs1018769 : s 5 - q = (s 1 + 0 * K) := by clear * - hs1018750; omega
      clear A1018766
      have l1018770 := L1 (0) (s 5 - q) (by clear * - hs1018750; omega) (by clear * - m1 hs1018750; omega)
      have l1018771 := L0 (0) (s 5 - q - 1) (by clear * - m4 hs1018504; omega) (by clear * - hs1018750; omega)
      have A1018772 := loc2t (s 4 + q)
      have w1018773 := Wc (s 4) (s 4 + q) (by ring)
      have w1018774 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1018775 : s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_15_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018772 (by clear * - hA m5 hs1018504 hs1018571 hs1018738 hs1018750; omega) (by clear * - m4 m5 hs1018571; omega); rcases hR with hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018675 w1018773 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018675 w1018773 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 l1018551 w1018576 l1018674 w1018773 hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 l1018551 w1018576 l1018674 w1018773 hR; omega)
      clear A1018772
      rcases hs1018775 with hs1018775 | hs1018775
      ·
        have l1018776 := L8 (0) (s 4 + q) (by clear * - hs1018775; omega) (by clear * - m8 hs1018775; omega)
        have l1018777 := L7 (0) (s 4 + q - 1) (by clear * - m1 m2 hs1018680 hs1018694 hs1018775; omega) (by clear * - hs1018775; omega)
        have A1018778 := loc2u (s 6 - q)
        have w1018779 := Wc (s 6 - q) (s 6) (by ring)
        have w1018780 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        have hs1018781 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) ∨ ((s 3 + 0 * K) < s 6 - q ∧ s 6 - q < (s 4 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018778 (by clear * - m5 hs1018750; omega) (by clear * - hA m0 m1 m2 hs1018504 hs1018564 hs1018687; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018779 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018779 hR; omega); (next => clear * - hB hs1018504 hs1018564 hs1018578 hs1018775 hR; omega); (next => clear * - hR; omega)
        clear A1018778
        rcases hs1018781 with hs1018781 | hs1018781
        ·
          have l1018782 := L1 (0) (s 6 - q) (by clear * - hs1018781; omega) (by clear * - hs1018781; omega)
          have l1018783 := L1 (0) (s 6 - q - 1) (by clear * - hs1018781; omega) (by clear * - hs1018781; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p4 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018674 l1018675 w1018773 w1018774 l1018776 l1018777; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018779 l1018782; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j3 p4 g3 w1018577 l1018675 w1018774 l1018777; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018773 l1018776; omega
          have e5 : v 5 = 1 := by clear * - j2 j5 p2 p3 p4 p5 g2 g5 w1018576 w1018577 l1018674 l1018675 w1018748 l1018764 w1018773 w1018774 l1018776 l1018777; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1018748 l1018764 w1018779 l1018782; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018733 w1018779 l1018782; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1018576 l1018674 w1018774 l1018777; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have l1018784 := L3 (0) (s 6 - q) (by clear * - hs1018781; omega) (by clear * - hs1018781; omega)
          have l1018785 := L3 (0) (s 6 - q - 1) (by clear * - hs1018781; omega) (by clear * - hs1018781; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p4 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018674 l1018675 w1018773 w1018774 l1018776 l1018777; omega
          have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018773 w1018774 l1018776 l1018777; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j3 p4 g3 w1018577 l1018675 w1018774 l1018777; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018773 l1018776; omega
          have e5 : v 5 = 1 := by clear * - j2 j5 p2 p3 p4 p5 g2 g5 w1018576 w1018577 l1018674 l1018675 w1018748 l1018764 w1018773 w1018774 l1018776 l1018777; omega
          have e6 : v 6 = -1 := by clear * - j2 j6 p2 p3 p4 p6 g2 g6 w1018577 l1018675 w1018748 l1018764 w1018774 l1018777 w1018779 l1018784; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1018774 l1018777 w1018779 l1018784; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1018576 l1018674 w1018774 l1018777; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have l1018786 := L8 (0) (s 4 + q) (by clear * - hs1018775; omega) (by clear * - hs1018775; omega)
        have l1018787 := L8 (0) (s 4 + q - 1) (by clear * - hs1018775; omega) (by clear * - hs1018775; omega)
        have A1018788 := loc2u (s 7 - q)
        have w1018789 := Wc (s 7 - q) (s 7) (by ring)
        have w1018790 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
        have hs1018791 : ((s 1 + 0 * K) < s 7 - q ∧ s 7 - q < (s 2 + 0 * K)) ∨ s 7 - q = (s 2 + 0 * K) ∨ ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018788 (by clear * - hq1 hs1018694; omega) (by clear * - m7 hs1018775; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w1018562 l1018565 w1018790 hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w1018562 l1018565 w1018790 hR; omega); (next => clear * - hR; omega)
        clear A1018788
        rcases hs1018791 with hs1018791 | hs1018791 | hs1018791
        ·
          have l1018792 := L1 (0) (s 7 - q) (by clear * - hs1018791; omega) (by clear * - hs1018791; omega)
          have l1018793 := L1 (0) (s 7 - q - 1) (by clear * - hs1018791; omega) (by clear * - hs1018791; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 l1018674 w1018773 l1018786; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018790 l1018793; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 p7 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018733 w1018790 l1018793; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018773 l1018786; omega
          have e5 : v 5 = 1 := by clear * - j0 j2 j3 j5 k3 p2 p3 p5 p7 g2 g5 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018748 l1018764 w1018773 l1018786 w1018790 l1018793; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w1018748 l1018764 w1018790 l1018793; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1018692 l1018733 w1018790 l1018793; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p7 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018733 w1018790 l1018793; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have l1018794 := L2 (0) (s 7 - q) (by clear * - hs1018791; omega) (by clear * - m2 hs1018791; omega)
          have l1018795 := L1 (0) (s 7 - q - 1) (by clear * - hq1 hs1018694; omega) (by clear * - hs1018791; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 l1018674 w1018773 l1018786; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018790 l1018795; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 p7 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018733 w1018790 l1018795; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018773 l1018786; omega
          have e5 : v 5 = 1 := by clear * - j0 j2 j3 j5 k3 p2 p3 p5 p7 g2 g5 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018748 l1018764 w1018773 l1018786 w1018790 l1018795; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w1018748 l1018764 w1018790 l1018795; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1018692 l1018733 w1018790 l1018795; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p7 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018733 w1018790 l1018795; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have l1018796 := L3 (0) (s 7 - q) (by clear * - hs1018791; omega) (by clear * - hs1018791; omega)
          have l1018797 := L3 (0) (s 7 - q - 1) (by clear * - hs1018791; omega) (by clear * - hs1018791; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018674 l1018675 w1018773 l1018786 w1018789 l1018796; omega
          have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018773 l1018786 w1018789 l1018796; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018577 l1018675 w1018789 l1018796; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018773 l1018786; omega
          have e5 : v 5 = 1 := by clear * - j2 j5 p2 p3 p5 g2 g5 w1018576 w1018577 l1018674 l1018675 w1018748 l1018764 w1018773 l1018786 w1018789 l1018796; omega
          have e6 : v 6 = -1 := by clear * - j2 j6 p2 p3 p6 p7 g2 g6 w1018577 l1018675 w1018748 l1018764 w1018789 w1018790 l1018796 l1018797; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w1018789 w1018790 l1018796 l1018797; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018674 w1018789 l1018796; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
    ·
      have l1018798 := L6 (0) (s 1 + q) (by clear * - hs1018750; omega) (by clear * - hs1018750; omega)
      have l1018799 := L6 (0) (s 1 + q - 1) (by clear * - hs1018750; omega) (by clear * - hs1018750; omega)
      have A1018800 := loc2t (s 3 + q)
      have w1018801 := Wc (s 3) (s 3 + q) (by ring)
      have w1018802 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1018803 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018800 (by clear * - m1 m2 hs1018750; omega) (by clear * - hq1 hs1018680; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018565 w1018802 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018565 w1018802 hR; omega); (next => clear * - hR; omega)
      clear A1018800
      have l1018804 := L7 (0) (s 3 + q) (by clear * - hs1018803; omega) (by clear * - hs1018803; omega)
      have l1018805 := L7 (0) (s 3 + q - 1) (by clear * - hs1018803; omega) (by clear * - hs1018803; omega)
      have A1018806 := loc2t (s 4 + q)
      have w1018807 := Wc (s 4) (s 4 + q) (by ring)
      have w1018808 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1018809 : s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018806 (by clear * - hs1018687 hs1018803; omega) (by clear * - m4 m5 hs1018571; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018675 w1018807 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 j9 p1 p2 p3 p9 g1 g2 g9 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018801 l1018804 w1018807 hR; omega); (next => clear * - j1 j2 j9 p1 p2 p3 p9 g1 g2 g9 w1018502 l1018551 w1018576 w1018577 l1018674 l1018675 w1018801 l1018804 w1018807 hR; omega)
      clear A1018806
      rcases hs1018809 with hs1018809 | hs1018809
      ·
        have l1018810 := L8 (0) (s 4 + q) (by clear * - hs1018809; omega) (by clear * - m8 hs1018809; omega)
        have l1018811 := L7 (0) (s 4 + q - 1) (by clear * - hs1018687 hs1018803; omega) (by clear * - hs1018809; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018576 l1018674 w1018807 l1018810; omega) with h1018812 | h1018812
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018674 l1018675 w1018801 l1018804 h1018812; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018748 l1018798; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018733 w1018748 l1018798; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018807 l1018810; omega
          have e5 : v 5 = 1 := by clear * - h1018812; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 g1 g6 w1018502 l1018551 w1018748 l1018798 h1018812; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018733 w1018748 l1018798; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018733 w1018748 l1018798; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018674 l1018675 w1018801 l1018804 w1018807 l1018810 h1018812; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018748 l1018798; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018733 w1018748 l1018798; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018807 l1018810; omega
          have e5 : v 5 = 2 := by clear * - h1018812; omega
          have e6 : v 6 = -2 := by clear * - j1 j2 j5 j6 p1 p2 p3 p5 p6 g1 g2 w1018502 l1018551 w1018562 l1018565 w1018576 w1018577 l1018674 l1018675 w1018748 l1018798 w1018801 l1018804 w1018807 l1018810 h1018812; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018733 w1018748 l1018798; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018733 w1018748 l1018798; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
      ·
        have l1018813 := L8 (0) (s 4 + q) (by clear * - hs1018809; omega) (by clear * - hs1018809; omega)
        have l1018814 := L8 (0) (s 4 + q - 1) (by clear * - hs1018809; omega) (by clear * - hs1018809; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018576 l1018674 w1018807 l1018813; omega) with h1018815 | h1018815
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018674 l1018675 w1018801 l1018804 h1018815; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018748 l1018798; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018733 w1018748 l1018798; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018807 l1018813; omega
          have e5 : v 5 = 1 := by clear * - h1018815; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 g1 g6 w1018502 l1018551 w1018748 l1018798 h1018815; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018733 w1018748 l1018798; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018733 w1018748 l1018798; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 p1 p2 p3 p5 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018563 l1018566 w1018576 w1018577 l1018674 l1018675 w1018801 l1018804 w1018807 l1018813 h1018815; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018748 l1018798; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p3 g2 w1018577 l1018675 w1018692 l1018733; omega
          have e3 : v 3 = -1 := by clear * - j0 j3 k3 g3 w1018503 l1018552 w1018562 l1018565 w1018577 l1018675 w1018692 l1018733 w1018748 l1018798; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018576 l1018674 w1018807 l1018813; omega
          have e5 : v 5 = 2 := by clear * - h1018815; omega
          have e6 : v 6 = -2 := by clear * - j1 j2 j5 j6 p1 p2 p3 p5 p6 g1 g2 w1018502 l1018551 w1018562 l1018565 w1018576 w1018577 l1018674 l1018675 w1018748 l1018798 w1018801 l1018804 w1018807 l1018813 h1018815; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018692 l1018733 w1018748 l1018798; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 g8 w1018503 l1018552 w1018562 l1018565 w1018576 l1018674 w1018692 l1018733 w1018748 l1018798; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018576 l1018674; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17

theorem sub1018683 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    (hs1018557 : s 4 - q = (s 0 + 0 * K))
    (hs1018564 : s 0 - q = (s 6 - 1 * K))
    (hs1018571 : s 6 + q = (s 0 + 1 * K))
    (hs1018578 : s 3 - q = (s 8 - 1 * K))
    (hs1018680 : s 8 + q = (s 3 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018562 := Wc (s 0 - q) (s 0) (by ring)
  have w1018563 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1018565 := L6 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m6 hs1018564; omega)
  have l1018566 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018569 := Wc (s 6) (s 6 + q) (by ring)
  have w1018570 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1018572 := L0 (1) (s 6 + q) (by clear * - hs1018564; omega) (by clear * - m0 hs1018564; omega)
  have l1018573 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018576 := Wc (s 3 - q) (s 3) (by ring)
  have w1018577 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1018674 := L8 (-1) (s 3 - q) (by clear * - hs1018578; omega) (by clear * - m8 hs1018578; omega)
  have l1018675 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs1018578; omega) (by clear * - hs1018578; omega)
  have w1018678 := Wc (s 8) (s 8 + q) (by ring)
  have w1018679 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l1018681 := L3 (1) (s 8 + q) (by clear * - hs1018578; omega) (by clear * - m3 hs1018578; omega)
  have l1018682 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs1018578; omega) (by clear * - hs1018578; omega)
  have A1018684 := loc2t (s 9 + q)
  have w1018685 := Wc (s 9) (s 9 + q) (by ring)
  have w1018686 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs1018687 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m8 m9 hlast hs1018504 hs1018578; omega
  clear A1018684
  have l1018688 := L3 (1) (s 9 + q) (by clear * - hs1018687; omega) (by clear * - hs1018687; omega)
  have l1018689 := L3 (1) (s 9 + q - 1) (by clear * - hs1018687; omega) (by clear * - hs1018687; omega)
  exact sub1018690 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504 hs1018557 hs1018564 hs1018571 hs1018578 hs1018680 hs1018687

theorem sub1018676 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    (hs1018557 : s 4 - q = (s 0 + 0 * K))
    (hs1018564 : s 0 - q = (s 6 - 1 * K))
    (hs1018571 : s 6 + q = (s 0 + 1 * K))
    (hs1018578 : s 3 - q = (s 8 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018562 := Wc (s 0 - q) (s 0) (by ring)
  have w1018563 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1018565 := L6 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m6 hs1018564; omega)
  have l1018566 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018569 := Wc (s 6) (s 6 + q) (by ring)
  have w1018570 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1018572 := L0 (1) (s 6 + q) (by clear * - hs1018564; omega) (by clear * - m0 hs1018564; omega)
  have l1018573 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018576 := Wc (s 3 - q) (s 3) (by ring)
  have w1018577 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1018674 := L8 (-1) (s 3 - q) (by clear * - hs1018578; omega) (by clear * - m8 hs1018578; omega)
  have l1018675 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs1018578; omega) (by clear * - hs1018578; omega)
  have A1018677 := loc2t (s 8 + q)
  have w1018678 := Wc (s 8) (s 8 + q) (by ring)
  have w1018679 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1018680 : s 8 + q = (s 3 + 1 * K) := by clear * - hs1018578; omega
  clear A1018677
  have l1018681 := L3 (1) (s 8 + q) (by clear * - hs1018578; omega) (by clear * - m3 hs1018578; omega)
  have l1018682 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs1018578; omega) (by clear * - hs1018578; omega)
  exact sub1018683 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504 hs1018557 hs1018564 hs1018571 hs1018578 hs1018680

theorem sub1018818 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    (hs1018557 : s 4 - q = (s 0 + 0 * K))
    (hs1018564 : s 0 - q = (s 6 - 1 * K))
    (hs1018571 : s 6 + q = (s 0 + 1 * K))
    (hs1018578 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018562 := Wc (s 0 - q) (s 0) (by ring)
  have w1018563 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1018565 := L6 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m6 hs1018564; omega)
  have l1018566 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018569 := Wc (s 6) (s 6 + q) (by ring)
  have w1018570 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1018572 := L0 (1) (s 6 + q) (by clear * - hs1018564; omega) (by clear * - m0 hs1018564; omega)
  have l1018573 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018576 := Wc (s 3 - q) (s 3) (by ring)
  have w1018577 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have l1018816 := L9 (-1) (s 3 - q) (by clear * - hs1018578; omega) (by clear * - hs1018578; omega)
  have l1018817 := L9 (-1) (s 3 - q - 1) (by clear * - hs1018578; omega) (by clear * - hs1018578; omega)
  have A1018819 := loc2t (s 8 + q)
  have w1018820 := Wc (s 8) (s 8 + q) (by ring)
  have w1018821 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs1018822 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018819 (by clear * - m6 m7 hs1018571; omega) (by clear * - m8 hs1018578; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j8 p1 g1 g8 w1018820 w1018821 hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j8 p2 g2 g8 w1018820 w1018821 hR; omega); (next => clear * - j3 j9 p3 p9 p0 g3 g9 w1018503 l1018552 w1018820 hR; omega)
  clear A1018819
  rcases hs1018822 with hs1018822 | hs1018822
  ·
    have l1018823 := L0 (1) (s 8 + q) (by clear * - hs1018822; omega) (by clear * - hs1018822; omega)
    have l1018824 := L0 (1) (s 8 + q - 1) (by clear * - hs1018822; omega) (by clear * - hs1018822; omega)
    have A1018825 := loc2t (s 7 + q)
    have w1018826 := Wc (s 7) (s 7 + q) (by ring)
    have w1018827 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1018828 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m6 m7 hs1018564 hs1018822; omega
    clear A1018825
    have l1018829 := L0 (1) (s 7 + q) (by clear * - hs1018828; omega) (by clear * - hs1018828; omega)
    have l1018830 := L0 (1) (s 7 + q - 1) (by clear * - hs1018828; omega) (by clear * - hs1018828; omega)
    have A1018831 := loc2t (s 9 + q)
    have w1018832 := Wc (s 9) (s 9 + q) (by ring)
    have w1018833 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1018834 : s 9 + q = (s 1 + 1 * K) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018831 (by clear * - m7 m8 hs1018828; omega) (by clear * - hs1018578; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018577 l1018817 w1018832 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w1018821 l1018824 w1018833 hR; omega); (next => clear * - j1 j8 p1 p9 g1 g8 w1018821 l1018824 w1018833 hR; omega); (next => clear * - j1 j2 p1 p2 p9 g1 g2 w1018820 l1018823 w1018833 hR; omega)
    clear A1018831
    have l1018835 := L1 (1) (s 9 + q) (by clear * - hs1018834; omega) (by clear * - m1 hs1018834; omega)
    have l1018836 := L0 (1) (s 9 + q - 1) (by clear * - hs1018822 hs1018834; omega) (by clear * - hs1018834; omega)
    have A1018837 := loc2u (s 1 - q)
    have w1018838 := Wc (s 1 - q) (s 1) (by ring)
    have w1018839 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1018840 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1018834; omega
    clear A1018837
    have l1018841 := L9 (-1) (s 1 - q) (by clear * - hs1018834; omega) (by clear * - m1 m2 hs1018578; omega)
    have l1018842 := L8 (-1) (s 1 - q - 1) (by clear * - hs1018822; omega) (by clear * - hs1018834; omega)
    have A1018843 := loc2u (s 2 - q)
    have w1018844 := Wc (s 2 - q) (s 2) (by ring)
    have w1018845 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1018846 : ((s 9 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 hs1018578 hs1018834; omega
    clear A1018843
    have l1018847 := L9 (-1) (s 2 - q) (by clear * - hs1018846; omega) (by clear * - hs1018846; omega)
    have l1018848 := L9 (-1) (s 2 - q - 1) (by clear * - hs1018846; omega) (by clear * - hs1018846; omega)
    have A1018849 := loc2u (s 6 - q)
    have w1018850 := Wc (s 6 - q) (s 6) (by ring)
    have w1018851 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018849 (by clear * - hq1 hs1018564; omega) (by clear * - hA m1 m2 m3 hs1018504 hs1018564 hs1018822; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 p0 g1 g2 w1018563 l1018566 w1018577 l1018817 w1018851 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 p0 g1 g2 w1018563 l1018566 w1018577 l1018817 w1018851 hR; omega); (next => clear * - j1 j7 p1 p7 p8 g1 g7 w1018821 l1018824 w1018850 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018850 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018850 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 p8 p0 g1 g2 g7 w1018503 l1018552 w1018577 l1018817 w1018821 l1018824 w1018850 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 p8 p0 g1 g2 g7 w1018503 l1018552 w1018577 l1018817 w1018821 l1018824 w1018850 hR; omega))
  ·
    have l1018852 := L1 (1) (s 8 + q) (by clear * - hs1018822; omega) (by clear * - hs1018822; omega)
    have l1018853 := L1 (1) (s 8 + q - 1) (by clear * - hs1018822; omega) (by clear * - hs1018822; omega)
    have A1018854 := loc2t (s 4 + q)
    have w1018855 := Wc (s 4) (s 4 + q) (by ring)
    have w1018856 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1018857 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018854 (by clear * - hA m6 m7 m8 hs1018504 hs1018571 hs1018578; omega) (by clear * - m4 m5 hs1018571; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p4 p7 p0 g1 g2 g7 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018855 w1018856 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w1018502 l1018551 w1018820 l1018852 w1018855 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018817 w1018855 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018817 w1018855 hR; omega)
    clear A1018854
    rcases hs1018857 with hs1018857 | hs1018857 | hs1018857
    ·
      have l1018858 := L6 (0) (s 4 + q) (by clear * - hs1018857; omega) (by clear * - hs1018857; omega)
      have l1018859 := L6 (0) (s 4 + q - 1) (by clear * - hs1018857; omega) (by clear * - hs1018857; omega)
      rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p4 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018855 w1018856 l1018858 l1018859; omega) with h1018860 | h1018860
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018503 l1018552 w1018562 l1018565 w1018577 l1018817 w1018856 l1018859; omega
        have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018503 l1018552 w1018562 l1018565 w1018577 l1018817 w1018856 l1018859; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018503 l1018552 w1018562 l1018565 w1018577 l1018817 w1018856 l1018859; omega
        have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1018855 w1018856 l1018858 l1018859; omega
        have e5 : v 5 = 1 := by clear * - h1018860; omega
        have e6 : v 6 = -1 := by clear * - j0 j5 j6 k6 p4 p5 p6 g6 w1018502 w1018503 l1018551 l1018552 w1018856 l1018859 h1018860; omega
        have e7 : v 7 = 1 := by clear * - j2 j7 p2 p3 p4 p7 p8 p0 g2 g7 w1018503 l1018552 w1018577 l1018817 w1018821 l1018853 w1018856 l1018859; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
        have e9 : v 9 = 1 := by clear * - j1 j9 p1 p4 p9 p0 g1 g9 w1018503 l1018552 w1018562 l1018565 w1018820 l1018852 w1018856 l1018859; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018503 l1018552 w1018562 l1018565 w1018577 l1018817 w1018856 l1018859; omega
        have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018503 l1018552 w1018562 l1018565 w1018577 l1018817 w1018856 l1018859; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018503 l1018552 w1018562 l1018565 w1018577 l1018817 w1018856 l1018859; omega
        have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1018855 w1018856 l1018858 l1018859; omega
        have e5 : v 5 = 2 := by clear * - h1018860; omega
        have e6 : v 6 = -2 := by clear * - j0 j5 j6 k6 p4 p5 p6 w1018502 w1018503 l1018551 l1018552 w1018855 w1018856 l1018858 l1018859 h1018860; omega
        have e7 : v 7 = 1 := by clear * - j2 j7 p2 p3 p4 p7 p8 p0 g2 g7 w1018503 l1018552 w1018577 l1018817 w1018821 l1018853 w1018856 l1018859; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
        have e9 : v 9 = 1 := by clear * - j1 j9 p1 p4 p9 p0 g1 g9 w1018503 l1018552 w1018562 l1018565 w1018820 l1018852 w1018856 l1018859; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
    ·
      have l1018861 := L8 (0) (s 4 + q) (by clear * - hs1018857; omega) (by clear * - m8 hs1018857; omega)
      have l1018862 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1018857; omega) (by clear * - hs1018857; omega)
      have A1018863 := loc2t (s 2 + q)
      have w1018864 := Wc (s 2) (s 2 + q) (by ring)
      have w1018865 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1018866 : s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_13_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018863 (by clear * - hA hs1018504 hs1018564 hs1018822 hs1018857; omega) (by clear * - m2 m3 hs1018857; omega); rcases hR with hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018864 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018864 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1018863
      rcases hs1018866 with hs1018866 | hs1018866
      ·
        have l1018867 := L7 (0) (s 2 + q) (by clear * - hs1018866; omega) (by clear * - m2 m3 hs1018857; omega)
        have l1018868 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1018866; omega) (by clear * - hs1018866; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j3 j5 p3 p5 p8 g3 g5 w1018503 l1018552 w1018563 l1018566 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018867; omega) with h1018869 | h1018869
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p8 p0 g1 g2 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018867; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018861; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w1018821 l1018853 w1018864 l1018867; omega
          have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
          have e4 : v 4 = -1 := by clear * - j3 j4 p3 p4 p8 g3 g4 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018867; omega
          have e5 : v 5 = 1 := by clear * - h1018869; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p2 p5 p6 g1 g6 w1018502 l1018551 w1018865 l1018868 h1018869; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 p8 g7 w1018821 l1018853 w1018865 l1018868; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
          have e9 : v 9 = 1 := by clear * - j3 j9 p3 p8 p9 p0 g3 g9 w1018503 l1018552 w1018820 w1018821 l1018852 l1018853 w1018864 l1018867; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p8 p0 g1 g2 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018867; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018861; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w1018821 l1018853 w1018864 l1018867; omega
          have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
          have e4 : v 4 = -1 := by clear * - j3 j4 p3 p4 p8 g3 g4 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018867; omega
          have e5 : v 5 = 2 := by clear * - h1018869; omega
          have e6 : v 6 = -2 := by clear * - j1 j5 j6 p1 p2 p5 p6 g1 w1018502 l1018551 w1018562 l1018565 w1018820 l1018852 w1018855 l1018861 w1018865 l1018868 h1018869; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 p8 g7 w1018821 l1018853 w1018865 l1018868; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
          have e9 : v 9 = 1 := by clear * - j3 j9 p3 p8 p9 p0 g3 g9 w1018503 l1018552 w1018820 w1018821 l1018852 l1018853 w1018864 l1018867; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
      ·
        have l1018870 := L7 (0) (s 2 + q) (by clear * - hs1018866; omega) (by clear * - hs1018866; omega)
        have l1018871 := L7 (0) (s 2 + q - 1) (by clear * - hs1018866; omega) (by clear * - hs1018866; omega)
        have A1018872 := loc2t (s 3 + q)
        have w1018873 := Wc (s 3) (s 3 + q) (by ring)
        have w1018874 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs1018875 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m2 m3 hs1018857 hs1018866; omega
        clear A1018872
        have l1018876 := L7 (0) (s 3 + q) (by clear * - hs1018875; omega) (by clear * - hs1018875; omega)
        have l1018877 := L7 (0) (s 3 + q - 1) (by clear * - hs1018875; omega) (by clear * - hs1018875; omega)
        have A1018878 := loc2t (s 7 + q)
        have w1018879 := Wc (s 7) (s 7 + q) (by ring)
        have w1018880 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs1018881 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018878 (by clear * - m6 hs1018571; omega) (by clear * - m8 hs1018578 hs1018866 hs1018875; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1018864 l1018870 w1018879 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1018878
        rcases hs1018881 with hs1018881 | hs1018881
        ·
          have l1018882 := L1 (1) (s 7 + q) (by clear * - hs1018881; omega) (by clear * - m8 hs1018578 hs1018866 hs1018875; omega)
          have l1018883 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1018564; omega) (by clear * - hs1018881; omega)
          have A1018884 := loc2u (s 1 - q)
          have w1018885 := Wc (s 1 - q) (s 1) (by ring)
          have w1018886 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          have hs1018887 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1018881; omega
          clear A1018884
          have l1018888 := L7 (-1) (s 1 - q) (by clear * - hs1018881; omega) (by clear * - hs1018822; omega)
          have l1018889 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1018881; omega) (by clear * - hs1018887; omega)
          have A1018890 := loc2u (s 6 - q)
          have w1018891 := Wc (s 6 - q) (s 6) (by ring)
          have w1018892 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
          have hs1018893 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018890 (by clear * - m8 hs1018571 hs1018578 hs1018875; omega) (by clear * - m6 hs1018866; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 p0 g1 g2 w1018563 l1018566 w1018577 l1018817 w1018892 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 p0 g1 g2 w1018563 l1018566 w1018577 l1018817 w1018892 hR; omega); (next => clear * - hR; omega)
          clear A1018890
          have l1018894 := L1 (0) (s 6 - q) (by clear * - hs1018893; omega) (by clear * - hs1018893; omega)
          have l1018895 := L1 (0) (s 6 - q - 1) (by clear * - hs1018893; omega) (by clear * - hs1018893; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 p1 p2 p3 p6 p0 g1 g2 w1018502 l1018551 w1018563 l1018566 w1018577 l1018817 w1018820 l1018852 w1018855 l1018861 w1018892 l1018895; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018861; omega
          have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w1018821 l1018853 w1018864 l1018870; omega
          have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
          have e4 : v 4 = -1 := by clear * - j3 j4 p4 p6 p0 g3 g4 w1018563 l1018566 w1018577 l1018817 w1018820 l1018852 w1018855 l1018861 w1018892 l1018895; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1018820 l1018852 w1018855 l1018861 w1018892 l1018895; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1018891 w1018892 l1018894 l1018895; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1018821 l1018853 w1018891 l1018894; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1018563 l1018566 w1018820 l1018852 w1018892 l1018895; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have l1018896 := L1 (1) (s 7 + q) (by clear * - hs1018881; omega) (by clear * - hs1018881; omega)
          have l1018897 := L1 (1) (s 7 + q - 1) (by clear * - hs1018881; omega) (by clear * - hs1018881; omega)
          rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j3 j5 p3 p5 p8 g3 g5 w1018503 l1018552 w1018563 l1018566 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018870; omega) with h1018898 | h1018898
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p8 p0 g1 g2 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018870; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018861; omega
            have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w1018821 l1018853 w1018864 l1018870; omega
            have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
            have e4 : v 4 = -1 := by clear * - j3 j4 p3 p4 p8 g3 g4 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018870; omega
            have e5 : v 5 = 1 := by clear * - h1018898; omega
            have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 p7 g1 g6 w1018502 l1018551 w1018880 l1018897 h1018898; omega
            have e7 : v 7 = 1 := by clear * - j7 p8 g7 w1018821 l1018853 w1018880 l1018897; omega
            have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
            have e9 : v 9 = 1 := by clear * - j3 j9 p3 p8 p9 p0 g3 g9 w1018503 l1018552 w1018820 w1018821 l1018852 l1018853 w1018864 l1018870; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p8 p0 g1 g2 g3 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018870; omega
            have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018861; omega
            have e2 : v 2 = 1 := by clear * - j2 p2 p8 g2 w1018821 l1018853 w1018864 l1018870; omega
            have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
            have e4 : v 4 = -1 := by clear * - j3 j4 p3 p4 p8 g3 g4 w1018820 w1018821 l1018852 l1018853 w1018855 l1018861 w1018864 l1018870; omega
            have e5 : v 5 = 2 := by clear * - h1018898; omega
            have e6 : v 6 = -2 := by clear * - j1 j5 j6 p1 p5 p6 p7 g1 w1018502 l1018551 w1018562 l1018565 w1018820 l1018852 w1018855 l1018861 w1018880 l1018897 h1018898; omega
            have e7 : v 7 = 1 := by clear * - j7 p8 g7 w1018821 l1018853 w1018880 l1018897; omega
            have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
            have e9 : v 9 = 1 := by clear * - j3 j9 p3 p8 p9 p0 g3 g9 w1018503 l1018552 w1018820 w1018821 l1018852 l1018853 w1018864 l1018870; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
    ·
      have l1018899 := L8 (0) (s 4 + q) (by clear * - hs1018857; omega) (by clear * - hs1018857; omega)
      have l1018900 := L8 (0) (s 4 + q - 1) (by clear * - hs1018857; omega) (by clear * - hs1018857; omega)
      have A1018901 := loc2t (s 7 + q)
      have w1018902 := Wc (s 7) (s 7 + q) (by ring)
      have w1018903 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1018904 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018901 (by clear * - m6 hs1018571; omega) (by clear * - m7 hs1018822; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j8 p1 p8 g1 g8 w1018820 l1018852 w1018902 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
      clear A1018901
      rcases hs1018904 with hs1018904 | hs1018904
      ·
        have l1018905 := L1 (1) (s 7 + q) (by clear * - hs1018904; omega) (by clear * - m7 hs1018822; omega)
        have l1018906 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1018571; omega) (by clear * - hs1018904; omega)
        have A1018907 := loc2u (s 1 - q)
        have w1018908 := Wc (s 1 - q) (s 1) (by ring)
        have w1018909 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs1018910 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1018904; omega
        clear A1018907
        have l1018911 := L7 (-1) (s 1 - q) (by clear * - hs1018910; omega) (by clear * - hs1018822; omega)
        have l1018912 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1018904; omega) (by clear * - hs1018910; omega)
        have A1018913 := loc2u (s 6 - q)
        have w1018914 := Wc (s 6 - q) (s 6) (by ring)
        have w1018915 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        have hs1018916 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) := by have hR := rU_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018913 (by clear * - m3 hs1018571 hs1018578 hs1018857; omega) (by clear * - hA hs1018504 hs1018571 hs1018578 hs1018857; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 p0 g1 g2 w1018563 l1018566 w1018577 l1018817 w1018915 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 p0 g1 g2 w1018563 l1018566 w1018577 l1018817 w1018915 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018914 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018914 hR; omega)
        clear A1018913
        have l1018917 := L1 (0) (s 6 - q) (by clear * - hs1018916; omega) (by clear * - hs1018916; omega)
        have l1018918 := L1 (0) (s 6 - q - 1) (by clear * - hs1018916; omega) (by clear * - hs1018916; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018855 w1018856 l1018899 l1018900; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018899; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018855 w1018856 l1018899 l1018900; omega
        have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1018855 w1018856 l1018899 l1018900; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1018820 l1018852 w1018855 l1018899 w1018915 l1018918; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1018914 w1018915 l1018917 l1018918; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w1018821 l1018853 w1018914 l1018917; omega
        have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1018503 l1018552 w1018856 l1018900; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have l1018919 := L1 (1) (s 7 + q) (by clear * - hs1018904; omega) (by clear * - hs1018904; omega)
        have l1018920 := L1 (1) (s 7 + q - 1) (by clear * - hs1018904; omega) (by clear * - hs1018904; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p4 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018855 w1018856 l1018899 l1018900; omega) with h1018921 | h1018921
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018855 w1018856 l1018899 l1018900; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018899; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018855 w1018856 l1018899 l1018900; omega
          have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1018855 w1018856 l1018899 l1018900; omega
          have e5 : v 5 = 1 := by clear * - h1018921; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 p7 g1 g6 w1018502 l1018551 w1018903 l1018920 h1018921; omega
          have e7 : v 7 = 1 := by clear * - j7 p8 g7 w1018821 l1018853 w1018903 l1018920; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1018503 l1018552 w1018856 l1018900; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018855 w1018856 l1018899 l1018900; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018502 l1018551 w1018820 l1018852 w1018855 l1018899; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 p0 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018577 l1018817 w1018855 w1018856 l1018899 l1018900; omega
          have e3 : v 3 = -1 := by clear * - j3 p0 g3 w1018503 l1018552 w1018577 l1018817; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1018855 w1018856 l1018899 l1018900; omega
          have e5 : v 5 = 2 := by clear * - h1018921; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j5 j6 k6 p1 p4 p5 p6 g1 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018820 l1018852 w1018855 w1018856 l1018899 l1018900 h1018921; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 p8 g7 w1018502 w1018503 l1018551 l1018552 w1018820 w1018821 l1018852 l1018853 w1018855 w1018856 l1018899 l1018900 h1018921; omega
          have e8 : v 8 = -1 := by clear * - j8 g8 w1018820 w1018821 l1018852 l1018853; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1018503 l1018552 w1018856 l1018900; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17

theorem sub1018574 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    (hs1018557 : s 4 - q = (s 0 + 0 * K))
    (hs1018564 : s 0 - q = (s 6 - 1 * K))
    (hs1018571 : s 6 + q = (s 0 + 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018562 := Wc (s 0 - q) (s 0) (by ring)
  have w1018563 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1018565 := L6 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m6 hs1018564; omega)
  have l1018566 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1018564; omega) (by clear * - hs1018564; omega)
  have w1018569 := Wc (s 6) (s 6 + q) (by ring)
  have w1018570 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l1018572 := L0 (1) (s 6 + q) (by clear * - hs1018564; omega) (by clear * - m0 hs1018564; omega)
  have l1018573 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1018564; omega) (by clear * - hs1018564; omega)
  have A1018575 := loc2u (s 3 - q)
  have w1018576 := Wc (s 3 - q) (s 3) (by ring)
  have w1018577 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs1018578 : ((s 7 - 1 * K) < s 3 - q ∧ s 3 - q < (s 8 - 1 * K)) ∨ s 3 - q = (s 8 - 1 * K) ∨ ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018575 (by clear * - m0 m1 m2 hs1018564; omega) (by clear * - m3 hs1018504; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018565 w1018577 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018565 w1018577 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j9 p9 p0 g3 g9 w1018503 l1018552 w1018577 hR; omega); (next => clear * - j3 j9 p9 p0 g3 g9 w1018503 l1018552 w1018577 hR; omega); (next => clear * - hR; omega)
  clear A1018575
  rcases hs1018578 with hs1018578 | hs1018578 | hs1018578
  ·
    have l1018579 := L7 (-1) (s 3 - q) (by clear * - hs1018578; omega) (by clear * - hs1018578; omega)
    have l1018580 := L7 (-1) (s 3 - q - 1) (by clear * - hs1018578; omega) (by clear * - hs1018578; omega)
    have A1018581 := loc2t (s 8 + q)
    have w1018582 := Wc (s 8) (s 8 + q) (by ring)
    have w1018583 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1018584 : ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by clear * - m8 m9 hlast hs1018504 hs1018578; omega
    clear A1018581
    have l1018585 := L3 (1) (s 8 + q) (by clear * - hs1018578; omega) (by clear * - hs1018584; omega)
    have l1018586 := L3 (1) (s 8 + q - 1) (by clear * - hs1018578; omega) (by clear * - hs1018584; omega)
    have A1018587 := loc2t (s 9 + q)
    have w1018588 := Wc (s 9) (s 9 + q) (by ring)
    have w1018589 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1018590 : ((s 3 + 1 * K) < s 9 + q ∧ s 9 + q < (s 4 + 1 * K)) := by clear * - m8 m9 hlast hs1018504 hs1018578; omega
    clear A1018587
    have l1018591 := L3 (1) (s 9 + q) (by clear * - hs1018590; omega) (by clear * - hs1018590; omega)
    have l1018592 := L3 (1) (s 9 + q - 1) (by clear * - hs1018590; omega) (by clear * - hs1018590; omega)
    have A1018593 := loc2t (s 4 + q)
    have w1018594 := Wc (s 4) (s 4 + q) (by ring)
    have w1018595 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1018596 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018593 (by clear * - hA m0 m1 m2 hs1018504 hs1018564 hs1018590; omega) (by clear * - m4 m5 hs1018564; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018580 w1018594 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018577 l1018580 w1018594 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 j9 p1 p2 p3 p9 g1 g2 g9 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 hR; omega); (next => clear * - j1 j2 j9 p1 p2 p3 p9 g1 g2 g9 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 hR; omega)
    clear A1018593
    rcases hs1018596 with hs1018596 | hs1018596 | hs1018596
    ·
      have l1018597 := L6 (0) (s 4 + q) (by clear * - hs1018596; omega) (by clear * - hs1018596; omega)
      have l1018598 := L6 (0) (s 4 + q - 1) (by clear * - hs1018596; omega) (by clear * - hs1018596; omega)
      rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p4 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018594 w1018595 l1018597 l1018598; omega) with h1018599 | h1018599
      ·
        have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 h1018599; omega
        have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018595 l1018598; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018595 l1018598; omega
        have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1018594 w1018595 l1018597 l1018598; omega
        have e5 : v 5 = 1 := by clear * - h1018599; omega
        have e6 : v 6 = -1 := by clear * - j0 j5 j6 k6 p4 p5 p6 g6 w1018502 w1018503 l1018551 l1018552 w1018595 l1018598 h1018599; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1018576 l1018579 w1018595 l1018598; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have e0 : v 0 = -2 := by clear * - j0 j5 j6 k6 p4 p5 p6 w1018503 l1018552 w1018562 l1018565 w1018594 w1018595 l1018597 l1018598 h1018599; omega
        have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018595 l1018598; omega
        have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018595 l1018598; omega
        have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1018594 w1018595 l1018597 l1018598; omega
        have e5 : v 5 = 2 := by clear * - h1018599; omega
        have e6 : v 6 = -2 := by clear * - j0 j5 j6 k6 p4 p5 p6 w1018502 w1018503 l1018551 l1018552 w1018594 w1018595 l1018597 l1018598 h1018599; omega
        have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1018576 l1018579 w1018595 l1018598; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
        have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
    ·
      have l1018600 := L8 (0) (s 4 + q) (by clear * - hs1018596; omega) (by clear * - m8 hs1018596; omega)
      have l1018601 := L7 (0) (s 4 + q - 1) (by clear * - hs1018578 hs1018596; omega) (by clear * - hs1018596; omega)
      have A1018602 := loc2t (s 7 + q)
      have w1018603 := Wc (s 7) (s 7 + q) (by ring)
      have w1018604 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1018605 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018602 (by clear * - m6 hs1018564; omega) (by clear * - hs1018578; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018577 l1018580 w1018603 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w1018562 l1018565 w1018604 hR; omega)
      clear A1018602
      rcases hs1018605 with hs1018605 | hs1018605 | hs1018605
      ·
        have l1018606 := L1 (1) (s 7 + q) (by clear * - hs1018605; omega) (by clear * - m1 hs1018605; omega)
        have l1018607 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1018571; omega) (by clear * - hs1018605; omega)
        have A1018608 := loc2u (s 1 - q)
        have w1018609 := Wc (s 1 - q) (s 1) (by ring)
        have w1018610 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs1018611 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1018605; omega
        clear A1018608
        have l1018612 := L7 (-1) (s 1 - q) (by clear * - hs1018611; omega) (by clear * - m1 m2 hs1018578; omega)
        have l1018613 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs1018611; omega) (by clear * - hs1018605; omega)
        have A1018614 := loc2u (s 2 - q)
        have w1018615 := Wc (s 2 - q) (s 2) (by ring)
        have w1018616 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        have hs1018617 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - m1 m2 hs1018578 hs1018611; omega
        clear A1018614
        have l1018618 := L7 (-1) (s 2 - q) (by clear * - hs1018617; omega) (by clear * - hs1018617; omega)
        have l1018619 := L7 (-1) (s 2 - q - 1) (by clear * - hs1018617; omega) (by clear * - hs1018617; omega)
        have A1018620 := loc2u (s 6 - q)
        have w1018621 := Wc (s 6 - q) (s 6) (by ring)
        have w1018622 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        have hs1018623 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) ∨ s 6 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 6 - q ∧ s 6 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018620 (by clear * - m4 m5 hs1018504; omega) (by clear * - m6 hs1018578 hs1018596; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 j5 p1 p2 p3 p5 p6 g1 g2 g5 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 w1018622 hR; omega); (next => clear * - j1 j2 j5 p1 p2 p3 p5 p6 g1 g2 g5 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 w1018622 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018621 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018621 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1018620
        rcases hs1018623 with hs1018623 | hs1018623 | hs1018623
        ·
          have l1018624 := L1 (0) (s 6 - q) (by clear * - hs1018623; omega) (by clear * - hs1018623; omega)
          have l1018625 := L1 (0) (s 6 - q - 1) (by clear * - hs1018623; omega) (by clear * - hs1018623; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018621 l1018624; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
          have e5 : v 5 = 1 := by clear * - j2 j5 p2 p3 p5 p6 g2 g5 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 w1018622 l1018625; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1018621 w1018622 l1018624 l1018625; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 p7 g1 g7 w1018502 l1018551 w1018576 l1018579 w1018582 l1018585 w1018594 l1018600 w1018621 l1018624; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have l1018626 := L3 (0) (s 6 - q) (by clear * - hs1018623; omega) (by clear * - hA m0 m1 m2 hs1018504 hs1018564 hs1018590; omega)
          have l1018627 := L2 (0) (s 6 - q - 1) (by clear * - m2 hs1018623; omega) (by clear * - hs1018623; omega)
          rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018582 l1018585 w1018594 l1018600; omega) with h1018628 | h1018628
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 h1018628; omega
            have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
            have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
            have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
            have e5 : v 5 = 1 := by clear * - h1018628; omega
            have e6 : v 6 = -1 := by clear * - j0 j5 j6 k6 p5 p6 g6 w1018502 w1018503 l1018551 l1018552 w1018621 l1018626 h1018628; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018576 l1018579 w1018621 l1018626; omega
            have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 h1018628; omega
            have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
            have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
            have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
            have e5 : v 5 = 2 := by clear * - h1018628; omega
            have e6 : v 6 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 h1018628; omega
            have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g7 w1018502 w1018503 l1018551 l1018552 w1018576 l1018579 w1018582 l1018585 w1018594 l1018600 h1018628; omega
            have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
        ·
          have l1018629 := L3 (0) (s 6 - q) (by clear * - hs1018623; omega) (by clear * - hs1018623; omega)
          have l1018630 := L3 (0) (s 6 - q - 1) (by clear * - hs1018623; omega) (by clear * - hs1018623; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1018582 l1018585 w1018594 l1018600 w1018622 l1018630; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1018621 w1018622 l1018629 l1018630; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018576 l1018579 w1018621 l1018629; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have l1018631 := L1 (1) (s 7 + q) (by clear * - hs1018605; omega) (by clear * - hs1018605; omega)
        have l1018632 := L1 (1) (s 7 + q - 1) (by clear * - hs1018605; omega) (by clear * - hs1018605; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018582 l1018585 w1018594 l1018600; omega) with h1018633 | h1018633
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 h1018633; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018604 l1018632; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
          have e5 : v 5 = 1 := by clear * - h1018633; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 p7 g1 g6 w1018502 l1018551 w1018604 l1018632 h1018633; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 g1 g7 w1018502 l1018551 w1018576 l1018579 w1018582 l1018585 w1018594 l1018600 w1018604 l1018632; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 h1018633; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018604 l1018632; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
          have e5 : v 5 = 2 := by clear * - h1018633; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 h1018633; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g7 w1018502 w1018503 l1018551 l1018552 w1018576 l1018579 w1018582 l1018585 w1018594 l1018600 h1018633; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
      ·
        have l1018634 := L2 (1) (s 7 + q) (by clear * - hs1018605; omega) (by clear * - hs1018578; omega)
        have l1018635 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs1018605; omega) (by clear * - hs1018605; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018582 l1018585 w1018594 l1018600; omega) with h1018636 | h1018636
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 h1018636; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018604 l1018635; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
          have e5 : v 5 = 1 := by clear * - h1018636; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 p7 g1 g6 w1018502 l1018551 w1018604 l1018635 h1018636; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 g1 g7 w1018502 l1018551 w1018576 l1018579 w1018582 l1018585 w1018594 l1018600 w1018604 l1018635; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 h1018636; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018604 l1018635; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018600; omega
          have e5 : v 5 = 2 := by clear * - h1018636; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018600 h1018636; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g7 w1018502 w1018503 l1018551 l1018552 w1018576 l1018579 w1018582 l1018585 w1018594 l1018600 h1018636; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
    ·
      have l1018637 := L8 (0) (s 4 + q) (by clear * - hs1018596; omega) (by clear * - hs1018596; omega)
      have l1018638 := L8 (0) (s 4 + q - 1) (by clear * - hs1018596; omega) (by clear * - hs1018596; omega)
      have A1018639 := loc2t (s 7 + q)
      have w1018640 := Wc (s 7) (s 7 + q) (by ring)
      have w1018641 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1018642 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018639 (by clear * - m6 hs1018571; omega) (by clear * - hs1018578; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018577 l1018580 w1018640 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w1018562 l1018565 w1018641 hR; omega)
      clear A1018639
      rcases hs1018642 with hs1018642 | hs1018642 | hs1018642
      ·
        have l1018643 := L1 (1) (s 7 + q) (by clear * - hs1018642; omega) (by clear * - m1 hs1018642; omega)
        have l1018644 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs1018564; omega) (by clear * - hs1018642; omega)
        have A1018645 := loc2u (s 1 - q)
        have w1018646 := Wc (s 1 - q) (s 1) (by ring)
        have w1018647 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
        have hs1018648 : s 1 - q = (s 7 - 1 * K) := by clear * - hs1018642; omega
        clear A1018645
        have l1018649 := L7 (-1) (s 1 - q) (by clear * - hs1018642; omega) (by clear * - m1 m2 hs1018578; omega)
        have l1018650 := L6 (-1) (s 1 - q - 1) (by clear * - m0 hs1018571; omega) (by clear * - hs1018642; omega)
        have A1018651 := loc2u (s 2 - q)
        have w1018652 := Wc (s 2 - q) (s 2) (by ring)
        have w1018653 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
        have hs1018654 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - m1 m2 hs1018578 hs1018642; omega
        clear A1018651
        have l1018655 := L7 (-1) (s 2 - q) (by clear * - hs1018654; omega) (by clear * - hs1018654; omega)
        have l1018656 := L7 (-1) (s 2 - q - 1) (by clear * - hs1018654; omega) (by clear * - hs1018654; omega)
        have A1018657 := loc2u (s 6 - q)
        have w1018658 := Wc (s 6 - q) (s 6) (by ring)
        have w1018659 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        have hs1018660 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) ∨ s 6 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 6 - q ∧ s 6 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018657 (by clear * - hs1018571 hs1018590 hs1018596; omega) (by clear * - m0 m1 m2 hs1018571 hs1018578 hs1018596; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 j5 p1 p2 p3 p5 p6 g1 g2 g5 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 w1018659 hR; omega); (next => clear * - j1 j2 j5 p1 p2 p3 p5 p6 g1 g2 g5 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 w1018659 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018658 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018562 l1018565 w1018658 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1018657
        rcases hs1018660 with hs1018660 | hs1018660 | hs1018660
        ·
          have l1018661 := L1 (0) (s 6 - q) (by clear * - hs1018660; omega) (by clear * - hs1018660; omega)
          have l1018662 := L1 (0) (s 6 - q - 1) (by clear * - hs1018660; omega) (by clear * - hs1018660; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1018562 l1018565 w1018658 l1018661; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
          have e5 : v 5 = 1 := by clear * - j2 j5 p2 p3 p5 p6 g2 g5 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 w1018659 l1018662; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1018658 w1018659 l1018661 l1018662; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 p7 g1 g7 w1018502 l1018551 w1018576 l1018579 w1018582 l1018585 w1018594 l1018637 w1018658 l1018661; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have l1018663 := L3 (0) (s 6 - q) (by clear * - hs1018660; omega) (by clear * - m6 hs1018578 hs1018596; omega)
          have l1018664 := L2 (0) (s 6 - q - 1) (by clear * - m2 hs1018660; omega) (by clear * - hs1018660; omega)
          rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018582 l1018585 w1018594 l1018637; omega) with h1018665 | h1018665
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
            have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
            have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
            have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
            have e5 : v 5 = 1 := by clear * - h1018665; omega
            have e6 : v 6 = -1 := by clear * - j0 j5 j6 k6 p5 p6 g6 w1018502 w1018503 l1018551 l1018552 w1018658 l1018663 h1018665; omega
            have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018576 l1018579 w1018658 l1018663; omega
            have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
          ·
            have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 h1018665; omega
            have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
            have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
            have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
            have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
            have e5 : v 5 = 2 := by clear * - h1018665; omega
            have e6 : v 6 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 h1018665; omega
            have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g7 w1018502 w1018503 l1018551 l1018552 w1018576 l1018579 w1018582 l1018585 w1018594 l1018637 h1018665; omega
            have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
            have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
        ·
          have l1018666 := L3 (0) (s 6 - q) (by clear * - hs1018660; omega) (by clear * - hs1018660; omega)
          have l1018667 := L3 (0) (s 6 - q - 1) (by clear * - hs1018660; omega) (by clear * - hs1018660; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j9 p1 p2 p3 p9 p0 g1 g2 g9 w1018502 w1018503 l1018551 l1018552 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1018582 l1018585 w1018594 l1018637 w1018659 l1018667; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1018658 w1018659 l1018666 l1018667; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1018576 l1018579 w1018658 l1018666; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
      ·
        have l1018668 := L1 (1) (s 7 + q) (by clear * - hs1018642; omega) (by clear * - hs1018642; omega)
        have l1018669 := L1 (1) (s 7 + q - 1) (by clear * - hs1018642; omega) (by clear * - hs1018642; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018582 l1018585 w1018594 l1018637; omega) with h1018670 | h1018670
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 h1018670; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018641 l1018669; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
          have e5 : v 5 = 1 := by clear * - h1018670; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 p7 g1 g6 w1018502 l1018551 w1018641 l1018669 h1018670; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 g1 g7 w1018502 l1018551 w1018576 l1018579 w1018582 l1018585 w1018594 l1018637 w1018641 l1018669; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 h1018670; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018641 l1018669; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
          have e5 : v 5 = 2 := by clear * - h1018670; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 h1018670; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g7 w1018502 w1018503 l1018551 l1018552 w1018576 l1018579 w1018582 l1018585 w1018594 l1018637 h1018670; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
      ·
        have l1018671 := L2 (1) (s 7 + q) (by clear * - hs1018642; omega) (by clear * - hs1018578; omega)
        have l1018672 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs1018642; omega) (by clear * - hs1018642; omega)
        rcases (show v 5 = 1 ∨ v 5 = 2 from by clear * - j5 p5 g5 w1018503 l1018552 w1018563 l1018566 w1018582 l1018585 w1018594 l1018637; omega) with h1018673 | h1018673
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j9 p1 p2 p3 p5 p9 p0 g1 g2 g9 w1018502 l1018551 w1018563 l1018566 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 h1018673; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018641 l1018672; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
          have e5 : v 5 = 1 := by clear * - h1018673; omega
          have e6 : v 6 = -1 := by clear * - j1 j5 j6 p1 p5 p6 p7 g1 g6 w1018502 l1018551 w1018641 l1018672 h1018673; omega
          have e7 : v 7 = 1 := by clear * - j1 j7 p1 g1 g7 w1018502 l1018551 w1018576 l1018579 w1018582 l1018585 w1018594 l1018637 w1018641 l1018672; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T16
        ·
          have e0 : v 0 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 h1018673; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w1018562 l1018565 w1018641 l1018672; omega
          have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018551 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637; omega
          have e3 : v 3 = -1 := by clear * - j3 g3 w1018576 w1018577 l1018579 l1018580; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1018582 l1018585 w1018594 l1018637; omega
          have e5 : v 5 = 2 := by clear * - h1018673; omega
          have e6 : v 6 = -2 := by clear * - j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 g1 g2 w1018502 w1018503 l1018551 l1018552 w1018562 l1018565 w1018576 w1018577 l1018579 l1018580 w1018582 l1018585 w1018594 l1018637 h1018673; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g7 w1018502 w1018503 l1018551 l1018552 w1018576 l1018579 w1018582 l1018585 w1018594 l1018637 h1018673; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1018576 l1018579 w1018582 l1018585; omega
          have e9 : v 9 = 1 := by clear * - j9 p9 p0 g9 w1018503 l1018552 w1018582 l1018585; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T17
  ·
    have l1018674 := L8 (-1) (s 3 - q) (by clear * - hs1018578; omega) (by clear * - m8 hs1018578; omega)
    have l1018675 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hs1018578; omega) (by clear * - hs1018578; omega)
    exact sub1018676 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504 hs1018557 hs1018564 hs1018571 hs1018578
  ·
    have l1018816 := L9 (-1) (s 3 - q) (by clear * - hs1018578; omega) (by clear * - hs1018578; omega)
    have l1018817 := L9 (-1) (s 3 - q - 1) (by clear * - hs1018578; omega) (by clear * - hs1018578; omega)
    exact sub1018818 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504 hs1018557 hs1018564 hs1018571 hs1018578

theorem sub1018567 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    (hs1018557 : s 4 - q = (s 0 + 0 * K))
    (hs1018564 : s 0 - q = (s 6 - 1 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018562 := Wc (s 0 - q) (s 0) (by ring)
  have w1018563 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have l1018565 := L6 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m6 hs1018564; omega)
  have l1018566 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1018564; omega) (by clear * - hs1018564; omega)
  have A1018568 := loc2t (s 6 + q)
  have w1018569 := Wc (s 6) (s 6 + q) (by ring)
  have w1018570 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1018571 : s 6 + q = (s 0 + 1 * K) := by clear * - hs1018564; omega
  clear A1018568
  have l1018572 := L0 (1) (s 6 + q) (by clear * - hs1018564; omega) (by clear * - m0 hs1018564; omega)
  have l1018573 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs1018564; omega) (by clear * - hs1018564; omega)
  exact sub1018574 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504 hs1018557 hs1018564 hs1018571

theorem sub1018560 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    (hs1018557 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  have A1018561 := loc2u (s 0 - q)
  have w1018562 := Wc (s 0 - q) (s 0) (by ring)
  have w1018563 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1018564 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018561 (by clear * - hq1 hs1018504; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1018502 l1018551 w1018563 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1018562 w1018563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1018562 w1018563 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1018562 w1018563 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1018562 w1018563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g7 w1018562 w1018563 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1018563 hR; omega); (next => clear * - j9 p9 p0 g9 w1018563 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g9 w1018562 hR; omega)
  clear A1018561
  rcases hs1018564 with hs1018564 | hs1018564
  ·
    have l1018565 := L6 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m6 hs1018564; omega)
    have l1018566 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1018564; omega) (by clear * - hs1018564; omega)
    exact sub1018567 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504 hs1018557 hs1018564
  ·
    have l1018922 := L8 (-1) (s 0 - q) (by clear * - hs1018564; omega) (by clear * - m8 hs1018564; omega)
    have l1018923 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1018564; omega) (by clear * - hs1018564; omega)
    have A1018924 := loc2t (s 4 + q)
    have w1018925 := Wc (s 4) (s 4 + q) (by ring)
    have w1018926 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1018927 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018924 (by clear * - hA m0 m1 m2 m3 hs1018504 hs1018564; omega) (by clear * - hq1 hs1018504; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p4 p9 p0 g1 g2 g9 w1018502 l1018551 w1018925 w1018926 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1018502 l1018551 w1018925 hR; omega)
    clear A1018924
    have l1018928 := L8 (0) (s 4 + q) (by clear * - hs1018927; omega) (by clear * - hs1018927; omega)
    have l1018929 := L8 (0) (s 4 + q - 1) (by clear * - hs1018927; omega) (by clear * - hs1018927; omega)
    have A1018930 := loc2t (s 8 + q)
    have w1018931 := Wc (s 8) (s 8 + q) (by ring)
    have w1018932 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1018933 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1018564; omega
    clear A1018930
    have l1018934 := L0 (1) (s 8 + q) (by clear * - hs1018564; omega) (by clear * - m0 hs1018933; omega)
    have l1018935 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1018933; omega) (by clear * - hs1018933; omega)
    have A1018936 := loc2u (s 3 - q)
    have w1018937 := Wc (s 3 - q) (s 3) (by ring)
    have w1018938 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1018939 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018936 (by clear * - m0 m1 m2 hs1018564; omega) (by clear * - m3 hs1018504; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018922 w1018938 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018922 w1018938 hR; omega); (next => clear * - hR; omega)
    clear A1018936
    have l1018940 := L9 (-1) (s 3 - q) (by clear * - hs1018939; omega) (by clear * - hs1018939; omega)
    have l1018941 := L9 (-1) (s 3 - q - 1) (by clear * - hs1018939; omega) (by clear * - hs1018939; omega)
    have A1018942 := loc2t (s 3 + q)
    have w1018943 := Wc (s 3) (s 3 + q) (by ring)
    have w1018944 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018942 (by clear * - hA hs1018504 hs1018564 hs1018927 hs1018939; omega) (by clear * - m3 hs1018927; omega); clear * - j1 j2 p1 p2 p3 g1 g2 w1018562 l1018922 w1018944 hR; omega)

theorem sub1018553 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018504 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
  have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
  have A1018554 := loc2u (s 4 - q)
  have w1018555 := Wc (s 4 - q) (s 4) (by ring)
  have w1018556 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1018557 : s 4 - q = (s 0 + 0 * K) := by clear * - hs1018504; omega
  clear A1018554
  have l1018558 := L0 (0) (s 4 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
  have l1018559 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
  exact sub1018560 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504 hs1018557

theorem sub1018500 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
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
  have A1018501 := loc2t (s 0 + q)
  have w1018502 := Wc (s 0) (s 0 + q) (by ring)
  have w1018503 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1018504 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018501 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g9 w1018503 hR; omega); (next => clear * - j1 p1 g1 w1018502 hR; omega); (next => clear * - j1 p1 g1 w1018502 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w1018502 w1018503 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w1018502 w1018503 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1018502 w1018503 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1018502 w1018503 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1018502 w1018503 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1018502 w1018503 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1018502 w1018503 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g7 w1018502 w1018503 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1018503 hR; omega); (next => clear * - j9 p9 p0 g9 w1018503 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g9 w1018502 hR; omega)
  clear A1018501
  rcases hs1018504 with hs1018504 | hs1018504 | hs1018504 | hs1018504
  ·
    have l1018505 := L3 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m3 hs1018504; omega)
    have l1018506 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1018504; omega) (by clear * - hs1018504; omega)
    have A1018507 := loc2u (s 3 - q)
    have w1018508 := Wc (s 3 - q) (s 3) (by ring)
    have w1018509 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1018510 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1018504; omega
    clear A1018507
    have l1018511 := L0 (0) (s 3 - q) (by clear * - hs1018504; omega) (by clear * - m0 hs1018504; omega)
    have l1018512 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1018504; omega) (by clear * - hs1018504; omega)
    have A1018513 := loc2t (s 3 + q)
    have w1018514 := Wc (s 3) (s 3 + q) (by ring)
    have w1018515 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1018516 : s 3 + q = (s 6 + 0 * K) ∨ s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018513 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1018504; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018505 w1018515 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018505 w1018515 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018505 w1018514 w1018515 hR; omega); (next => clear * - j3 j4 p4 g3 g4 w1018515 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018505 w1018514 w1018515 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018505 w1018514 w1018515 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w1018514 w1018515 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018505 w1018514 w1018515 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018505 w1018514 w1018515 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1018502 w1018503 l1018505 l1018506 w1018514 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1018502 w1018503 l1018505 l1018506 w1018514 hR; omega)
    clear A1018513
    rcases hs1018516 with hs1018516 | hs1018516
    ·
      have l1018517 := L6 (0) (s 3 + q) (by clear * - hs1018516; omega) (by clear * - m6 hs1018516; omega)
      have l1018518 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1018516; omega) (by clear * - hs1018516; omega)
      have A1018519 := loc2t (s 2 + q)
      have w1018520 := Wc (s 2) (s 2 + q) (by ring)
      have w1018521 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1018522 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018519 (by clear * - m0 m1 hs1018504; omega) (by clear * - m2 hs1018516; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 l1018505 w1018520 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1018520 hR; omega); (next => clear * - j3 j4 p3 p4 g3 g4 w1018520 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w1018502 l1018505 w1018521 hR; omega); (next => clear * - hR; omega)
      clear A1018519
      have l1018523 := L5 (0) (s 2 + q) (by clear * - hs1018522; omega) (by clear * - hs1018522; omega)
      have l1018524 := L5 (0) (s 2 + q - 1) (by clear * - hs1018522; omega) (by clear * - hs1018522; omega)
      have A1018525 := loc2t (s 6 + q)
      have w1018526 := Wc (s 6) (s 6 + q) (by ring)
      have w1018527 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1018528 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018525 (by clear * - hA m3 m4 hs1018504 hs1018516 hs1018522; omega) (by clear * - m6 m7 m8 m9 hlast hs1018504; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w1018515 l1018518 w1018527 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w1018515 l1018518 w1018527 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 l1018505 w1018514 l1018517 w1018526 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 l1018505 w1018514 l1018517 w1018526 hR; omega)
      clear A1018525
      have l1018529 := L1 (1) (s 6 + q) (by clear * - hs1018528; omega) (by clear * - hs1018528; omega)
      have l1018530 := L1 (1) (s 6 + q - 1) (by clear * - hs1018528; omega) (by clear * - hs1018528; omega)
      have A1018531 := loc2u (s 0 - q)
      have w1018532 := Wc (s 0 - q) (s 0) (by ring)
      have w1018533 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018531 (by clear * - hs1018504 hs1018522 hs1018528; omega) (by clear * - m0 hs1018528; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 w1018503 l1018505 l1018506 w1018533 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 w1018503 l1018505 l1018506 w1018533 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018503 l1018506 w1018532 w1018533 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018515 l1018518 w1018532 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018515 l1018518 w1018532 hR; omega))
    ·
      have l1018534 := L8 (0) (s 3 + q) (by clear * - hs1018516; omega) (by clear * - m8 hs1018516; omega)
      have l1018535 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1018516; omega) (by clear * - hs1018516; omega)
      have A1018536 := loc2t (s 8 + q)
      have w1018537 := Wc (s 8) (s 8 + q) (by ring)
      have w1018538 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1018539 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018536 (by clear * - hA m3 m4 m5 m6 m7 hs1018504 hs1018516; omega) (by clear * - m8 m9 hlast hs1018504; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1018515 l1018535 w1018538 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1018515 l1018535 w1018538 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 l1018505 w1018514 l1018534 w1018537 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018502 l1018505 w1018514 l1018534 w1018537 hR; omega)
      clear A1018536
      have l1018540 := L1 (1) (s 8 + q) (by clear * - hs1018539; omega) (by clear * - hs1018539; omega)
      have l1018541 := L1 (1) (s 8 + q - 1) (by clear * - hs1018539; omega) (by clear * - hs1018539; omega)
      have A1018542 := loc2t (s 4 + q)
      have w1018543 := Wc (s 4) (s 4 + q) (by ring)
      have w1018544 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1018545 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018542 (by clear * - m3 hs1018516; omega) (by clear * - m4 m5 m6 m7 hs1018539; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p4 g1 g4 w1018502 l1018505 w1018537 l1018540 w1018543 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w1018502 w1018503 l1018505 l1018506 w1018543 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1018502 w1018503 l1018505 l1018506 w1018544 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1018502 w1018503 l1018505 l1018506 w1018544 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1018502 l1018505 w1018543 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1018502 l1018505 w1018543 hR; omega)
      clear A1018542
      have l1018546 := L0 (1) (s 4 + q) (by clear * - hs1018545; omega) (by clear * - hs1018545; omega)
      have l1018547 := L0 (1) (s 4 + q - 1) (by clear * - hs1018545; omega) (by clear * - hs1018545; omega)
      have A1018548 := loc2u (s 0 - q)
      have w1018549 := Wc (s 0 - q) (s 0) (by ring)
      have w1018550 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018548 (by clear * - m8 m9 hlast hs1018516; omega) (by clear * - hs1018545; omega); clear * - j1 j2 p1 p2 g1 g2 w1018502 w1018503 l1018505 l1018506 w1018550 hR; omega)
  ·
    have l1018551 := L4 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m4 hs1018504; omega)
    have l1018552 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018504; omega) (by clear * - hs1018504; omega)
    exact sub1018553 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018504
  ·
    have l1018945 := L6 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m6 hs1018504; omega)
    have l1018946 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1018504; omega) (by clear * - hs1018504; omega)
    have A1018947 := loc2u (s 0 - q)
    have w1018948 := Wc (s 0 - q) (s 0) (by ring)
    have w1018949 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1018950 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018947 (by clear * - hq1 hs1018504; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1018502 l1018945 w1018949 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1018948 w1018949 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g7 w1018948 w1018949 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1018949 hR; omega); (next => clear * - j9 p9 p0 g9 w1018949 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g9 w1018948 hR; omega)
    clear A1018947
    have l1018951 := L8 (-1) (s 0 - q) (by clear * - hs1018950; omega) (by clear * - m8 hs1018950; omega)
    have l1018952 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1018950; omega) (by clear * - hs1018950; omega)
    have A1018953 := loc2t (s 6 + q)
    have w1018954 := Wc (s 6) (s 6 + q) (by ring)
    have w1018955 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1018956 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018953 (by clear * - hA m0 m1 m2 m3 m4 m5 hs1018504 hs1018950; omega) (by clear * - m6 m7 hs1018950; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j9 k3 k4 p1 p2 p3 p4 p5 p6 p9 p0 g1 g2 g5 g9 w1018502 l1018945 w1018954 w1018955 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1018502 l1018945 w1018954 hR; omega)
    clear A1018953
    have l1018957 := L8 (0) (s 6 + q) (by clear * - hs1018956; omega) (by clear * - hs1018956; omega)
    have l1018958 := L8 (0) (s 6 + q - 1) (by clear * - hs1018956; omega) (by clear * - hs1018956; omega)
    have A1018959 := loc2t (s 8 + q)
    have w1018960 := Wc (s 8) (s 8 + q) (by ring)
    have w1018961 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1018962 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1018950; omega
    clear A1018959
    have l1018963 := L0 (1) (s 8 + q) (by clear * - hs1018962; omega) (by clear * - m0 hs1018950; omega)
    have l1018964 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1018962; omega) (by clear * - hs1018950; omega)
    have A1018965 := loc2u (s 3 - q)
    have w1018966 := Wc (s 3 - q) (s 3) (by ring)
    have w1018967 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1018968 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018965 (by clear * - m0 m1 m2 hs1018950; omega) (by clear * - m3 m4 m5 hs1018504; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018948 l1018951 w1018967 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018948 l1018951 w1018967 hR; omega); (next => clear * - hR; omega)
    clear A1018965
    have l1018969 := L9 (-1) (s 3 - q) (by clear * - hs1018968; omega) (by clear * - hs1018968; omega)
    have l1018970 := L9 (-1) (s 3 - q - 1) (by clear * - hs1018968; omega) (by clear * - hs1018968; omega)
    have A1018971 := loc2t (s 3 + q)
    have w1018972 := Wc (s 3) (s 3 + q) (by ring)
    have w1018973 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018971 (by clear * - hA hs1018504 hs1018950 hs1018956 hs1018968; omega) (by clear * - m3 m4 m5 hs1018956; omega); clear * - j1 j2 p1 p2 p3 g1 g2 w1018948 l1018951 w1018973 hR; omega)
  ·
    have l1018974 := L8 (0) (s 0 + q) (by clear * - hs1018504; omega) (by clear * - m8 hs1018504; omega)
    have l1018975 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1018504; omega) (by clear * - hs1018504; omega)
    have A1018976 := loc2t (s 3 + q)
    have w1018977 := Wc (s 3) (s 3 + q) (by ring)
    have w1018978 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1018979 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018976 (by clear * - m0 m1 m2 hs1018504; omega) (by clear * - hq1 m3 m4 m5 m6 m7 hs1018504; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018974 w1018978 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018502 l1018974 w1018978 hR; omega); (next => clear * - hR; omega)
    clear A1018976
    have l1018980 := L9 (0) (s 3 + q) (by clear * - hs1018979; omega) (by clear * - hs1018979; omega)
    have l1018981 := L9 (0) (s 3 + q - 1) (by clear * - hs1018979; omega) (by clear * - hs1018979; omega)
    have A1018982 := loc2t (s 4 + q)
    have w1018983 := Wc (s 4) (s 4 + q) (by ring)
    have w1018984 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018982 (by clear * - m3 hs1018979; omega) (by clear * - hq1 m4 m5 m6 m7 hs1018504; omega); clear * - j3 j4 p4 g3 g4 w1018978 l1018981 w1018983 hR; omega)
theorem sub2010974 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2010924 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2010922 := Wc (s 0) (s 0 + q) (by ring)
  have w2010923 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l2010972 := L4 (0) (s 0 + q) (by clear * - hs2010924; omega) (by clear * - m4 hs2010924; omega)
  have l2010973 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2010924; omega) (by clear * - hs2010924; omega)
  have A2010975 := loc2u (s 0 - q)
  have w2010976 := Wc (s 0 - q) (s 0) (by ring)
  have w2010977 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs2010978 : s 0 - q = (s 6 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010975 (by clear * - hq1 hs2010924; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2010922 l2010972 w2010977 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2010976 w2010977 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2010976 w2010977 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2010976 w2010977 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2010976 w2010977 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g7 w2010976 w2010977 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 g5 g7 g8 w2010922 l2010972 w2010976 w2010977 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 g5 g7 g8 w2010922 l2010972 w2010976 w2010977 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 g8 w2010976 w2010977 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g8 w2010976 hR; omega)
  clear A2010975
  have l2010979 := L6 (-1) (s 0 - q) (by clear * - hs2010978; omega) (by clear * - m6 hs2010978; omega)
  have l2010980 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2010978; omega) (by clear * - hs2010978; omega)
  have A2010981 := loc2t (s 6 + q)
  have w2010982 := Wc (s 6) (s 6 + q) (by ring)
  have w2010983 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2010984 : s 6 + q = (s 0 + 1 * K) := by clear * - hs2010978; omega
  clear A2010981
  have l2010985 := L0 (1) (s 6 + q) (by clear * - hs2010978; omega) (by clear * - m0 hs2010978; omega)
  have l2010986 := L9 (0) (s 6 + q - 1) (by clear * - m9 hlast hs2010978; omega) (by clear * - hs2010978; omega)
  have A2010987 := loc2u (s 4 - q)
  have w2010988 := Wc (s 4 - q) (s 4) (by ring)
  have w2010989 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs2010990 : s 4 - q = (s 0 + 0 * K) := by clear * - hs2010924; omega
  clear A2010987
  have l2010991 := L0 (0) (s 4 - q) (by clear * - hs2010924; omega) (by clear * - m0 hs2010924; omega)
  have l2010992 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs2010924; omega) (by clear * - hs2010924; omega)
  have A2010993 := loc2t (s 4 + q)
  have w2010994 := Wc (s 4) (s 4 + q) (by ring)
  have w2010995 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs2010996 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010993 (by clear * - hA m0 m1 m2 m3 hs2010924 hs2010978; omega) (by clear * - m4 m5 hs2010978; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k3 p1 p2 p3 p4 p7 g1 g2 g7 w2010922 w2010923 l2010972 l2010973 w2010994 w2010995 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j8 k3 p1 p2 p3 p4 p8 g1 g2 g8 w2010922 w2010923 l2010972 l2010973 w2010994 w2010995 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2010922 l2010972 w2010976 l2010979 w2010994 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2010922 w2010923 l2010972 l2010973 w2010994 w2010995 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2010922 l2010972 w2010994 hR; omega)
  clear A2010993
  rcases hs2010996 with hs2010996 | hs2010996
  ·
    have l2010997 := L6 (0) (s 4 + q) (by clear * - hs2010996; omega) (by clear * - hs2010996; omega)
    have l2010998 := L6 (0) (s 4 + q - 1) (by clear * - hs2010996; omega) (by clear * - hs2010996; omega)
    have A2010999 := loc2u (s 8 - q)
    have w2011000 := Wc (s 8 - q) (s 8) (by ring)
    have w2011001 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs2011002 : ((s 5 + 0 * K) < s 8 - q ∧ s 8 - q < (s 6 + 0 * K)) := by have hR := rU_30_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010999 (by clear * - m7 hs2010996; omega) (by clear * - m8 m9 hlast hs2010984; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j7 k3 p1 p2 p3 p4 p7 p8 g1 g2 g7 w2010922 w2010923 l2010972 l2010973 w2010995 l2010998 w2011001 hR; omega); (next => clear * - j0 j1 j2 j3 j7 k3 p1 p2 p3 p4 p7 p8 g1 g2 g7 w2010922 w2010923 l2010972 l2010973 w2010995 l2010998 w2011001 hR; omega); (next => clear * - hR; omega)
    clear A2010999
    have l2011003 := L5 (0) (s 8 - q) (by clear * - hs2011002; omega) (by clear * - hs2011002; omega)
    have l2011004 := L5 (0) (s 8 - q - 1) (by clear * - hs2011002; omega) (by clear * - hs2011002; omega)
    have A2011005 := loc2t (s 3 + q)
    have w2011006 := Wc (s 3) (s 3 + q) (by ring)
    have w2011007 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2011008 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011005 (by clear * - m0 m1 m2 hs2010924; omega) (by clear * - m3 hs2010996; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010972 w2011007 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010972 w2011007 hR; omega); (next => clear * - j7 j8 p4 p7 p8 g7 g8 w2010995 l2010998 w2011000 l2011003 w2011006 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010976 l2010979 w2011007 hR; omega)
    clear A2011005
    have l2011009 := L6 (0) (s 3 + q) (by clear * - hs2011008; omega) (by clear * - m3 hs2010996; omega)
    have l2011010 := L5 (0) (s 3 + q - 1) (by clear * - hs2011002 hs2011008; omega) (by clear * - hs2011008; omega)
    have A2011011 := loc2t (s 5 + q)
    have w2011012 := Wc (s 5) (s 5 + q) (by ring)
    have w2011013 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2011014 : s 5 + q = (s 7 + 0 * K) := by have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011011 (by clear * - m4 hs2010996; omega) (by clear * - hs2011002; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p7 p8 g7 g8 w2011000 l2011003 w2011012 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k3 p1 p2 p3 p4 p5 p7 g1 g2 g7 w2010922 w2010923 l2010972 l2010973 w2010995 l2010998 w2011013 hR; omega)
    clear A2011011
    have l2011015 := L7 (0) (s 5 + q) (by clear * - hs2011014; omega) (by clear * - hs2011002; omega)
    have l2011016 := L6 (0) (s 5 + q - 1) (by clear * - m4 hs2010996; omega) (by clear * - hs2011014; omega)
    have A2011017 := loc2t (s 7 + q)
    have w2011018 := Wc (s 7) (s 7 + q) (by ring)
    have w2011019 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2011020 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by have hR := rT_27_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011017 (by clear * - hA hs2010924 hs2010978 hs2010996 hs2011008; omega) (by clear * - m7 m8 m9 hlast hs2010924; omega); rcases hR with hR | hR; (next => clear * - j1 j2 p1 p2 p7 g1 g2 w2010976 l2010979 w2011019 hR; omega); (next => clear * - hR; omega)
    clear A2011017
    have l2011021 := L3 (1) (s 7 + q) (by clear * - hs2011020; omega) (by clear * - hs2011020; omega)
    have l2011022 := L3 (1) (s 7 + q - 1) (by clear * - hs2011020; omega) (by clear * - hs2011020; omega)
    have A2011023 := loc2t (s 8 + q)
    have w2011024 := Wc (s 8) (s 8 + q) (by ring)
    have w2011025 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011023 (by clear * - m7 hs2011020; omega) (by clear * - m8 m9 hlast hs2010924; omega); clear * - j7 j8 p4 p7 p8 g7 g8 w2010995 l2010998 w2011024 hR; omega)
  ·
    have l2011026 := L7 (0) (s 4 + q) (by clear * - hs2010996; omega) (by clear * - hs2010996; omega)
    have l2011027 := L7 (0) (s 4 + q - 1) (by clear * - hs2010996; omega) (by clear * - hs2010996; omega)
    have A2011028 := loc2t (s 3 + q)
    have w2011029 := Wc (s 3) (s 3 + q) (by ring)
    have w2011030 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2011031 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011028 (by clear * - m0 m1 m2 hs2010924; omega) (by clear * - m3 hs2010996; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010972 w2011030 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010972 w2011030 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j7 k3 p1 p2 p3 p7 g1 g2 g7 w2010922 w2010923 l2010972 l2010973 w2010994 l2011026 w2011029 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010976 l2010979 w2011030 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010976 l2010979 w2011030 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010972 w2010994 l2011026 w2011030 hR; omega)
    clear A2011028
    have l2011032 := L5 (0) (s 3 + q) (by clear * - hs2011031; omega) (by clear * - hs2011031; omega)
    have l2011033 := L5 (0) (s 3 + q - 1) (by clear * - hs2011031; omega) (by clear * - hs2011031; omega)
    have A2011034 := loc2t (s 5 + q)
    have w2011035 := Wc (s 5) (s 5 + q) (by ring)
    have w2011036 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2011037 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011034 (by clear * - m4 hs2010996; omega) (by clear * - m5 hs2010984; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j6 j7 j9 k6 p6 p7 p9 p0 g7 g9 w2010922 l2010972 w2010994 l2011026 w2011035 hR; omega); (next => clear * - j0 j1 j2 j6 j7 j8 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g7 g8 w2010922 w2010923 l2010972 l2010973 w2010995 l2011027 w2011030 l2011033 w2011036 hR; omega); (next => clear * - j0 j1 j2 j6 j7 j8 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g7 g8 w2010922 w2010923 l2010972 l2010973 w2010995 l2011027 w2011030 l2011033 w2011036 hR; omega); (next => clear * - j0 j1 j2 j6 j7 k6 p1 p2 p3 p5 p6 p7 p0 g1 g2 g7 w2010922 l2010972 w2010994 l2011026 w2011030 l2011033 w2011036 hR; omega)
    clear A2011034
    have l2011038 := L7 (0) (s 5 + q) (by clear * - hs2011037; omega) (by clear * - hs2011037; omega)
    have l2011039 := L7 (0) (s 5 + q - 1) (by clear * - hs2011037; omega) (by clear * - hs2011037; omega)
    have A2011040 := loc2t (s 8 + q)
    have w2011041 := Wc (s 8) (s 8 + q) (by ring)
    have w2011042 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011040 (by clear * - hA m4 hs2010924 hs2010978 hs2011031 hs2011037; omega) (by clear * - m8 m9 hlast hs2010924; omega); clear * - j0 j1 j2 j6 j7 j9 k6 p1 p2 p3 p4 p6 p7 p9 p0 g1 g2 g7 g9 w2010922 l2010972 w2010994 w2010995 l2011026 l2011027 w2011030 l2011033 w2011041 hR; omega)

theorem sub2010920 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2010921 := loc2t (s 0 + q)
  have w2010922 := Wc (s 0) (s 0 + q) (by ring)
  have w2010923 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2010924 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010921 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g8 w2010923 hR; omega); (next => clear * - j1 p1 g1 w2010922 hR; omega); (next => clear * - j1 p1 g1 w2010922 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2010922 w2010923 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2010922 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w2010922 w2010923 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k9 p5 p6 p7 p8 p9 p0 g5 g7 g8 w2010922 w2010923 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2010922 w2010923 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2010922 w2010923 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2010922 w2010923 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w2010922 w2010923 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g7 w2010922 w2010923 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w2010922 w2010923 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g7 g8 w2010922 w2010923 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 g8 w2010922 w2010923 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g8 w2010922 hR; omega)
  clear A2010921
  rcases hs2010924 with hs2010924 | hs2010924 | hs2010924
  ·
    have l2010925 := L3 (0) (s 0 + q) (by clear * - hs2010924; omega) (by clear * - m3 hs2010924; omega)
    have l2010926 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2010924; omega) (by clear * - hs2010924; omega)
    have A2010927 := loc2t (s 3 + q)
    have w2010928 := Wc (s 3) (s 3 + q) (by ring)
    have w2010929 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2010930 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010927 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2010924; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010925 w2010929 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010925 w2010929 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010925 w2010928 w2010929 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w2010922 l2010925 w2010929 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010925 w2010928 w2010929 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010925 w2010928 w2010929 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 g1 g2 g7 w2010922 l2010925 w2010928 w2010929 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010925 w2010928 w2010929 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p3 p8 g1 g2 g8 w2010922 l2010925 w2010928 w2010929 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010922 l2010925 w2010928 w2010929 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2010922 w2010923 l2010925 l2010926 w2010928 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2010922 w2010923 l2010925 l2010926 w2010928 hR; omega)
    clear A2010927
    have l2010931 := L6 (0) (s 3 + q) (by clear * - hs2010930; omega) (by clear * - m6 hs2010930; omega)
    have l2010932 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs2010930; omega) (by clear * - hs2010930; omega)
    have A2010933 := loc2t (s 2 + q)
    have w2010934 := Wc (s 2) (s 2 + q) (by ring)
    have w2010935 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2010936 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010933 (by clear * - m0 m1 hs2010924; omega) (by clear * - m2 hs2010930; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w2010922 l2010925 w2010934 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 g1 g2 g4 w2010922 l2010925 w2010934 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 g1 g2 g4 w2010922 l2010925 w2010934 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w2010922 l2010925 w2010935 hR; omega); (next => clear * - hR; omega)
    clear A2010933
    have l2010937 := L5 (0) (s 2 + q) (by clear * - hs2010936; omega) (by clear * - hs2010936; omega)
    have l2010938 := L5 (0) (s 2 + q - 1) (by clear * - hs2010936; omega) (by clear * - hs2010936; omega)
    have A2010939 := loc2t (s 6 + q)
    have w2010940 := Wc (s 6) (s 6 + q) (by ring)
    have w2010941 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2010942 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010939 (by clear * - hA m3 m4 hs2010924 hs2010930 hs2010936; omega) (by clear * - m6 m7 m8 m9 hlast hs2010924; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w2010929 l2010932 w2010941 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w2010929 l2010932 w2010941 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2010922 l2010925 w2010928 l2010931 w2010940 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2010922 l2010925 w2010928 l2010931 w2010940 hR; omega)
    clear A2010939
    have l2010943 := L1 (1) (s 6 + q) (by clear * - hs2010942; omega) (by clear * - hs2010942; omega)
    have l2010944 := L1 (1) (s 6 + q - 1) (by clear * - hs2010942; omega) (by clear * - hs2010942; omega)
    have A2010945 := loc2t (s 4 + q)
    have w2010946 := Wc (s 4) (s 4 + q) (by ring)
    have w2010947 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2010948 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_14_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010945 (by clear * - m3 hs2010930; omega) (by clear * - m4 hs2010936 hs2010942; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p4 g1 g4 w2010922 l2010925 w2010940 l2010943 w2010946 hR; omega); (next => clear * - j4 j7 p4 p7 g4 g7 w2010928 l2010931 w2010946 hR; omega); (next => clear * - j4 j7 p4 p7 g4 g7 w2010928 l2010931 w2010946 hR; omega); (next => clear * - j1 j7 p1 p4 p7 g1 g7 w2010922 l2010925 w2010940 l2010943 w2010947 hR; omega); (next => clear * - j4 j7 j8 p4 p7 p8 g4 g7 g8 w2010928 l2010931 w2010946 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w2010922 w2010923 l2010925 l2010926 w2010946 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w2010922 w2010923 l2010925 l2010926 w2010947 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w2010922 w2010923 l2010925 l2010926 w2010947 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w2010922 l2010925 w2010946 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w2010922 l2010925 w2010946 hR; omega)
    clear A2010945
    have l2010949 := L0 (1) (s 4 + q) (by clear * - hs2010948; omega) (by clear * - hs2010948; omega)
    have l2010950 := L0 (1) (s 4 + q - 1) (by clear * - hs2010948; omega) (by clear * - hs2010948; omega)
    have A2010951 := loc2t (s 5 + q)
    have w2010952 := Wc (s 5) (s 5 + q) (by ring)
    have w2010953 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2010954 : s 5 + q = (s 1 + 1 * K) := by have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010951 (by clear * - m4 hs2010948; omega) (by clear * - hs2010936 hs2010942; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2010929 l2010932 w2010952 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 p5 g1 g4 w2010922 l2010925 w2010953 hR; omega)
    clear A2010951
    have l2010955 := L1 (1) (s 5 + q) (by clear * - hs2010954; omega) (by clear * - hs2010936 hs2010942; omega)
    have l2010956 := L0 (1) (s 5 + q - 1) (by clear * - m4 hs2010948; omega) (by clear * - hs2010954; omega)
    have A2010957 := loc2t (s 1 + q)
    have w2010958 := Wc (s 1) (s 1 + q) (by ring)
    have w2010959 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2010960 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by have hR := rT_8_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010957 (by clear * - hs2010924 hs2010948; omega) (by clear * - hs2010936 hs2010942 hs2010954; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w2010922 l2010925 w2010958 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w2010922 l2010925 w2010958 hR; omega)
    clear A2010957
    have l2010961 := L3 (0) (s 1 + q) (by clear * - hs2010960; omega) (by clear * - hs2010960; omega)
    have l2010962 := L3 (0) (s 1 + q - 1) (by clear * - hs2010960; omega) (by clear * - hs2010960; omega)
    have A2010963 := loc2t (s 9 + q)
    have w2010964 := Wc (s 9) (s 9 + q) (by ring)
    have w2010965 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2010966 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010963 (by clear * - m6 m7 m8 hs2010942; omega) (by clear * - m9 hlast hs2010924; omega); rcases hR with hR | hR | hR; (next => clear * - j7 j8 p7 p8 p9 g7 g8 w2010940 l2010943 w2010965 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w2010940 l2010943 w2010965 hR; omega); (next => clear * - hR; omega)
    clear A2010963
    have l2010967 := L2 (1) (s 9 + q) (by clear * - hs2010966; omega) (by clear * - hs2010966; omega)
    have l2010968 := L2 (1) (s 9 + q - 1) (by clear * - hs2010966; omega) (by clear * - hs2010966; omega)
    have A2010969 := loc2u (s 0 - q)
    have w2010970 := Wc (s 0 - q) (s 0) (by ring)
    have w2010971 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2010969 (by clear * - hs2010924 hs2010936 hs2010942; omega) (by clear * - hs2010948; omega); clear * - j1 j2 p1 p2 g1 g2 w2010922 w2010923 l2010925 l2010926 w2010971 hR; omega)
  ·
    have l2010972 := L4 (0) (s 0 + q) (by clear * - hs2010924; omega) (by clear * - m4 hs2010924; omega)
    have l2010973 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2010924; omega) (by clear * - hs2010924; omega)
    exact sub2010974 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2010924
  ·
    have l2011043 := L6 (0) (s 0 + q) (by clear * - hs2010924; omega) (by clear * - m6 hs2010924; omega)
    have l2011044 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2010924; omega) (by clear * - hs2010924; omega)
    have A2011045 := loc2t (s 6 + q)
    have w2011046 := Wc (s 6) (s 6 + q) (by ring)
    have w2011047 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2011048 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011045 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2010924; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j7 p7 g7 w2011046 hR; omega); (next => clear * - j7 p7 g7 w2011046 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p6 p8 g1 g2 g5 g8 w2010922 w2010923 l2011043 l2011044 w2011046 w2011047 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w2011046 hR; omega); (next => clear * - j7 j8 p6 p7 p8 p0 g7 g8 w2010923 l2011044 w2011046 w2011047 hR; omega); (next => clear * - j0 j7 j8 j9 k9 p7 p8 p9 p0 g7 g8 w2010922 l2011043 w2011046 hR; omega)
    clear A2011045
    have l2011049 := L6 (0) (s 6 + q) (by clear * - hs2011048; omega) (by clear * - hs2011048; omega)
    have l2011050 := L6 (0) (s 6 + q - 1) (by clear * - hs2011048; omega) (by clear * - hs2011048; omega)
    have A2011051 := loc2t (s 1 + q)
    have w2011052 := Wc (s 1) (s 1 + q) (by ring)
    have w2011053 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2011054 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs2010924 hs2011048; omega
    clear A2011051
    have l2011055 := L6 (0) (s 1 + q) (by clear * - hs2011054; omega) (by clear * - hs2011054; omega)
    have l2011056 := L6 (0) (s 1 + q - 1) (by clear * - hs2011054; omega) (by clear * - hs2011054; omega)
    have A2011057 := loc2t (s 2 + q)
    have w2011058 := Wc (s 2) (s 2 + q) (by ring)
    have w2011059 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011057 (by clear * - m1 hs2011054; omega) (by clear * - m2 m3 m4 m5 hs2011048; omega); clear * - j1 j2 p1 p2 g1 g2 w2010922 l2011043 w2011058 hR; omega)
theorem sub3008917 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3008918 := loc2t (s 0 + q)
  have w3008919 := Wc (s 0) (s 0 + q) (by ring)
  have w3008920 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3008921 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008918 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g8 g9 w3008920 hR; omega); (next => clear * - j1 p1 g1 w3008919 hR; omega); (next => clear * - j1 p1 g1 w3008919 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w3008919 w3008920 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008919 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w3008919 w3008920 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3008919 w3008920 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w3008919 w3008920 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w3008919 w3008920 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3008920 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w3008919 w3008920 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g7 w3008919 w3008920 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3008919 w3008920 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g7 g8 w3008919 w3008920 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 g8 w3008919 w3008920 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g7 g8 g9 w3008919 hR; omega)
  clear A3008918
  rcases hs3008921 with hs3008921 | hs3008921 | hs3008921
  ·
    have l3008922 := L3 (0) (s 0 + q) (by clear * - hs3008921; omega) (by clear * - m3 hs3008921; omega)
    have l3008923 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3008921; omega) (by clear * - hs3008921; omega)
    have A3008924 := loc2t (s 3 + q)
    have w3008925 := Wc (s 3) (s 3 + q) (by ring)
    have w3008926 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3008927 : s 3 + q = (s 6 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008924 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3008921; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008922 w3008926 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008922 w3008926 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008922 w3008925 w3008926 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w3008919 l3008922 w3008926 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008922 w3008925 w3008926 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008922 w3008925 w3008926 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 g1 g2 g7 w3008919 l3008922 w3008925 w3008926 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008922 w3008925 w3008926 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p3 p8 g1 g2 g8 w3008919 l3008922 w3008925 w3008926 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008922 w3008925 w3008926 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3008919 w3008920 l3008922 l3008923 w3008925 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3008919 w3008920 l3008922 l3008923 w3008925 hR; omega)
    clear A3008924
    have l3008928 := L6 (0) (s 3 + q) (by clear * - hs3008927; omega) (by clear * - m6 hs3008927; omega)
    have l3008929 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs3008927; omega) (by clear * - hs3008927; omega)
    have A3008930 := loc2t (s 2 + q)
    have w3008931 := Wc (s 2) (s 2 + q) (by ring)
    have w3008932 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3008933 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008930 (by clear * - m0 m1 hs3008921; omega) (by clear * - m2 hs3008927; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w3008919 l3008922 w3008931 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 g1 g2 g4 w3008919 l3008922 w3008931 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 g1 g2 g4 w3008919 l3008922 w3008931 hR; omega); (next => clear * - j1 j4 p1 p2 p4 g1 g4 w3008919 l3008922 w3008932 hR; omega); (next => clear * - hR; omega)
    clear A3008930
    have l3008934 := L5 (0) (s 2 + q) (by clear * - hs3008933; omega) (by clear * - hs3008933; omega)
    have l3008935 := L5 (0) (s 2 + q - 1) (by clear * - hs3008933; omega) (by clear * - hs3008933; omega)
    have A3008936 := loc2t (s 6 + q)
    have w3008937 := Wc (s 6) (s 6 + q) (by ring)
    have w3008938 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008936 (by clear * - hA m3 m4 hs3008921 hs3008927 hs3008933; omega) (by clear * - m6 m7 m8 m9 hlast hs3008921; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w3008926 l3008929 w3008938 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w3008926 l3008929 w3008938 hR; omega); (next => clear * - j7 j8 j9 p2 p3 p7 p8 p9 p0 g7 g8 g9 w3008920 l3008923 w3008926 l3008929 w3008932 l3008935 w3008937 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008919 l3008922 w3008925 l3008928 w3008937 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008919 l3008922 w3008925 l3008928 w3008937 hR; omega))
  ·
    have l3008939 := L4 (0) (s 0 + q) (by clear * - hs3008921; omega) (by clear * - m4 hs3008921; omega)
    have l3008940 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3008921; omega) (by clear * - hs3008921; omega)
    have A3008941 := loc2t (s 4 + q)
    have w3008942 := Wc (s 4) (s 4 + q) (by ring)
    have w3008943 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3008944 : s 4 + q = (s 6 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008941 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3008921; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k6 p4 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3008919 w3008920 l3008939 l3008940 w3008943 hR; omega); (next => clear * - j5 p5 g5 w3008942 hR; omega); (next => clear * - j5 p5 g5 w3008942 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 j9 p4 p7 p8 p9 p0 g7 g8 g9 w3008920 l3008940 w3008943 hR; omega); (next => clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w3008919 w3008920 l3008939 l3008940 w3008942 w3008943 hR; omega); (next => clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3008920 l3008940 w3008943 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g5 g7 g8 w3008919 w3008920 l3008939 l3008940 w3008942 w3008943 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 g5 g7 g8 w3008919 w3008920 l3008939 l3008940 w3008942 w3008943 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w3008919 w3008920 l3008939 l3008940 w3008942 w3008943 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 p5 p6 p7 p8 p9 p0 g5 g7 g8 g9 w3008919 l3008939 w3008942 hR; omega)
    clear A3008941
    have l3008945 := L6 (0) (s 4 + q) (by clear * - hs3008944; omega) (by clear * - m6 hs3008944; omega)
    have l3008946 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs3008944; omega) (by clear * - hs3008944; omega)
    have A3008947 := loc2t (s 3 + q)
    have w3008948 := Wc (s 3) (s 3 + q) (by ring)
    have w3008949 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3008950 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008947 (by clear * - m0 m1 m2 hs3008921; omega) (by clear * - m3 hs3008944; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008939 w3008949 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008919 l3008939 w3008949 hR; omega); (next => clear * - hR; omega)
    clear A3008947
    have l3008951 := L5 (0) (s 3 + q) (by clear * - hs3008950; omega) (by clear * - hs3008950; omega)
    have l3008952 := L5 (0) (s 3 + q - 1) (by clear * - hs3008950; omega) (by clear * - hs3008950; omega)
    have A3008953 := loc2t (s 6 + q)
    have w3008954 := Wc (s 6) (s 6 + q) (by ring)
    have w3008955 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008953 (by clear * - hA m0 m1 m2 hs3008921 hs3008944 hs3008950; omega) (by clear * - m6 m7 m8 m9 hlast hs3008921; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w3008949 l3008952 w3008955 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w3008949 l3008952 w3008955 hR; omega); (next => clear * - j7 j8 j9 p4 p6 p7 p8 p9 p0 g7 g8 g9 w3008920 l3008940 w3008943 l3008946 w3008954 w3008955 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008919 l3008939 w3008942 l3008945 w3008954 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008919 l3008939 w3008942 l3008945 w3008954 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3008920 l3008940 w3008954 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3008920 l3008940 w3008954 hR; omega))
  ·
    have l3008956 := L6 (0) (s 0 + q) (by clear * - hs3008921; omega) (by clear * - m6 hs3008921; omega)
    have l3008957 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3008921; omega) (by clear * - hs3008921; omega)
    have A3008958 := loc2t (s 6 + q)
    have w3008959 := Wc (s 6) (s 6 + q) (by ring)
    have w3008960 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008958 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3008921; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 j8 j9 p6 p7 p8 p9 p0 g7 g8 g9 w3008920 l3008957 w3008960 hR; omega); (next => clear * - j7 p7 g7 w3008959 hR; omega); (next => clear * - j7 p7 g7 w3008959 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p6 p8 g1 g2 g5 g8 w3008919 w3008920 l3008956 l3008957 w3008959 w3008960 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w3008959 hR; omega); (next => clear * - j7 j8 p6 p7 p8 p0 g7 g8 w3008920 l3008957 w3008959 w3008960 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 g7 g8 g9 w3008959 hR; omega))
theorem sub5164 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A5165 := loc2t (s 0 + q)
  have w5166 := Wc (s 0) (s 0 + q) (by ring)
  have w5167 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5168 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5165 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w5166 hR; omega); (next => clear * - j1 p1 g1 w5166 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w5166 w5167 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w5166 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w5166 w5167 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w5166 w5167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w5166 w5167 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w5166 w5167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w5166 w5167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j8 j9 k3 k4 p1 p2 p3 p4 p5 p6 p8 p9 p0 g1 g2 g5 g6 g8 g9 w5166 w5167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 w5166 w5167 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w5166 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w5166 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A5165
  rcases hs5168 with hs5168 | hs5168 | hs5168 | hs5168 | hs5168 | hs5168
  ·
    have l5169 := L0 (0) (s 0 + q) (by clear * - hs5168; omega) (by clear * - hs5168; omega)
    have l5170 := L0 (0) (s 0 + q - 1) (by clear * - hs5168; omega) (by clear * - hs5168; omega)
    have A5171 := loc2t (s 6 + q)
    have w5172 := Wc (s 6) (s 6 + q) (by ring)
    have w5173 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5174 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by have hR := rT_14_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5171 (by clear * - hs5168; omega) (by clear * - m6 m7 m8 m9 hlast hs5168; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w5173 hR; omega); (next => clear * - j6 g6 w5173 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w5172 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w5172 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 p0 g1 g2 g5 g6 w5167 l5170 w5172 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 p0 g1 g2 g5 g6 w5167 l5170 w5172 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w5167 l5170 w5172 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 w5167 l5170 w5173 hR; omega)
    clear A5171
    have l5175 := L7 (0) (s 6 + q) (by clear * - hs5174; omega) (by clear * - hs5174; omega)
    have l5176 := L7 (0) (s 6 + q - 1) (by clear * - hs5174; omega) (by clear * - hs5174; omega)
    have A5177 := loc2t (s 1 + q)
    have w5178 := Wc (s 1) (s 1 + q) (by ring)
    have w5179 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5177 (by clear * - hA m8 m9 hlast hs5168 hs5174; omega) (by clear * - m1 m2 m3 m4 m5 hs5174; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p2 p3 p4 p5 p6 g1 g2 g5 g6 w5167 l5170 w5179 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p2 p3 p4 p5 p6 g1 g2 g5 g6 w5167 l5170 w5179 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p2 p3 p4 p5 p6 g1 g2 g5 g6 w5167 l5170 w5172 l5175 w5179 hR; omega))
  ·
    have l5180 := L3 (0) (s 0 + q) (by clear * - hs5168; omega) (by clear * - m3 hs5168; omega)
    have l5181 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5168; omega) (by clear * - hs5168; omega)
    have A5182 := loc2t (s 3 + q)
    have w5183 := Wc (s 3) (s 3 + q) (by ring)
    have w5184 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5182 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs5168; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5166 l5180 w5184 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5166 l5180 w5184 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5166 l5180 w5183 w5184 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w5166 l5180 w5184 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5166 l5180 w5183 w5184 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w5166 l5180 w5183 w5184 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5166 l5180 w5183 w5184 hR; omega); (next => clear * - j1 j2 j8 j9 p1 p2 p8 p9 p0 g1 g2 g8 g9 w5166 w5167 l5180 l5181 w5183 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5166 l5180 w5183 w5184 hR; omega); (next => clear * - j1 j2 j9 p1 p2 p9 p0 g1 g2 g9 w5166 w5167 l5180 l5181 w5183 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5166 l5180 w5183 w5184 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w5166 w5167 l5180 l5181 w5183 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w5166 w5167 l5180 l5181 w5183 hR; omega))
  ·
    have l5185 := L4 (0) (s 0 + q) (by clear * - hs5168; omega) (by clear * - m4 hs5168; omega)
    have l5186 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs5168; omega) (by clear * - hs5168; omega)
    have A5187 := loc2u (s 4 - q)
    have w5188 := Wc (s 4 - q) (s 4) (by ring)
    have w5189 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs5190 : s 4 - q = (s 0 + 0 * K) := by clear * - hs5168; omega
    clear A5187
    have l5191 := L0 (0) (s 4 - q) (by clear * - hs5168; omega) (by clear * - m0 hs5168; omega)
    have l5192 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs5168; omega) (by clear * - hs5168; omega)
    have A5193 := loc2t (s 4 + q)
    have w5194 := Wc (s 4) (s 4 + q) (by ring)
    have w5195 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5196 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5193 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs5168; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w5194 hR; omega); (next => clear * - j5 p5 g5 w5194 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w5194 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w5194 hR; omega); (next => clear * - j7 j8 j9 p4 p7 p8 p9 p0 g7 g8 g9 w5167 l5186 w5195 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w5166 l5185 w5194 hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w5166 w5167 l5185 l5186 w5194 hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p9 p0 g1 g2 g9 w5166 w5167 l5185 l5186 w5194 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
    clear A5193
    rcases hs5196 with hs5196 | hs5196 | hs5196
    ·
      have l5197 := L4 (0) (s 4 + q) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
      have l5198 := L4 (0) (s 4 + q - 1) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
      have A5199 := loc2t (s 1 + q)
      have w5200 := Wc (s 1) (s 1 + q) (by ring)
      have w5201 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs5202 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs5168 hs5196; omega
      clear A5199
      have l5203 := L4 (0) (s 1 + q) (by clear * - hs5202; omega) (by clear * - hs5202; omega)
      have l5204 := L4 (0) (s 1 + q - 1) (by clear * - hs5202; omega) (by clear * - hs5202; omega)
      have A5205 := loc2t (s 2 + q)
      have w5206 := Wc (s 2) (s 2 + q) (by ring)
      have w5207 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5205 (by clear * - m1 hs5202; omega) (by clear * - m2 m3 hs5196; omega); clear * - j1 j2 p1 p2 g1 g2 w5166 l5185 w5206 hR; omega)
    ·
      have l5208 := L9 (0) (s 4 + q) (by clear * - hs5196; omega) (by clear * - hq1 hs5168; omega)
      have l5209 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs5196; omega) (by clear * - hs5196; omega)
      have A5210 := loc2t (s 6 + q)
      have w5211 := Wc (s 6) (s 6 + q) (by ring)
      have w5212 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5210 (by clear * - m4 m5 hs5196; omega) (by clear * - m6 m7 m8 m9 hlast hs5168; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w5194 l5208 w5211 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w5166 l5185 w5211 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k3 p1 p2 p3 p5 p6 p0 g1 g2 g5 w5167 l5186 w5194 l5208 w5212 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w5194 l5208 w5212 hR; omega); (next => clear * - j0 j2 j3 j5 j6 k3 p2 p3 p5 p6 p0 g2 g5 g6 w5166 w5167 l5185 l5186 w5194 l5208 w5211 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p3 p7 p8 p9 p0 g7 g8 g9 w5166 w5167 l5185 l5186 w5194 l5208 w5211 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p3 p7 p8 p9 p0 g7 g8 g9 w5166 w5167 l5185 l5186 w5194 l5208 w5211 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p0 g1 g2 g6 w5166 w5167 l5185 l5186 w5194 l5208 w5211 w5212 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w5167 l5186 w5194 l5208 w5211 hR; omega))
    ·
      have l5213 := L9 (0) (s 4 + q) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
      have l5214 := L9 (0) (s 4 + q - 1) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
      have A5215 := loc2t (s 6 + q)
      have w5216 := Wc (s 6) (s 6 + q) (by ring)
      have w5217 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5215 (by clear * - m4 m5 hs5196; omega) (by clear * - hq1 m6 m7 m8 hs5196; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w5194 l5213 w5216 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w5166 l5185 w5216 hR; omega); (next => clear * - j0 j1 j2 j3 j5 k3 p1 p2 p3 p5 p6 p0 g1 g2 g5 w5167 l5186 w5194 l5213 w5217 hR; omega); (next => clear * - j0 j5 p5 p6 p0 g0 g5 w5194 l5213 w5217 hR; omega); (next => clear * - j0 j2 j3 j5 j6 k3 p2 p3 p5 p6 p0 g2 g5 g6 w5166 w5167 l5185 l5186 w5194 l5213 w5216 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p3 p7 p8 p9 p0 g7 g8 g9 w5166 w5167 l5185 l5186 w5194 l5213 w5216 hR; omega); (next => clear * - j0 j3 j7 j8 j9 k3 p3 p7 p8 p9 p0 g7 g8 g9 w5166 w5167 l5185 l5186 w5194 l5213 w5216 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p0 g1 g2 g6 w5166 w5167 l5185 l5186 w5194 l5213 w5216 w5217 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w5167 l5186 w5194 l5213 w5216 hR; omega))
  ·
    have l5218 := L4 (0) (s 0 + q) (by clear * - hs5168; omega) (by clear * - hs5168; omega)
    have l5219 := L4 (0) (s 0 + q - 1) (by clear * - hs5168; omega) (by clear * - hs5168; omega)
    have A5220 := loc2t (s 6 + q)
    have w5221 := Wc (s 6) (s 6 + q) (by ring)
    have w5222 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5223 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by have hR := rT_14_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5220 (by clear * - hq1 hq2; omega) (by clear * - m6 m7 m8 m9 hlast hs5168; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j6 g6 w5222 hR; omega); (next => clear * - j6 g6 w5222 hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j8 p8 g6 g8 w5221 w5222 hR; omega); (next => clear * - j7 j8 p7 p8 g7 g8 w5221 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w5167 l5219 w5221 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w5167 l5219 w5221 hR; omega); (next => clear * - j0 j6 p0 g0 g6 w5221 w5222 hR; omega); (next => clear * - j0 j5 p5 p6 g0 g5 w5167 l5219 w5222 hR; omega); (next => clear * - j0 j5 p5 p6 g0 g5 w5167 l5219 w5222 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 k3 k4 p2 p3 p4 p5 p6 g2 g5 g6 w5166 w5167 l5218 l5219 w5221 hR; omega); (next => clear * - j0 j3 j4 j7 j8 j9 k3 k4 p3 p4 p7 p8 p9 p0 g7 g8 g9 w5166 w5167 l5218 l5219 w5221 hR; omega); (next => clear * - j0 j3 j4 j7 j8 j9 k3 k4 p3 p4 p7 p8 p9 p0 g7 g8 g9 w5166 w5167 l5218 l5219 w5221 hR; omega); (next => clear * - j3 j6 p3 g3 g6 w5221 w5222 hR; omega); (next => clear * - j0 j4 j5 j6 k4 p4 p5 p6 g5 g6 w5166 w5167 l5218 l5219 w5221 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w5221 hR; omega); (next => clear * - j5 p5 p6 g5 w5222 hR; omega)
    clear A5220
    have l5224 := L7 (0) (s 6 + q) (by clear * - hs5223; omega) (by clear * - hs5223; omega)
    have l5225 := L7 (0) (s 6 + q - 1) (by clear * - hs5223; omega) (by clear * - hs5223; omega)
    have A5226 := loc2t (s 1 + q)
    have w5227 := Wc (s 1) (s 1 + q) (by ring)
    have w5228 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5229 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5226 (by clear * - m0 hs5168; omega) (by clear * - m1 m2 m3 m5 hs5168 hs5223; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j8 j9 k3 k4 p2 p3 p4 p6 p8 p9 p0 g2 g8 g9 w5166 w5167 l5218 l5219 w5222 l5225 w5227 hR; omega); (next => clear * - j0 j5 p1 p5 g0 g5 w5167 l5219 w5228 hR; omega); (next => clear * - j0 j5 p1 p5 g0 g5 w5167 l5219 w5228 hR; omega); (next => clear * - j5 j6 p1 p5 p6 g5 g6 w5166 l5218 w5228 hR; omega); (next => clear * - j1 j6 g1 g6 w5222 l5225 w5227 w5228 hR; omega); (next => clear * - j0 j5 j6 p1 p5 p6 g0 g5 g6 w5167 l5219 w5221 l5224 w5228 hR; omega)
    clear A5226
    have l5230 := L4 (0) (s 1 + q) (by clear * - hs5229; omega) (by clear * - hs5229; omega)
    have l5231 := L4 (0) (s 1 + q - 1) (by clear * - hs5229; omega) (by clear * - hs5229; omega)
    have A5232 := loc2t (s 2 + q)
    have w5233 := Wc (s 2) (s 2 + q) (by ring)
    have w5234 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5235 : s 2 + q = (s 5 + 0 * K) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5232 (by clear * - m0 m1 hs5168; omega) (by clear * - m2 m3 m5 hs5223 hs5229; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w5166 l5218 w5233 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 j9 p2 p6 p8 p9 p0 g0 g8 g9 w5166 l5218 w5222 l5225 w5227 l5230 w5234 hR; omega); (next => clear * - j0 j8 j9 p2 p6 p8 p9 p0 g0 g8 g9 w5166 l5218 w5222 l5225 w5227 l5230 w5234 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w5227 l5230 w5234 hR; omega); (next => clear * - j2 j6 g2 g6 w5222 l5225 w5233 w5234 hR; omega); (next => clear * - j0 j8 j9 p2 p8 p9 p0 g0 g8 g9 w5166 l5218 w5227 l5230 w5234 hR; omega)
    clear A5232
    have l5236 := L5 (0) (s 2 + q) (by clear * - hs5235; omega) (by clear * - m5 hs5235; omega)
    have l5237 := L4 (0) (s 2 + q - 1) (by clear * - m0 m1 hs5168; omega) (by clear * - hs5235; omega)
    have A5238 := loc2t (s 3 + q)
    have w5239 := Wc (s 3) (s 3 + q) (by ring)
    have w5240 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_12_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5238 (by clear * - m2 hs5235; omega) (by clear * - m3 m5 hs5223 hs5229; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j8 j9 k4 p4 p6 p8 p9 p0 g8 g9 w5166 l5218 w5222 l5225 w5239 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w5233 l5236 w5239 hR; omega); (next => clear * - j3 j6 p3 p6 g3 g6 w5233 l5236 w5239 hR; omega); (next => clear * - j0 j4 j8 j9 k4 p4 p8 p9 p0 g8 g9 w5166 l5218 w5239 hR; omega); (next => clear * - j0 j4 j8 j9 k4 p4 p8 p9 p0 g8 g9 w5166 l5218 w5239 hR; omega))
  ·
    have l5241 := L9 (0) (s 0 + q) (by clear * - hs5168; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega)
    have l5242 := L8 (0) (s 0 + q - 1) (by clear * - m8 hs5168; omega) (by clear * - hs5168; omega)
    have A5243 := loc2t (s 1 + q)
    have w5244 := Wc (s 1) (s 1 + q) (by ring)
    have w5245 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5246 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs5168; omega
    clear A5243
    have l5247 := L9 (0) (s 1 + q) (by clear * - hs5246; omega) (by clear * - hs5246; omega)
    have l5248 := L9 (0) (s 1 + q - 1) (by clear * - hs5246; omega) (by clear * - hs5246; omega)
    have A5249 := loc2t (s 2 + q)
    have w5250 := Wc (s 2) (s 2 + q) (by ring)
    have w5251 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5249 (by clear * - m1 hs5246; omega) (by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hs5168; omega); clear * - j1 j2 p1 p2 g1 g2 w5166 l5241 w5250 hR; omega)
  ·
    have l5252 := L9 (0) (s 0 + q) (by clear * - hs5168; omega) (by clear * - hs5168; omega)
    have l5253 := L9 (0) (s 0 + q - 1) (by clear * - hs5168; omega) (by clear * - hs5168; omega)
    have A5254 := loc2t (s 1 + q)
    have w5255 := Wc (s 1) (s 1 + q) (by ring)
    have w5256 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5257 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs5168; omega
    clear A5254
    have l5258 := L9 (0) (s 1 + q) (by clear * - hs5257; omega) (by clear * - hs5257; omega)
    have l5259 := L9 (0) (s 1 + q - 1) (by clear * - hs5257; omega) (by clear * - hs5257; omega)
    have A5260 := loc2t (s 2 + q)
    have w5261 := Wc (s 2) (s 2 + q) (by ring)
    have w5262 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5260 (by clear * - m0 m1 hs5168; omega) (by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hs5168; omega); clear * - j1 j2 p1 p2 g1 g2 w5166 l5252 w5261 hR; omega)
theorem sub1019039 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018989 : s 0 + q = (s 4 + 0 * K))
    (hs1019036 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018987 := Wc (s 0) (s 0 + q) (by ring)
  have w1018988 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1019030 := L4 (0) (s 0 + q) (by clear * - hs1018989; omega) (by clear * - m4 hs1018989; omega)
  have l1019031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018989; omega) (by clear * - hs1018989; omega)
  have w1019034 := Wc (s 4 - q) (s 4) (by ring)
  have w1019035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1019037 := L0 (0) (s 4 - q) (by clear * - hs1018989; omega) (by clear * - m0 hs1018989; omega)
  have l1019038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018989; omega) (by clear * - hs1018989; omega)
  have A1019040 := loc2u (s 0 - q)
  have w1019041 := Wc (s 0 - q) (s 0) (by ring)
  have w1019042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1019043 : s 0 - q = (s 7 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019040 (by clear * - hq1 hs1018989; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1018987 l1019030 w1019042 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1019041 w1019042 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1019041 w1019042 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1018987 l1019030 w1019041 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1018987 l1019030 w1019041 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 w1019041 w1019042 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1019042 hR; omega); (next => clear * - j9 p9 p0 g9 w1019042 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g9 w1019041 hR; omega)
  clear A1019040
  rcases hs1019043 with hs1019043 | hs1019043
  ·
    have l1019044 := L7 (-1) (s 0 - q) (by clear * - hs1019043; omega) (by clear * - m7 hs1019043; omega)
    have l1019045 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs1019043; omega) (by clear * - hs1019043; omega)
    have A1019046 := loc2t (s 7 + q)
    have w1019047 := Wc (s 7) (s 7 + q) (by ring)
    have w1019048 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1019049 : s 7 + q = (s 0 + 1 * K) := by clear * - hs1019043; omega
    clear A1019046
    have l1019050 := L0 (1) (s 7 + q) (by clear * - hs1019043; omega) (by clear * - m0 hs1019043; omega)
    have l1019051 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs1019043; omega) (by clear * - hs1019043; omega)
    have A1019052 := loc2t (s 8 + q)
    have w1019053 := Wc (s 8) (s 8 + q) (by ring)
    have w1019054 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1019055 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019052 (by clear * - m7 hs1019043; omega) (by clear * - m8 m9 hlast hs1018989; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w1019041 l1019044 w1019053 hR; omega); (next => clear * - j1 j8 p1 p8 g1 g8 w1019041 l1019044 w1019053 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p8 g1 g2 g8 w1019041 l1019044 w1019053 hR; omega); (next => clear * - j1 j2 p1 p2 p8 g1 g2 w1019041 l1019044 w1019054 hR; omega); (next => clear * - j1 j2 p1 p2 p8 g1 g2 w1019041 l1019044 w1019054 hR; omega); (next => clear * - j0 j1 j2 j3 j8 k3 p1 p2 p3 p8 g1 g2 g8 w1018988 l1019031 w1019041 l1019044 w1019053 hR; omega)
    clear A1019052
    have l1019056 := L0 (1) (s 8 + q) (by clear * - hs1019055; omega) (by clear * - hs1019055; omega)
    have l1019057 := L0 (1) (s 8 + q - 1) (by clear * - hs1019055; omega) (by clear * - hs1019055; omega)
    have A1019058 := loc2t (s 9 + q)
    have w1019059 := Wc (s 9) (s 9 + q) (by ring)
    have w1019060 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1019061 : s 9 + q = (s 1 + 1 * K) := by have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019058 (by clear * - m8 hs1019055; omega) (by clear * - m9 hlast hs1018989; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 p0 g1 g2 g5 g6 w1019042 l1019045 w1019059 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1019041 l1019044 w1019060 hR; omega); (next => clear * - j1 j8 p1 p8 p9 g1 g8 w1019041 l1019044 w1019060 hR; omega); (next => clear * - j1 j2 p1 p2 p9 g1 g2 w1019053 l1019056 w1019060 hR; omega); (next => clear * - j1 j2 p1 p2 p9 g1 g2 w1019053 l1019056 w1019060 hR; omega); (next => clear * - j0 j1 j2 j3 j8 k3 p1 p2 p3 p8 p9 g1 g2 g8 w1018988 l1019031 w1019041 l1019044 w1019060 hR; omega)
    clear A1019058
    have l1019062 := L1 (1) (s 9 + q) (by clear * - hs1019061; omega) (by clear * - m1 hs1019061; omega)
    have l1019063 := L0 (1) (s 9 + q - 1) (by clear * - m7 m8 hs1019049; omega) (by clear * - hs1019061; omega)
    have A1019064 := loc2u (s 1 - q)
    have w1019065 := Wc (s 1 - q) (s 1) (by ring)
    have w1019066 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1019067 : s 1 - q = (s 9 - 1 * K) := by clear * - hs1019061; omega
    clear A1019064
    have l1019068 := L9 (-1) (s 1 - q) (by clear * - hs1019061; omega) (by clear * - m9 hlast hs1019061; omega)
    have l1019069 := L8 (-1) (s 1 - q - 1) (by clear * - hs1019055; omega) (by clear * - hs1019067; omega)
    have A1019070 := loc2u (s 2 - q)
    have w1019071 := Wc (s 2 - q) (s 2) (by ring)
    have w1019072 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1019073 : ((s 9 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 m3 hs1018989 hs1019061; omega
    clear A1019070
    have l1019074 := L9 (-1) (s 2 - q) (by clear * - hs1019073; omega) (by clear * - hs1019073; omega)
    have l1019075 := L9 (-1) (s 2 - q - 1) (by clear * - hs1019073; omega) (by clear * - hs1019073; omega)
    have A1019076 := loc2u (s 3 - q)
    have w1019077 := Wc (s 3 - q) (s 3) (by ring)
    have w1019078 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1019079 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by clear * - m1 m2 m3 hs1018989 hs1019061; omega
    clear A1019076
    have l1019080 := L9 (-1) (s 3 - q) (by clear * - hs1019079; omega) (by clear * - hs1019079; omega)
    have l1019081 := L9 (-1) (s 3 - q - 1) (by clear * - hs1019079; omega) (by clear * - hs1019079; omega)
    have A1019082 := loc2t (s 4 + q)
    have w1019083 := Wc (s 4) (s 4 + q) (by ring)
    have w1019084 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1019085 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019082 (by clear * - hA m1 m2 m3 hs1018989 hs1019043 hs1019055; omega) (by clear * - m4 m5 m6 hs1019043; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 j8 p1 p2 p4 p8 p0 g1 g2 g8 w1018988 l1019031 w1019041 l1019044 w1019071 l1019074 w1019084 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 l1019030 w1019071 l1019074 w1019083 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 l1019030 w1019071 l1019074 w1019083 hR; omega)
    clear A1019082
    rcases hs1019085 with hs1019085 | hs1019085
    ·
      have l1019086 := L7 (0) (s 4 + q) (by clear * - hs1019085; omega) (by clear * - hs1019085; omega)
      have l1019087 := L7 (0) (s 4 + q - 1) (by clear * - hs1019085; omega) (by clear * - hs1019085; omega)
      have A1019088 := loc2t (s 1 + q)
      have w1019089 := Wc (s 1) (s 1 + q) (by ring)
      have w1019090 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1019091 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 hs1018989 hs1019043 hs1019055 hs1019085; omega
      clear A1019088
      have l1019092 := L7 (0) (s 1 + q) (by clear * - hs1019091; omega) (by clear * - hs1019091; omega)
      have l1019093 := L7 (0) (s 1 + q - 1) (by clear * - hs1019091; omega) (by clear * - hs1019091; omega)
      have A1019094 := loc2t (s 2 + q)
      have w1019095 := Wc (s 2) (s 2 + q) (by ring)
      have w1019096 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019094 (by clear * - m1 hs1019091; omega) (by clear * - m2 m3 hs1019085; omega); clear * - j1 j2 p1 p2 g1 g2 w1019041 l1019044 w1019095 hR; omega)
    ·
      have l1019097 := L8 (0) (s 4 + q) (by clear * - hs1019085; omega) (by clear * - m8 hs1019085; omega)
      have l1019098 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1019085; omega) (by clear * - hs1019085; omega)
      have A1019099 := loc2t (s 1 + q)
      have w1019100 := Wc (s 1) (s 1 + q) (by ring)
      have w1019101 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1019102 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by have hR := rT_15_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019099 (by clear * - hA hs1018989 hs1019043 hs1019055 hs1019085; omega) (by clear * - m1 m2 m3 hs1019085; omega); rcases hR with hR | hR; (next => clear * - j1 j2 p2 p0 g1 g2 w1019042 l1019045 w1019071 l1019074 w1019101 hR; omega); (next => clear * - hR; omega)
      clear A1019099
      have l1019103 := L7 (0) (s 1 + q) (by clear * - hs1019102; omega) (by clear * - hs1019102; omega)
      have l1019104 := L7 (0) (s 1 + q - 1) (by clear * - hs1019102; omega) (by clear * - hs1019102; omega)
      have A1019105 := loc2t (s 2 + q)
      have w1019106 := Wc (s 2) (s 2 + q) (by ring)
      have w1019107 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019105 (by clear * - m1 hs1019102; omega) (by clear * - m2 m3 hs1019085; omega); clear * - j1 j2 p1 p2 g1 g2 w1019041 l1019044 w1019106 hR; omega)
  ·
    have l1019108 := L8 (-1) (s 0 - q) (by clear * - hs1019043; omega) (by clear * - m8 hs1019043; omega)
    have l1019109 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1019043; omega) (by clear * - hs1019043; omega)
    have A1019110 := loc2t (s 4 + q)
    have w1019111 := Wc (s 4) (s 4 + q) (by ring)
    have w1019112 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1019113 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019110 (by clear * - hA m0 m1 m2 m3 hs1018989 hs1019043; omega) (by clear * - m4 m5 m6 m7 hs1019043; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k3 p1 p2 p3 p4 p9 p0 g1 g2 g9 w1018987 l1019030 w1019111 w1019112 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1018987 l1019030 w1019111 hR; omega)
    clear A1019110
    have l1019114 := L8 (0) (s 4 + q) (by clear * - hs1019113; omega) (by clear * - hs1019113; omega)
    have l1019115 := L8 (0) (s 4 + q - 1) (by clear * - hs1019113; omega) (by clear * - hs1019113; omega)
    have A1019116 := loc2t (s 7 + q)
    have w1019117 := Wc (s 7) (s 7 + q) (by ring)
    have w1019118 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1019119 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019116 (by clear * - m4 m5 m6 hs1019113; omega) (by clear * - m7 hs1019043; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1019111 l1019114 w1019118 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w1019111 l1019114 w1019118 hR; omega); (next => clear * - hR; omega)
    clear A1019116
    have l1019120 := L9 (0) (s 7 + q) (by clear * - hs1019119; omega) (by clear * - hs1019119; omega)
    have l1019121 := L9 (0) (s 7 + q - 1) (by clear * - hs1019119; omega) (by clear * - hs1019119; omega)
    have A1019122 := loc2t (s 8 + q)
    have w1019123 := Wc (s 8) (s 8 + q) (by ring)
    have w1019124 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1019125 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1019043; omega
    clear A1019122
    have l1019126 := L0 (1) (s 8 + q) (by clear * - hs1019043; omega) (by clear * - m0 hs1019043; omega)
    have l1019127 := L9 (0) (s 8 + q - 1) (by clear * - m7 hs1019119; omega) (by clear * - hs1019125; omega)
    have A1019128 := loc2u (s 3 - q)
    have w1019129 := Wc (s 3 - q) (s 3) (by ring)
    have w1019130 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1019131 : ((s 9 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019128 (by clear * - m0 m1 m2 hs1019043; omega) (by clear * - m3 hs1018989; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019041 l1019108 w1019130 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019041 l1019108 w1019130 hR; omega); (next => clear * - hR; omega)
    clear A1019128
    have l1019132 := L9 (-1) (s 3 - q) (by clear * - hs1019131; omega) (by clear * - hs1019131; omega)
    have l1019133 := L9 (-1) (s 3 - q - 1) (by clear * - hs1019131; omega) (by clear * - hs1019131; omega)
    have A1019134 := loc2t (s 3 + q)
    have w1019135 := Wc (s 3) (s 3 + q) (by ring)
    have w1019136 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_18_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019134 (by clear * - hA hs1018989 hs1019043 hs1019113 hs1019131; omega) (by clear * - m3 hs1019113; omega); clear * - j1 j2 p1 p2 p3 g1 g2 w1019041 l1019108 w1019136 hR; omega)

theorem sub1019032 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1018989 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1018987 := Wc (s 0) (s 0 + q) (by ring)
  have w1018988 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1019030 := L4 (0) (s 0 + q) (by clear * - hs1018989; omega) (by clear * - m4 hs1018989; omega)
  have l1019031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018989; omega) (by clear * - hs1018989; omega)
  have A1019033 := loc2u (s 4 - q)
  have w1019034 := Wc (s 4 - q) (s 4) (by ring)
  have w1019035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1019036 : s 4 - q = (s 0 + 0 * K) := by clear * - hs1018989; omega
  clear A1019033
  have l1019037 := L0 (0) (s 4 - q) (by clear * - hs1018989; omega) (by clear * - m0 hs1018989; omega)
  have l1019038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1018989; omega) (by clear * - hs1018989; omega)
  exact sub1019039 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018989 hs1019036

theorem sub1018985 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1018986 := loc2t (s 0 + q)
  have w1018987 := Wc (s 0) (s 0 + q) (by ring)
  have w1018988 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1018989 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018986 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g9 w1018988 hR; omega); (next => clear * - j1 p1 g1 w1018987 hR; omega); (next => clear * - j1 p1 g1 w1018987 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w1018987 w1018988 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w1018987 w1018988 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k8 p5 p6 p7 p8 p9 p0 g5 g6 g9 w1018987 w1018988 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1018987 w1018988 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1018987 w1018988 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1018987 w1018988 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w1018987 w1018988 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 w1018987 w1018988 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1018988 hR; omega); (next => clear * - j9 p9 p0 g9 w1018988 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g9 w1018987 hR; omega)
  clear A1018986
  rcases hs1018989 with hs1018989 | hs1018989 | hs1018989 | hs1018989
  ·
    have l1018990 := L3 (0) (s 0 + q) (by clear * - hs1018989; omega) (by clear * - m3 hs1018989; omega)
    have l1018991 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1018989; omega) (by clear * - hs1018989; omega)
    have A1018992 := loc2u (s 3 - q)
    have w1018993 := Wc (s 3 - q) (s 3) (by ring)
    have w1018994 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs1018995 : s 3 - q = (s 0 + 0 * K) := by clear * - hs1018989; omega
    clear A1018992
    have l1018996 := L0 (0) (s 3 - q) (by clear * - hs1018989; omega) (by clear * - m0 hs1018989; omega)
    have l1018997 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs1018989; omega) (by clear * - hs1018989; omega)
    have A1018998 := loc2t (s 3 + q)
    have w1018999 := Wc (s 3) (s 3 + q) (by ring)
    have w1019000 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019001 : s 3 + q = (s 7 + 0 * K) ∨ s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1018998 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1018989; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1018990 w1019000 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1018990 w1019000 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1018990 w1018999 w1019000 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w1018987 l1018990 w1019000 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1018990 w1018999 w1019000 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w1018987 l1018990 w1018999 w1019000 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1018990 w1018999 w1019000 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1018990 w1018999 w1019000 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1018990 w1018999 w1019000 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1018987 w1018988 l1018990 l1018991 w1018999 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1018987 w1018988 l1018990 l1018991 w1018999 hR; omega)
    clear A1018998
    rcases hs1019001 with hs1019001 | hs1019001
    ·
      have l1019002 := L7 (0) (s 3 + q) (by clear * - hs1019001; omega) (by clear * - m7 hs1019001; omega)
      have l1019003 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1019001; omega) (by clear * - hs1019001; omega)
      have A1019004 := loc2t (s 7 + q)
      have w1019005 := Wc (s 7) (s 7 + q) (by ring)
      have w1019006 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1019007 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019004 (by clear * - hA m3 m4 m5 m6 hs1018989 hs1019001; omega) (by clear * - m7 m8 m9 hlast hs1018989; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w1019000 l1019003 w1019006 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w1019000 l1019003 w1019006 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 l1018990 w1018999 l1019002 w1019005 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 l1018990 w1018999 l1019002 w1019005 hR; omega)
      clear A1019004
      have l1019008 := L1 (1) (s 7 + q) (by clear * - hs1019007; omega) (by clear * - hs1019007; omega)
      have l1019009 := L1 (1) (s 7 + q - 1) (by clear * - hs1019007; omega) (by clear * - hs1019007; omega)
      have A1019010 := loc2t (s 8 + q)
      have w1019011 := Wc (s 8) (s 8 + q) (by ring)
      have w1019012 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019010 (by clear * - m7 hs1019007; omega) (by clear * - m8 m9 hlast hs1018989; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j8 p1 p8 g1 g8 w1018987 l1018990 w1018999 l1019002 w1019011 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p8 g1 g2 g8 w1018987 l1018990 w1018999 l1019002 w1019011 hR; omega); (next => clear * - j1 j2 p1 p2 p8 g1 g2 w1018987 l1018990 w1018999 l1019002 w1019012 hR; omega))
    ·
      have l1019013 := L8 (0) (s 3 + q) (by clear * - hs1019001; omega) (by clear * - m8 hs1019001; omega)
      have l1019014 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1019001; omega) (by clear * - hs1019001; omega)
      have A1019015 := loc2t (s 8 + q)
      have w1019016 := Wc (s 8) (s 8 + q) (by ring)
      have w1019017 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs1019018 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019015 (by clear * - hA m3 m4 m5 m6 m7 hs1018989 hs1019001; omega) (by clear * - m8 m9 hlast hs1018989; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1019000 l1019014 w1019017 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1019000 l1019014 w1019017 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 l1018990 w1018999 l1019013 w1019016 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 l1018990 w1018999 l1019013 w1019016 hR; omega)
      clear A1019015
      have l1019019 := L1 (1) (s 8 + q) (by clear * - hs1019018; omega) (by clear * - hs1019018; omega)
      have l1019020 := L1 (1) (s 8 + q - 1) (by clear * - hs1019018; omega) (by clear * - hs1019018; omega)
      have A1019021 := loc2t (s 4 + q)
      have w1019022 := Wc (s 4) (s 4 + q) (by ring)
      have w1019023 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs1019024 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019021 (by clear * - m3 hs1019001; omega) (by clear * - m4 m5 m6 m7 hs1019018; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p4 g1 g4 w1018987 l1018990 w1019016 l1019019 w1019022 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w1018987 w1018988 l1018990 l1018991 w1019022 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1018987 w1018988 l1018990 l1018991 w1019023 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1018987 w1018988 l1018990 l1018991 w1019023 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1018987 l1018990 w1019022 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1018987 l1018990 w1019022 hR; omega)
      clear A1019021
      have l1019025 := L0 (1) (s 4 + q) (by clear * - hs1019024; omega) (by clear * - hs1019024; omega)
      have l1019026 := L0 (1) (s 4 + q - 1) (by clear * - hs1019024; omega) (by clear * - hs1019024; omega)
      have A1019027 := loc2t (s 6 + q)
      have w1019028 := Wc (s 6) (s 6 + q) (by ring)
      have w1019029 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_22_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019027 (by clear * - m4 m5 hs1019024; omega) (by clear * - m6 m7 hs1019018; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w1019022 l1019025 w1019028 hR; omega); (next => clear * - j2 j7 p2 p3 p7 g2 g7 w1019000 l1019014 w1019028 hR; omega); (next => clear * - j2 j7 p2 p3 p7 g2 g7 w1019000 l1019014 w1019028 hR; omega))
  ·
    have l1019030 := L4 (0) (s 0 + q) (by clear * - hs1018989; omega) (by clear * - m4 hs1018989; omega)
    have l1019031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1018989; omega) (by clear * - hs1018989; omega)
    exact sub1019032 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1018989
  ·
    have l1019137 := L7 (0) (s 0 + q) (by clear * - hs1018989; omega) (by clear * - m7 hs1018989; omega)
    have l1019138 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs1018989; omega) (by clear * - hs1018989; omega)
    have A1019139 := loc2t (s 2 + q)
    have w1019140 := Wc (s 2) (s 2 + q) (by ring)
    have w1019141 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1019142 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019139 (by clear * - m0 m1 hs1018989; omega) (by clear * - hq1 m2 m3 m4 m5 m6 hs1018989; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1018987 l1019137 w1019140 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p8 g1 g2 g8 w1018987 l1019137 w1019140 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p8 g1 g2 g8 w1018987 l1019137 w1019140 hR; omega); (next => clear * - j1 j8 p1 p2 p8 g1 g8 w1018987 l1019137 w1019141 hR; omega); (next => clear * - hR; omega)
    clear A1019139
    have l1019143 := L9 (0) (s 2 + q) (by clear * - hs1019142; omega) (by clear * - hs1019142; omega)
    have l1019144 := L9 (0) (s 2 + q - 1) (by clear * - hs1019142; omega) (by clear * - hs1019142; omega)
    have A1019145 := loc2t (s 3 + q)
    have w1019146 := Wc (s 3) (s 3 + q) (by ring)
    have w1019147 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019148 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 m6 hs1018989 hs1019142; omega
    clear A1019145
    have l1019149 := L9 (0) (s 3 + q) (by clear * - hs1019148; omega) (by clear * - hs1019148; omega)
    have l1019150 := L9 (0) (s 3 + q - 1) (by clear * - hs1019148; omega) (by clear * - hs1019148; omega)
    have A1019151 := loc2t (s 4 + q)
    have w1019152 := Wc (s 4) (s 4 + q) (by ring)
    have w1019153 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019151 (by clear * - m2 m3 hs1019142; omega) (by clear * - hq1 m4 m5 m6 hs1018989; omega); clear * - j3 j4 p3 p4 g3 g4 w1019140 l1019143 w1019152 hR; omega)
  ·
    have l1019154 := L8 (0) (s 0 + q) (by clear * - hs1018989; omega) (by clear * - m8 hs1018989; omega)
    have l1019155 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1018989; omega) (by clear * - hs1018989; omega)
    have A1019156 := loc2t (s 3 + q)
    have w1019157 := Wc (s 3) (s 3 + q) (by ring)
    have w1019158 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019159 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019156 (by clear * - m0 m1 m2 hs1018989; omega) (by clear * - hq1 m3 m4 m5 m6 m7 hs1018989; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1019154 w1019158 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1018987 l1019154 w1019158 hR; omega); (next => clear * - hR; omega)
    clear A1019156
    have l1019160 := L9 (0) (s 3 + q) (by clear * - hs1019159; omega) (by clear * - hs1019159; omega)
    have l1019161 := L9 (0) (s 3 + q - 1) (by clear * - hs1019159; omega) (by clear * - hs1019159; omega)
    have A1019162 := loc2t (s 4 + q)
    have w1019163 := Wc (s 4) (s 4 + q) (by ring)
    have w1019164 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019162 (by clear * - m3 hs1019159; omega) (by clear * - hq1 m4 m5 m6 m7 hs1018989; omega); clear * - j3 j4 p4 g3 g4 w1019158 l1019161 w1019163 hR; omega)
theorem sub2011060 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2011061 := loc2t (s 0 + q)
  have w2011062 := Wc (s 0) (s 0 + q) (by ring)
  have w2011063 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2011064 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011061 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g8 w2011063 hR; omega); (next => clear * - j1 p1 g1 w2011062 hR; omega); (next => clear * - j1 p1 g1 w2011062 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2011062 w2011063 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011062 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w2011062 w2011063 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g6 g8 w2011062 w2011063 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2011062 w2011063 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2011062 w2011063 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w2011062 w2011063 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w2011062 w2011063 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 w2011062 w2011063 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w2011062 w2011063 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g8 w2011062 w2011063 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g8 w2011062 w2011063 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g8 w2011062 hR; omega)
  clear A2011061
  rcases hs2011064 with hs2011064 | hs2011064 | hs2011064
  ·
    have l2011065 := L3 (0) (s 0 + q) (by clear * - hs2011064; omega) (by clear * - m3 hs2011064; omega)
    have l2011066 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2011064; omega) (by clear * - hs2011064; omega)
    have A2011067 := loc2t (s 3 + q)
    have w2011068 := Wc (s 3) (s 3 + q) (by ring)
    have w2011069 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2011070 : s 3 + q = (s 7 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011067 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2011064; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011062 l2011065 w2011069 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011062 l2011065 w2011069 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011062 l2011065 w2011068 w2011069 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w2011062 l2011065 w2011069 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011062 l2011065 w2011068 w2011069 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w2011062 l2011065 w2011068 w2011069 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011062 l2011065 w2011068 w2011069 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011062 l2011065 w2011068 w2011069 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p3 p8 g1 g2 g8 w2011062 l2011065 w2011068 w2011069 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011062 l2011065 w2011068 w2011069 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2011062 w2011063 l2011065 l2011066 w2011068 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2011062 w2011063 l2011065 l2011066 w2011068 hR; omega)
    clear A2011067
    have l2011071 := L7 (0) (s 3 + q) (by clear * - hs2011070; omega) (by clear * - m7 hs2011070; omega)
    have l2011072 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs2011070; omega) (by clear * - hs2011070; omega)
    have A2011073 := loc2t (s 7 + q)
    have w2011074 := Wc (s 7) (s 7 + q) (by ring)
    have w2011075 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2011076 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011073 (by clear * - hA m3 m4 m5 m6 hs2011064 hs2011070; omega) (by clear * - m7 m8 m9 hlast hs2011064; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w2011069 l2011072 w2011075 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w2011069 l2011072 w2011075 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011062 l2011065 w2011068 l2011071 w2011074 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011062 l2011065 w2011068 l2011071 w2011074 hR; omega)
    clear A2011073
    have l2011077 := L1 (1) (s 7 + q) (by clear * - hs2011076; omega) (by clear * - hs2011076; omega)
    have l2011078 := L1 (1) (s 7 + q - 1) (by clear * - hs2011076; omega) (by clear * - hs2011076; omega)
    have A2011079 := loc2t (s 4 + q)
    have w2011080 := Wc (s 4) (s 4 + q) (by ring)
    have w2011081 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2011082 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011079 (by clear * - m3 hs2011070; omega) (by clear * - m4 m5 m6 hs2011076; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p4 g1 g4 w2011062 l2011065 w2011074 l2011077 w2011080 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2011068 l2011071 w2011080 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w2011068 l2011071 w2011080 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w2011062 w2011063 l2011065 l2011066 w2011080 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w2011062 w2011063 l2011065 l2011066 w2011081 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w2011062 w2011063 l2011065 l2011066 w2011081 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w2011062 l2011065 w2011080 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w2011062 l2011065 w2011080 hR; omega)
    clear A2011079
    have l2011083 := L0 (1) (s 4 + q) (by clear * - hs2011082; omega) (by clear * - hs2011082; omega)
    have l2011084 := L0 (1) (s 4 + q - 1) (by clear * - hs2011082; omega) (by clear * - hs2011082; omega)
    have A2011085 := loc2t (s 8 + q)
    have w2011086 := Wc (s 8) (s 8 + q) (by ring)
    have w2011087 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2011088 : s 8 + q = (s 2 + 1 * K) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011085 (by clear * - m7 hs2011076; omega) (by clear * - m8 m9 hlast hs2011064; omega); rcases hR with hR | hR | hR; (next => clear * - j2 j9 p2 p9 p0 g2 g9 w2011063 l2011066 w2011086 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p8 g1 g2 w2011062 l2011065 w2011068 l2011071 w2011087 hR; omega)
    clear A2011085
    have l2011089 := L2 (1) (s 8 + q) (by clear * - hs2011088; omega) (by clear * - m2 hs2011088; omega)
    have l2011090 := L1 (1) (s 8 + q - 1) (by clear * - m7 hs2011076; omega) (by clear * - hs2011088; omega)
    have A2011091 := loc2t (s 9 + q)
    have w2011092 := Wc (s 9) (s 9 + q) (by ring)
    have w2011093 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs2011094 : ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by clear * - m8 m9 hlast hs2011064 hs2011088; omega
    clear A2011091
    have l2011095 := L2 (1) (s 9 + q) (by clear * - hs2011094; omega) (by clear * - hs2011094; omega)
    have l2011096 := L2 (1) (s 9 + q - 1) (by clear * - hs2011094; omega) (by clear * - hs2011094; omega)
    have A2011097 := loc2u (s 0 - q)
    have w2011098 := Wc (s 0 - q) (s 0) (by ring)
    have w2011099 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011097 (by clear * - hq1 hs2011064; omega) (by clear * - hs2011082; omega); clear * - j1 j2 p1 p2 g1 g2 w2011062 w2011063 l2011065 l2011066 w2011099 hR; omega)
  ·
    have l2011100 := L4 (0) (s 0 + q) (by clear * - hs2011064; omega) (by clear * - m4 hs2011064; omega)
    have l2011101 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2011064; omega) (by clear * - hs2011064; omega)
    have A2011102 := loc2u (s 0 - q)
    have w2011103 := Wc (s 0 - q) (s 0) (by ring)
    have w2011104 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2011105 : s 0 - q = (s 7 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011102 (by clear * - hq1 hs2011064; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k7 k9 p5 p6 p7 p8 p9 p0 g5 g6 g8 w2011062 l2011100 w2011104 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w2011103 w2011104 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2011103 w2011104 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2011062 l2011100 w2011103 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2011062 l2011100 w2011103 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 w2011103 w2011104 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 g5 g6 g8 w2011062 l2011100 w2011103 w2011104 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 g5 g6 g8 w2011062 l2011100 w2011103 w2011104 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g8 w2011103 w2011104 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g8 w2011103 hR; omega)
    clear A2011102
    have l2011106 := L7 (-1) (s 0 - q) (by clear * - hs2011105; omega) (by clear * - m7 hs2011105; omega)
    have l2011107 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2011105; omega) (by clear * - hs2011105; omega)
    have A2011108 := loc2t (s 4 + q)
    have w2011109 := Wc (s 4) (s 4 + q) (by ring)
    have w2011110 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2011111 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011108 (by clear * - hA m7 m8 m9 hlast hs2011064 hs2011105; omega) (by clear * - hq1 hs2011064; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j8 p8 g4 g8 w2011109 w2011110 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w2011062 w2011063 l2011100 l2011101 w2011109 w2011110 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2011104 l2011107 w2011109 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2011104 l2011107 w2011109 hR; omega)
    clear A2011108
    have l2011112 := L7 (0) (s 4 + q) (by clear * - hs2011111; omega) (by clear * - hs2011111; omega)
    have l2011113 := L7 (0) (s 4 + q - 1) (by clear * - hs2011111; omega) (by clear * - hs2011111; omega)
    have A2011114 := loc2t (s 5 + q)
    have w2011115 := Wc (s 5) (s 5 + q) (by ring)
    have w2011116 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2011117 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011114 (by clear * - m4 hs2011111; omega) (by clear * - m5 m6 hs2011105; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j9 p6 p9 p0 g6 g9 w2011104 l2011107 w2011115 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w2011062 w2011063 l2011100 l2011101 w2011110 l2011113 w2011116 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w2011062 w2011063 l2011100 l2011101 w2011110 l2011113 w2011116 hR; omega); (next => clear * - j5 j6 p6 p0 g5 g6 w2011104 l2011107 w2011116 hR; omega)
    clear A2011114
    have l2011118 := L7 (0) (s 5 + q) (by clear * - hs2011117; omega) (by clear * - hs2011117; omega)
    have l2011119 := L7 (0) (s 5 + q - 1) (by clear * - hs2011117; omega) (by clear * - hs2011117; omega)
    have A2011120 := loc2t (s 7 + q)
    have w2011121 := Wc (s 7) (s 7 + q) (by ring)
    have w2011122 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2011123 : s 7 + q = (s 0 + 1 * K) := by clear * - hs2011105; omega
    clear A2011120
    have l2011124 := L0 (1) (s 7 + q) (by clear * - hs2011123; omega) (by clear * - m0 hs2011105; omega)
    have l2011125 := L9 (0) (s 7 + q - 1) (by clear * - m9 hlast hs2011123; omega) (by clear * - hs2011105; omega)
    have A2011126 := loc2u (s 4 - q)
    have w2011127 := Wc (s 4 - q) (s 4) (by ring)
    have w2011128 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2011129 : s 4 - q = (s 0 + 0 * K) := by clear * - hs2011064; omega
    clear A2011126
    have l2011130 := L0 (0) (s 4 - q) (by clear * - hs2011064; omega) (by clear * - m0 hs2011064; omega)
    have l2011131 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs2011064; omega) (by clear * - hs2011064; omega)
    have A2011132 := loc2u (s 7 - q)
    have w2011133 := Wc (s 7 - q) (s 7) (by ring)
    have w2011134 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs2011135 : s 7 - q = (s 3 + 0 * K) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011132 (by clear * - m4 m5 m6 hs2011064; omega) (by clear * - hs2011111; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2011062 l2011100 w2011134 hR; omega); (next => clear * - j1 j5 j6 p1 p5 p6 p7 g1 g5 g6 w2011109 l2011112 w2011133 w2011134 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2011109 l2011112 w2011133 w2011134 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011103 l2011106 w2011133 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011103 l2011106 w2011133 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 p4 p5 p6 p7 g5 g6 w2011109 w2011110 l2011112 l2011113 w2011134 hR; omega)
    clear A2011132
    have l2011136 := L3 (0) (s 7 - q) (by clear * - hs2011135; omega) (by clear * - hs2011111; omega)
    have l2011137 := L2 (0) (s 7 - q - 1) (by clear * - m2 hs2011135; omega) (by clear * - hs2011135; omega)
    have A2011138 := loc2t (s 3 + q)
    have w2011139 := Wc (s 3) (s 3 + q) (by ring)
    have w2011140 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2011141 : s 3 + q = (s 7 + 0 * K) := by clear * - hs2011135; omega
    clear A2011138
    have l2011142 := L7 (0) (s 3 + q) (by clear * - hs2011135; omega) (by clear * - m3 m4 hs2011117; omega)
    have l2011143 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs2011135; omega) (by clear * - hs2011135; omega)
    have A2011144 := loc2t (s 8 + q)
    have w2011145 := Wc (s 8) (s 8 + q) (by ring)
    have w2011146 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_28_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011144 (by clear * - hA m4 hs2011064 hs2011105 hs2011117 hs2011135; omega) (by clear * - m8 m9 hlast hs2011064; omega); clear * - j5 j6 j9 p4 p5 p6 p9 p0 g5 g6 g9 w2011104 l2011107 w2011109 w2011110 l2011112 l2011113 w2011145 hR; omega)
  ·
    have l2011147 := L7 (0) (s 0 + q) (by clear * - hs2011064; omega) (by clear * - m7 hs2011064; omega)
    have l2011148 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs2011064; omega) (by clear * - hs2011064; omega)
    have A2011149 := loc2t (s 4 + q)
    have w2011150 := Wc (s 4) (s 4 + q) (by ring)
    have w2011151 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2011152 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011149 (by clear * - m0 m1 m2 m3 hs2011064; omega) (by clear * - hq1 m4 m5 m6 hs2011064; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j8 p8 g4 g8 w2011150 w2011151 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w2011063 l2011148 w2011150 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2011063 l2011148 w2011150 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2011063 l2011148 w2011150 hR; omega)
    clear A2011149
    have l2011153 := L7 (0) (s 4 + q) (by clear * - hs2011152; omega) (by clear * - hs2011152; omega)
    have l2011154 := L7 (0) (s 4 + q - 1) (by clear * - hs2011152; omega) (by clear * - hs2011152; omega)
    have A2011155 := loc2t (s 1 + q)
    have w2011156 := Wc (s 1) (s 1 + q) (by ring)
    have w2011157 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2011158 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 hs2011064 hs2011152; omega
    clear A2011155
    have l2011159 := L7 (0) (s 1 + q) (by clear * - hs2011158; omega) (by clear * - hs2011158; omega)
    have l2011160 := L7 (0) (s 1 + q - 1) (by clear * - hs2011158; omega) (by clear * - hs2011158; omega)
    have A2011161 := loc2t (s 2 + q)
    have w2011162 := Wc (s 2) (s 2 + q) (by ring)
    have w2011163 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_16_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011161 (by clear * - m1 hs2011158; omega) (by clear * - m2 m3 hs2011152; omega); clear * - j1 j2 p1 p2 g1 g2 w2011062 l2011147 w2011162 hR; omega)
theorem sub3008961 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3008962 := loc2t (s 0 + q)
  have w3008963 := Wc (s 0) (s 0 + q) (by ring)
  have w3008964 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3008965 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008962 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g8 g9 w3008964 hR; omega); (next => clear * - j1 p1 g1 w3008963 hR; omega); (next => clear * - j1 p1 g1 w3008963 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w3008963 w3008964 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008963 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w3008963 w3008964 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3008963 w3008964 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w3008963 w3008964 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w3008963 w3008964 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3008963 w3008964 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w3008963 w3008964 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 w3008963 w3008964 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3008963 w3008964 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g8 w3008963 w3008964 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g8 w3008963 w3008964 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g8 g9 w3008963 hR; omega)
  clear A3008962
  rcases hs3008965 with hs3008965 | hs3008965 | hs3008965
  ·
    have l3008966 := L3 (0) (s 0 + q) (by clear * - hs3008965; omega) (by clear * - m3 hs3008965; omega)
    have l3008967 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3008965; omega) (by clear * - hs3008965; omega)
    have A3008968 := loc2t (s 3 + q)
    have w3008969 := Wc (s 3) (s 3 + q) (by ring)
    have w3008970 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3008971 : s 3 + q = (s 7 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008968 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3008965; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008966 w3008970 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008966 w3008970 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008966 w3008969 w3008970 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w3008963 l3008966 w3008970 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008966 w3008969 w3008970 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w3008963 l3008966 w3008969 w3008970 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008966 w3008969 w3008970 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008966 w3008969 w3008970 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p3 p8 g1 g2 g8 w3008963 l3008966 w3008969 w3008970 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008966 w3008969 w3008970 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3008963 w3008964 l3008966 l3008967 w3008969 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3008963 w3008964 l3008966 l3008967 w3008969 hR; omega)
    clear A3008968
    have l3008972 := L7 (0) (s 3 + q) (by clear * - hs3008971; omega) (by clear * - m7 hs3008971; omega)
    have l3008973 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs3008971; omega) (by clear * - hs3008971; omega)
    have A3008974 := loc2t (s 7 + q)
    have w3008975 := Wc (s 7) (s 7 + q) (by ring)
    have w3008976 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs3008977 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008974 (by clear * - hA m3 m4 m5 m6 hs3008965 hs3008971; omega) (by clear * - m7 m8 m9 hlast hs3008965; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w3008970 l3008973 w3008976 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w3008970 l3008973 w3008976 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008963 l3008966 w3008969 l3008972 w3008975 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008963 l3008966 w3008969 l3008972 w3008975 hR; omega)
    clear A3008974
    have l3008978 := L1 (1) (s 7 + q) (by clear * - hs3008977; omega) (by clear * - hs3008977; omega)
    have l3008979 := L1 (1) (s 7 + q - 1) (by clear * - hs3008977; omega) (by clear * - hs3008977; omega)
    have A3008980 := loc2t (s 4 + q)
    have w3008981 := Wc (s 4) (s 4 + q) (by ring)
    have w3008982 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3008983 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008980 (by clear * - m3 hs3008971; omega) (by clear * - m4 m5 m6 hs3008977; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p4 g1 g4 w3008963 l3008966 w3008975 l3008978 w3008981 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w3008969 l3008972 w3008981 hR; omega); (next => clear * - j4 j8 p4 p8 g4 g8 w3008969 l3008972 w3008981 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w3008963 w3008964 l3008966 l3008967 w3008981 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w3008963 w3008964 l3008966 l3008967 w3008982 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w3008963 w3008964 l3008966 l3008967 w3008982 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w3008963 l3008966 w3008981 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w3008963 l3008966 w3008981 hR; omega)
    clear A3008980
    have l3008984 := L0 (1) (s 4 + q) (by clear * - hs3008983; omega) (by clear * - hs3008983; omega)
    have l3008985 := L0 (1) (s 4 + q - 1) (by clear * - hs3008983; omega) (by clear * - hs3008983; omega)
    have A3008986 := loc2u (s 0 - q)
    have w3008987 := Wc (s 0 - q) (s 0) (by ring)
    have w3008988 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008986 (by clear * - m7 m8 m9 hlast hs3008971; omega) (by clear * - hs3008983; omega); clear * - j1 j2 p1 p2 g1 g2 w3008963 w3008964 l3008966 l3008967 w3008988 hR; omega)
  ·
    have l3008989 := L4 (0) (s 0 + q) (by clear * - hs3008965; omega) (by clear * - m4 hs3008965; omega)
    have l3008990 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3008965; omega) (by clear * - hs3008965; omega)
    have A3008991 := loc2t (s 4 + q)
    have w3008992 := Wc (s 4) (s 4 + q) (by ring)
    have w3008993 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3008994 : s 4 + q = (s 7 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008991 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3008965; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k7 p4 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3008963 w3008964 l3008989 l3008990 w3008993 hR; omega); (next => clear * - j5 p5 g5 w3008992 hR; omega); (next => clear * - j5 p5 g5 w3008992 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k3 p1 p2 p3 p4 p6 g1 g2 g6 w3008963 w3008964 l3008989 l3008990 w3008992 w3008993 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w3008992 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p4 p8 p9 p0 g8 g9 w3008964 l3008990 w3008993 hR; omega); (next => clear * - j0 j1 j2 j3 j8 k3 p1 p2 p3 p4 p8 g1 g2 g8 w3008963 w3008964 l3008989 l3008990 w3008992 w3008993 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 g5 g6 g8 w3008963 w3008964 l3008989 l3008990 w3008992 w3008993 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k7 p4 p5 p6 p7 p8 p0 g5 g6 g8 w3008963 w3008964 l3008989 l3008990 w3008992 w3008993 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k7 p5 p6 p7 p8 p9 p0 g5 g6 g8 g9 w3008963 l3008989 w3008992 hR; omega)
    clear A3008991
    have l3008995 := L7 (0) (s 4 + q) (by clear * - hs3008994; omega) (by clear * - m7 hs3008994; omega)
    have l3008996 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs3008994; omega) (by clear * - hs3008994; omega)
    have A3008997 := loc2t (s 3 + q)
    have w3008998 := Wc (s 3) (s 3 + q) (by ring)
    have w3008999 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3009000 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by have hR := rT_10_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3008997 (by clear * - m0 m1 m2 hs3008965; omega) (by clear * - m3 hs3008994; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008989 w3008999 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3008963 l3008989 w3008999 hR; omega); (next => clear * - j3 j6 p4 p6 g3 g6 w3008993 l3008996 w3008999 hR; omega); (next => clear * - j3 j6 p4 p6 g3 g6 w3008993 l3008996 w3008999 hR; omega); (next => clear * - hR; omega)
    clear A3008997
    have l3009001 := L6 (0) (s 3 + q) (by clear * - hs3009000; omega) (by clear * - hs3009000; omega)
    have l3009002 := L6 (0) (s 3 + q - 1) (by clear * - hs3009000; omega) (by clear * - hs3009000; omega)
    have A3009003 := loc2t (s 7 + q)
    have w3009004 := Wc (s 7) (s 7 + q) (by ring)
    have w3009005 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009003 (by clear * - hA m0 m1 m2 hs3008965 hs3008994 hs3009000; omega) (by clear * - m7 m8 m9 hlast hs3008965; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w3008999 l3009002 w3009005 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p7 g1 g2 w3008999 l3009002 w3009005 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w3008992 l3008995 w3009004 w3009005 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008963 l3008989 w3008992 l3008995 w3009004 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3008963 l3008989 w3008992 l3008995 w3009004 hR; omega); (next => clear * - j5 j6 p4 p5 p6 g5 g6 w3008992 w3008993 l3008995 l3008996 w3009004 hR; omega); (next => clear * - j5 j6 p4 p5 p6 g5 g6 w3008992 w3008993 l3008995 l3008996 w3009004 hR; omega))
  ·
    have l3009006 := L7 (0) (s 0 + q) (by clear * - hs3008965; omega) (by clear * - m7 hs3008965; omega)
    have l3009007 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3008965; omega) (by clear * - hs3008965; omega)
    have A3009008 := loc2t (s 7 + q)
    have w3009009 := Wc (s 7) (s 7 + q) (by ring)
    have w3009010 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009008 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3008965; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j8 j9 p7 p8 p9 p0 g8 g9 w3008964 l3009007 w3009010 hR; omega); (next => clear * - j8 p8 g8 w3009009 hR; omega); (next => clear * - j8 p8 g8 w3009009 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 p0 g1 g2 g5 g6 w3008963 w3008964 l3009006 l3009007 w3009009 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 p0 g1 g2 g5 g6 w3008963 w3008964 l3009006 l3009007 w3009009 hR; omega))
theorem sub5263 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A5264 := loc2t (s 0 + q)
  have w5265 := Wc (s 0) (s 0 + q) (by ring)
  have w5266 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5267 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5264 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k8 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 w5266 hR; omega); (next => clear * - j1 p1 g1 w5265 hR; omega); (next => clear * - j1 p1 g1 w5265 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w5265 w5266 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w5265 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w5265 w5266 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w5265 w5266 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j9 k3 k4 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g2 g5 g6 g7 g9 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g7 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g7 w5265 w5266 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k8 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 w5265 hR; omega)
  clear A5264
  rcases hs5267 with hs5267 | hs5267
  ·
    have l5268 := L3 (0) (s 0 + q) (by clear * - hs5267; omega) (by clear * - m3 hs5267; omega)
    have l5269 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5267; omega) (by clear * - hs5267; omega)
    have A5270 := loc2t (s 3 + q)
    have w5271 := Wc (s 3) (s 3 + q) (by ring)
    have w5272 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5270 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs5267; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5265 l5268 w5272 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5265 l5268 w5272 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5265 l5268 w5271 w5272 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w5265 l5268 w5272 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5265 l5268 w5271 w5272 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w5265 l5268 w5271 w5272 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5265 l5268 w5271 w5272 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 g1 g2 g7 w5265 l5268 w5271 w5272 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5265 l5268 w5271 w5272 hR; omega); (next => clear * - j1 j2 j9 p1 p2 p9 p0 g1 g2 g9 w5265 w5266 l5268 l5269 w5271 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w5265 l5268 w5271 w5272 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w5265 w5266 l5268 l5269 w5271 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w5265 w5266 l5268 l5269 w5271 hR; omega))
  ·
    have l5273 := L4 (0) (s 0 + q) (by clear * - hs5267; omega) (by clear * - m4 hs5267; omega)
    have l5274 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs5267; omega) (by clear * - hs5267; omega)
    have A5275 := loc2t (s 4 + q)
    have w5276 := Wc (s 4) (s 4 + q) (by ring)
    have w5277 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5278 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5275 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs5267; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j5 p5 g5 w5276 hR; omega); (next => clear * - j5 p5 g5 w5276 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k3 p1 p2 p3 p4 p6 g1 g2 g6 w5265 w5266 l5273 l5274 w5276 w5277 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w5276 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w5276 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w5276 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j9 k4 p5 p6 p7 p9 p0 g5 g6 g7 g9 w5265 l5273 w5276 w5277 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 g5 g6 g7 w5265 w5266 l5273 l5274 w5276 w5277 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 p0 g5 g6 g7 w5265 w5266 l5273 l5274 w5276 w5277 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 w5265 l5273 w5276 hR; omega)
    clear A5275
    have l5279 := L4 (0) (s 4 + q) (by clear * - hs5278; omega) (by clear * - hs5278; omega)
    have l5280 := L4 (0) (s 4 + q - 1) (by clear * - hs5278; omega) (by clear * - hs5278; omega)
    have A5281 := loc2t (s 1 + q)
    have w5282 := Wc (s 1) (s 1 + q) (by ring)
    have w5283 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5284 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs5267 hs5278; omega
    clear A5281
    have l5285 := L4 (0) (s 1 + q) (by clear * - hs5284; omega) (by clear * - hs5284; omega)
    have l5286 := L4 (0) (s 1 + q - 1) (by clear * - hs5284; omega) (by clear * - hs5284; omega)
    have A5287 := loc2t (s 2 + q)
    have w5288 := Wc (s 2) (s 2 + q) (by ring)
    have w5289 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_10_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5287 (by clear * - m1 hs5284; omega) (by clear * - m2 m3 hs5278; omega); clear * - j1 j2 p1 p2 g1 g2 w5265 l5273 w5288 hR; omega)
theorem sub1019165 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1019166 := loc2t (s 0 + q)
  have w1019167 := Wc (s 0) (s 0 + q) (by ring)
  have w1019168 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1019169 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019166 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 g9 w1019168 hR; omega); (next => clear * - j1 p1 g1 w1019167 hR; omega); (next => clear * - j1 p1 g1 w1019167 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w1019167 w1019168 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019167 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w1019167 w1019168 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1019167 w1019168 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1019167 w1019168 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w1019167 w1019168 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w1019167 w1019168 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w1019167 w1019168 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w1019167 w1019168 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w1019167 w1019168 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g7 w1019167 w1019168 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g7 w1019167 w1019168 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 g9 w1019167 hR; omega)
  clear A1019166
  rcases hs1019169 with hs1019169 | hs1019169 | hs1019169
  ·
    have l1019170 := L3 (0) (s 0 + q) (by clear * - hs1019169; omega) (by clear * - m3 hs1019169; omega)
    have l1019171 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1019169; omega) (by clear * - hs1019169; omega)
    have A1019172 := loc2t (s 3 + q)
    have w1019173 := Wc (s 3) (s 3 + q) (by ring)
    have w1019174 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019175 : s 3 + q = (s 8 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019172 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1019169; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019170 w1019174 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019170 w1019174 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019170 w1019173 w1019174 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w1019167 l1019170 w1019174 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019170 w1019173 w1019174 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w1019167 l1019170 w1019173 w1019174 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019170 w1019173 w1019174 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 g1 g2 g7 w1019167 l1019170 w1019173 w1019174 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019170 w1019173 w1019174 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019170 w1019173 w1019174 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019167 w1019168 l1019170 l1019171 w1019173 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019167 w1019168 l1019170 l1019171 w1019173 hR; omega)
    clear A1019172
    have l1019176 := L8 (0) (s 3 + q) (by clear * - hs1019175; omega) (by clear * - m8 hs1019175; omega)
    have l1019177 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1019175; omega) (by clear * - hs1019175; omega)
    have A1019178 := loc2t (s 8 + q)
    have w1019179 := Wc (s 8) (s 8 + q) (by ring)
    have w1019180 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1019181 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019178 (by clear * - hA m3 m4 m5 m6 m7 hs1019169 hs1019175; omega) (by clear * - m8 m9 hlast hs1019169; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1019174 l1019177 w1019180 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1019174 l1019177 w1019180 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019167 l1019170 w1019173 l1019176 w1019179 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019167 l1019170 w1019173 l1019176 w1019179 hR; omega)
    clear A1019178
    have l1019182 := L1 (1) (s 8 + q) (by clear * - hs1019181; omega) (by clear * - hs1019181; omega)
    have l1019183 := L1 (1) (s 8 + q - 1) (by clear * - hs1019181; omega) (by clear * - hs1019181; omega)
    have A1019184 := loc2t (s 4 + q)
    have w1019185 := Wc (s 4) (s 4 + q) (by ring)
    have w1019186 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019184 (by clear * - m3 hs1019175; omega) (by clear * - m4 m5 m6 m7 hs1019181; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j4 p1 p4 g1 g4 w1019167 l1019170 w1019179 l1019182 w1019185 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w1019167 w1019168 l1019170 l1019171 w1019185 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1019167 w1019168 l1019170 l1019171 w1019186 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1019167 w1019168 l1019170 l1019171 w1019186 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w1019167 l1019170 w1019173 l1019176 w1019179 w1019180 l1019182 l1019183 w1019185 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1019167 l1019170 w1019185 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w1019167 l1019170 w1019185 hR; omega))
  ·
    have l1019187 := L4 (0) (s 0 + q) (by clear * - hs1019169; omega) (by clear * - m4 hs1019169; omega)
    have l1019188 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1019169; omega) (by clear * - hs1019169; omega)
    have A1019189 := loc2t (s 4 + q)
    have w1019190 := Wc (s 4) (s 4 + q) (by ring)
    have w1019191 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1019192 : s 4 + q = (s 8 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019189 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1019169; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k8 p4 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1019167 w1019168 l1019187 l1019188 w1019191 hR; omega); (next => clear * - j5 p5 g5 w1019190 hR; omega); (next => clear * - j5 p5 g5 w1019190 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k3 p1 p2 p3 p4 p6 g1 g2 g6 w1019167 w1019168 l1019187 l1019188 w1019190 w1019191 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1019190 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019190 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019190 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 g5 g6 g7 w1019167 w1019168 l1019187 l1019188 w1019190 w1019191 hR; omega); (next => clear * - j0 j5 j6 j7 j8 k8 p4 p5 p6 p7 p8 p0 g5 g6 g7 w1019167 w1019168 l1019187 l1019188 w1019190 w1019191 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k8 p5 p6 p7 p8 p9 p0 g5 g6 g7 g9 w1019167 l1019187 w1019190 hR; omega)
    clear A1019189
    have l1019193 := L8 (0) (s 4 + q) (by clear * - hs1019192; omega) (by clear * - m8 hs1019192; omega)
    have l1019194 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs1019192; omega) (by clear * - hs1019192; omega)
    have A1019195 := loc2t (s 3 + q)
    have w1019196 := Wc (s 3) (s 3 + q) (by ring)
    have w1019197 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019198 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by have hR := rT_10_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019195 (by clear * - m0 m1 m2 hs1019169; omega) (by clear * - m3 hs1019192; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019187 w1019197 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019187 w1019197 hR; omega); (next => clear * - j6 j7 p4 p6 p7 g6 g7 w1019191 l1019194 w1019196 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w1019196 w1019197 hR; omega); (next => clear * - j3 j7 p4 p7 g3 g7 w1019191 l1019194 w1019197 hR; omega); (next => clear * - j3 j7 p4 p7 g3 g7 w1019191 l1019194 w1019197 hR; omega); (next => clear * - hR; omega)
    clear A1019195
    have l1019199 := L7 (0) (s 3 + q) (by clear * - hs1019198; omega) (by clear * - hs1019198; omega)
    have l1019200 := L7 (0) (s 3 + q - 1) (by clear * - hs1019198; omega) (by clear * - hs1019198; omega)
    have A1019201 := loc2t (s 8 + q)
    have w1019202 := Wc (s 8) (s 8 + q) (by ring)
    have w1019203 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (have hR := rT_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019201 (by clear * - hA m4 m5 m6 hs1019169 hs1019192 hs1019198; omega) (by clear * - m8 m9 hlast hs1019169; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1019197 l1019200 w1019203 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p8 g1 g2 w1019197 l1019200 w1019203 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w1019190 l1019193 w1019202 w1019203 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019167 l1019187 w1019190 l1019193 w1019202 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019167 l1019187 w1019190 l1019193 w1019202 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w1019190 w1019191 l1019193 l1019194 w1019202 hR; omega); (next => clear * - j5 j6 j7 p4 p5 p6 p7 g5 g6 g7 w1019190 w1019191 l1019193 l1019194 w1019202 hR; omega))
  ·
    have l1019204 := L8 (0) (s 0 + q) (by clear * - hs1019169; omega) (by clear * - m8 hs1019169; omega)
    have l1019205 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1019169; omega) (by clear * - hs1019169; omega)
    have A1019206 := loc2t (s 3 + q)
    have w1019207 := Wc (s 3) (s 3 + q) (by ring)
    have w1019208 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019209 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019206 (by clear * - m0 m1 m2 hs1019169; omega) (by clear * - hq1 m3 m4 m5 m6 m7 hs1019169; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019204 w1019208 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019167 l1019204 w1019208 hR; omega); (next => clear * - hR; omega)
    clear A1019206
    have l1019210 := L9 (0) (s 3 + q) (by clear * - hs1019209; omega) (by clear * - hs1019209; omega)
    have l1019211 := L9 (0) (s 3 + q - 1) (by clear * - hs1019209; omega) (by clear * - hs1019209; omega)
    have A1019212 := loc2t (s 4 + q)
    have w1019213 := Wc (s 4) (s 4 + q) (by ring)
    have w1019214 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019212 (by clear * - m3 hs1019209; omega) (by clear * - hq1 m4 m5 m6 m7 hs1019169; omega); clear * - j3 j4 p4 g3 g4 w1019208 l1019211 w1019213 hR; omega)
theorem sub2011164 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2011165 := loc2t (s 0 + q)
  have w2011166 := Wc (s 0) (s 0 + q) (by ring)
  have w2011167 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2011168 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011165 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 g8 w2011167 hR; omega); (next => clear * - j1 p1 g1 w2011166 hR; omega); (next => clear * - j1 p1 g1 w2011166 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2011166 w2011167 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011166 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w2011166 w2011167 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w2011166 w2011167 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g7 g8 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g7 g8 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g7 g8 w2011166 w2011167 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 k9 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 g8 w2011166 hR; omega)
  clear A2011165
  rcases hs2011168 with hs2011168 | hs2011168
  ·
    have l2011169 := L3 (0) (s 0 + q) (by clear * - hs2011168; omega) (by clear * - m3 hs2011168; omega)
    have l2011170 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2011168; omega) (by clear * - hs2011168; omega)
    have A2011171 := loc2t (s 3 + q)
    have w2011172 := Wc (s 3) (s 3 + q) (by ring)
    have w2011173 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011171 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2011168; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011166 l2011169 w2011173 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011166 l2011169 w2011173 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011166 l2011169 w2011172 w2011173 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w2011166 l2011169 w2011173 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011166 l2011169 w2011172 w2011173 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w2011166 l2011169 w2011172 w2011173 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011166 l2011169 w2011172 w2011173 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 g1 g2 g7 w2011166 l2011169 w2011172 w2011173 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011166 l2011169 w2011172 w2011173 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 g5 g6 g7 g8 w2011166 w2011167 l2011169 l2011170 w2011172 w2011173 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011166 l2011169 w2011172 w2011173 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2011166 w2011167 l2011169 l2011170 w2011172 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2011166 w2011167 l2011169 l2011170 w2011172 hR; omega))
  ·
    have l2011174 := L4 (0) (s 0 + q) (by clear * - hs2011168; omega) (by clear * - m4 hs2011168; omega)
    have l2011175 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2011168; omega) (by clear * - hs2011168; omega)
    have A2011176 := loc2t (s 4 + q)
    have w2011177 := Wc (s 4) (s 4 + q) (by ring)
    have w2011178 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011176 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2011168; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k9 p4 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2011166 w2011167 l2011174 l2011175 w2011178 hR; omega); (next => clear * - j5 p5 g5 w2011177 hR; omega); (next => clear * - j5 p5 g5 w2011177 hR; omega); (next => clear * - j0 j1 j2 j3 j6 k3 p1 p2 p3 p4 p6 g1 g2 g6 w2011166 w2011167 l2011174 l2011175 w2011177 w2011178 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w2011177 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2011177 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w2011177 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w2011177 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w2011177 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w2011167 l2011175 w2011177 w2011178 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 w2011166 l2011174 w2011177 hR; omega))
theorem sub3009011 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3009012 := loc2t (s 0 + q)
  have w3009013 := Wc (s 0) (s 0 + q) (by ring)
  have w3009014 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3009015 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009012 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 g8 g9 w3009014 hR; omega); (next => clear * - j1 p1 g1 w3009013 hR; omega); (next => clear * - j1 p1 g1 w3009013 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w3009013 w3009014 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3009013 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w3009013 w3009014 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 g1 g2 g5 w3009013 w3009014 hR; omega); (next => clear * - j0 j6 p6 g0 g6 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 p1 p2 p3 p4 p5 p6 g1 g2 g5 g6 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 g1 g2 g5 g6 g7 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g7 g8 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 g1 g2 g5 g6 g7 g8 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g7 g8 w3009013 w3009014 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g5 g6 g7 g8 g9 w3009013 hR; omega)
  clear A3009012
  rcases hs3009015 with hs3009015 | hs3009015
  ·
    have l3009016 := L3 (0) (s 0 + q) (by clear * - hs3009015; omega) (by clear * - m3 hs3009015; omega)
    have l3009017 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3009015; omega) (by clear * - hs3009015; omega)
    have A3009018 := loc2t (s 3 + q)
    have w3009019 := Wc (s 3) (s 3 + q) (by ring)
    have w3009020 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009018 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3009015; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009016 w3009020 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009016 w3009020 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009016 w3009019 w3009020 hR; omega); (next => clear * - j1 j2 j4 p1 p2 p3 p4 g1 g2 g4 w3009013 l3009016 w3009020 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009016 w3009019 w3009020 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w3009013 l3009016 w3009019 w3009020 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009016 w3009019 w3009020 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p3 p7 g1 g2 g7 w3009013 l3009016 w3009019 w3009020 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009016 w3009019 w3009020 hR; omega); (next => clear * - j0 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 g5 g6 g7 g8 w3009013 w3009014 l3009016 l3009017 w3009019 w3009020 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009016 w3009019 w3009020 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3009013 w3009014 l3009016 l3009017 w3009019 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3009013 w3009014 l3009016 l3009017 w3009019 hR; omega))
  ·
    have l3009021 := L4 (0) (s 0 + q) (by clear * - hs3009015; omega) (by clear * - m4 hs3009015; omega)
    have l3009022 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3009015; omega) (by clear * - hs3009015; omega)
    have A3009023 := loc2t (s 3 + q)
    have w3009024 := Wc (s 3) (s 3 + q) (by ring)
    have w3009025 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3009026 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009023 (by clear * - m0 m1 m2 hs3009015; omega) (by clear * - hq1 m3 hs3009015; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009021 w3009025 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009021 w3009025 hR; omega); (next => clear * - j6 j7 j8 j9 p6 p7 p8 p9 p0 g6 g7 g8 g9 w3009014 l3009022 w3009024 hR; omega); (next => clear * - j3 j6 p6 g3 g6 w3009024 w3009025 hR; omega); (next => clear * - j7 j8 j9 p7 p8 p9 p0 g7 g8 g9 w3009014 l3009022 w3009024 hR; omega); (next => clear * - j3 j7 p7 g3 g7 w3009024 w3009025 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3009014 l3009022 w3009024 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w3009024 w3009025 hR; omega); (next => clear * - j3 j9 p9 p0 g3 g9 w3009014 l3009022 w3009025 hR; omega); (next => clear * - j3 j9 p9 p0 g3 g9 w3009014 l3009022 w3009025 hR; omega); (next => clear * - hR; omega)
    clear A3009023
    have l3009027 := L9 (0) (s 3 + q) (by clear * - hs3009026; omega) (by clear * - hs3009026; omega)
    have l3009028 := L9 (0) (s 3 + q - 1) (by clear * - hs3009026; omega) (by clear * - hs3009026; omega)
    have A3009029 := loc2t (s 4 + q)
    have w3009030 := Wc (s 4) (s 4 + q) (by ring)
    have w3009031 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009029 (by clear * - m3 hs3009026; omega) (by clear * - hq1 hs3009015; omega); clear * - j1 j2 p1 p2 p3 g1 g2 w3009013 l3009021 w3009025 l3009028 w3009030 hR; omega)
theorem sub5290 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A5291 := loc2t (s 1 + q)
  have w5292 := Wc (s 1) (s 1 + q) (by ring)
  have w5293 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5294 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_4_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5291 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w5293 hR; omega); (next => clear * - j1 g1 w5293 hR; omega); (next => clear * - j1 j2 p2 g1 g2 w5293 hR; omega); (next => clear * - j1 j2 p2 g1 g2 w5293 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j5 j6 j7 j8 j9 k3 p1 p2 p3 p5 p6 p7 p8 p9 p0 g2 g5 g6 g7 g8 g9 w5292 w5293 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g5 g6 g7 g8 g9 w5293 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w5292 w5293 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g6 g7 g8 g9 w5293 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w5292 w5293 hR; omega); (next => clear * - j0 j7 j8 j9 p1 p7 p8 p9 p0 g0 g7 g8 g9 w5293 hR; omega); (next => clear * - j1 j7 p7 g1 g7 w5292 w5293 hR; omega); (next => clear * - j0 j8 j9 p1 p8 p9 p0 g0 g8 g9 w5293 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w5292 w5293 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w5293 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w5293 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w5292 hR; omega); (next => clear * - j1 p1 g1 w5292 hR; omega)
  clear A5291
  rcases hs5294 with hs5294 | hs5294
  ·
    have l5295 := L3 (0) (s 1 + q) (by clear * - hs5294; omega) (by clear * - hs5294; omega)
    have l5296 := L3 (0) (s 1 + q - 1) (by clear * - hs5294; omega) (by clear * - hs5294; omega)
    have A5297 := loc2t (s 0 + q)
    have w5298 := Wc (s 0) (s 0 + q) (by ring)
    have w5299 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5300 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5297 (by clear * - hq1 hq2; omega) (by clear * - m0 hs5294; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k3 p2 p3 g1 g2 w5293 l5296 w5299 hR; omega); (next => clear * - j1 p1 g1 w5298 hR; omega); (next => clear * - j1 p1 g1 w5298 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w5298 w5299 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w5298 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w5293 l5296 w5299 hR; omega)
    clear A5297
    have l5301 := L3 (0) (s 0 + q) (by clear * - hs5300; omega) (by clear * - m0 hs5294; omega)
    have l5302 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5300; omega) (by clear * - hs5300; omega)
    have A5303 := loc2t (s 2 + q)
    have w5304 := Wc (s 2) (s 2 + q) (by ring)
    have w5305 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5306 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5303 (by clear * - m1 hs5294; omega) (by clear * - hq1 m2 hs5300; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w5293 l5296 w5304 hR; omega); (next => clear * - j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 p0 g5 g6 g7 g8 g9 w5299 l5302 w5304 hR; omega); (next => clear * - j2 j5 j6 j7 j8 j9 p5 p6 p7 p8 p9 p0 g2 g5 g6 g7 g8 g9 w5299 l5302 w5305 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w5304 w5305 hR; omega); (next => clear * - j2 j6 j7 j8 j9 p6 p7 p8 p9 p0 g2 g6 g7 g8 g9 w5299 l5302 w5305 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w5304 w5305 hR; omega); (next => clear * - j2 j7 j8 j9 p7 p8 p9 p0 g2 g7 g8 g9 w5299 l5302 w5305 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w5304 w5305 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w5299 l5302 w5304 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w5304 w5305 hR; omega); (next => clear * - j2 j9 p9 p0 g2 g9 w5299 l5302 w5305 hR; omega); (next => clear * - j2 j9 p9 p0 g2 g9 w5299 l5302 w5305 hR; omega); (next => clear * - hR; omega)
    clear A5303
    have l5307 := L9 (0) (s 2 + q) (by clear * - hs5306; omega) (by clear * - hs5306; omega)
    have l5308 := L9 (0) (s 2 + q - 1) (by clear * - hs5306; omega) (by clear * - hs5306; omega)
    have A5309 := loc2t (s 3 + q)
    have w5310 := Wc (s 3) (s 3 + q) (by ring)
    have w5311 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5309 (by clear * - m2 hs5306; omega) (by clear * - hq1 hs5300; omega); clear * - j1 j2 p2 p0 g1 g2 w5293 l5296 w5299 l5302 w5310 hR; omega)
  ·
    have l5312 := L9 (0) (s 1 + q) (by clear * - hs5294; omega) (by clear * - hs5294; omega)
    have l5313 := L9 (0) (s 1 + q - 1) (by clear * - hs5294; omega) (by clear * - hs5294; omega)
    have A5314 := loc2t (s 2 + q)
    have w5315 := Wc (s 2) (s 2 + q) (by ring)
    have w5316 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5314 (by clear * - m1 hs5294; omega) (by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hs5294; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w5293 l5313 w5315 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w5315 hR; omega); (next => clear * - j1 p1 p2 g1 w5316 hR; omega))
theorem sub1019215 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1019216 := loc2t (s 4 + q)
  have w1019217 := Wc (s 4) (s 4 + q) (by ring)
  have w1019218 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs1019219 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) ∨ s 4 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) ∨ s 4 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by have hR := rT_10_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019216 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 g4 w1019218 hR; omega); (next => clear * - j4 g4 w1019218 hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j6 p6 g4 g6 w1019217 w1019218 hR; omega); (next => clear * - j5 j6 p5 p6 g5 g6 w1019217 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019217 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019217 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1019217 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1019217 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 w1019218 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 p4 g4 w1019217 hR; omega); (next => clear * - j4 p4 g4 w1019217 hR; omega)
  clear A1019216
  rcases hs1019219 with hs1019219 | hs1019219 | hs1019219 | hs1019219 | hs1019219 | hs1019219 | hs1019219 | hs1019219
  ·
    have l1019220 := L5 (0) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have l1019221 := L5 (0) (s 4 + q - 1) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019222 := loc2u (s 9 - q)
    have w1019223 := Wc (s 9 - q) (s 9) (by ring)
    have w1019224 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1019225 : ((s 7 + 0 * K) < s 9 - q ∧ s 9 - q < (s 8 + 0 * K)) := by have hR := rU_30_38 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019222 (by clear * - m6 m7 m8 hs1019219; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j4 j6 j7 j8 p6 p7 p8 p9 g4 g6 g7 g8 w1019218 l1019221 w1019224 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1019217 l1019220 w1019224 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1019224 hR; omega); (next => clear * - j6 j7 j8 p6 p7 p8 p9 g6 g7 g8 w1019224 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1019224 hR; omega); (next => clear * - j7 j8 p7 p8 p9 g7 g8 w1019224 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1019223 hR; omega); (next => clear * - j9 p9 g9 w1019223 hR; omega)
    clear A1019222
    have l1019226 := L7 (0) (s 9 - q) (by clear * - hs1019225; omega) (by clear * - hs1019225; omega)
    have l1019227 := L7 (0) (s 9 - q - 1) (by clear * - hs1019225; omega) (by clear * - hs1019225; omega)
    have A1019228 := loc2t (s 0 + q)
    have w1019229 := Wc (s 0) (s 0 + q) (by ring)
    have w1019230 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_10_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019228 (by clear * - hA m0 m1 m2 m3 m6 m9 hlast hs1019219 hs1019225; omega) (by clear * - m0 m1 m2 m3 hs1019219; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w1019229 w1019230 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j7 k3 p1 p2 p3 p4 p6 p7 p0 g1 g2 g4 g6 g7 w1019217 l1019220 w1019223 l1019226 w1019229 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w1019217 l1019220 w1019229 w1019230 hR; omega))
  ·
    have l1019231 := L9 (0) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - m9 hlast hs1019219; omega)
    have l1019232 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019233 := loc2u (s 9 - q)
    have w1019234 := Wc (s 9 - q) (s 9) (by ring)
    have w1019235 := Wc (s 9 - q - 1) (s 9 - 1) (by ring)
    have hs1019236 : s 9 - q = (s 4 + 0 * K) := by clear * - hs1019219; omega
    clear A1019233
    have l1019237 := L4 (0) (s 9 - q) (by clear * - hs1019219; omega) (by clear * - m4 hs1019219; omega)
    have l1019238 := L3 (0) (s 9 - q - 1) (by clear * - m3 hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019239 := loc2t (s 9 + q)
    have w1019240 := Wc (s 9) (s 9 + q) (by ring)
    have w1019241 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
    have hs1019242 : s 9 + q = (s 1 + 1 * K) ∨ s 9 + q = (s 2 + 1 * K) := by have hR := rT_20_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019239 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1019217 l1019231 w1019241 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019231 w1019240 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019231 w1019240 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1019217 l1019231 w1019240 w1019241 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1019217 l1019231 w1019240 w1019241 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 g5 g6 g7 g8 w1019217 w1019218 l1019231 l1019232 w1019240 hR; omega); (next => clear * - j5 j6 j7 j8 p4 p5 p6 p7 p8 g5 g6 g7 g8 w1019217 w1019218 l1019231 l1019232 w1019240 hR; omega)
    clear A1019239
    rcases hs1019242 with hs1019242 | hs1019242
    ·
      have l1019243 := L1 (1) (s 9 + q) (by clear * - hs1019242; omega) (by clear * - m1 hs1019242; omega)
      have l1019244 := L0 (1) (s 9 + q - 1) (by clear * - m0 hs1019242; omega) (by clear * - hs1019242; omega)
      have A1019245 := loc2t (s 0 + q)
      have w1019246 := Wc (s 0) (s 0 + q) (by ring)
      have w1019247 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1019248 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019245 (by clear * - m9 hlast hs1019242; omega) (by clear * - hq1 m0 hs1019242; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1019246 hR; omega); (next => clear * - j0 j2 p2 p0 g0 g2 w1019240 l1019243 w1019246 hR; omega); (next => clear * - j0 j2 p2 p0 g0 g2 w1019240 l1019243 w1019246 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w1019246 w1019247 hR; omega); (next => clear * - j1 j4 p1 p4 p0 g1 g4 w1019240 l1019243 w1019246 w1019247 hR; omega); (next => clear * - j0 j2 j3 j4 k3 p2 p3 p4 p0 g2 g4 w1019240 l1019243 w1019246 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k3 p2 p3 p4 p6 p7 p8 p0 g2 g6 g7 g8 w1019218 l1019232 w1019240 l1019243 w1019246 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019231 w1019246 w1019247 hR; omega); (next => clear * - j0 j2 j3 j7 j8 k3 p2 p3 p4 p7 p8 p0 g2 g7 g8 w1019218 l1019232 w1019240 l1019243 w1019246 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019231 w1019246 w1019247 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1019217 l1019231 w1019247 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019231 w1019246 w1019247 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1019217 l1019231 w1019247 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p9 p0 g1 g2 g4 w1019217 l1019231 w1019241 l1019244 w1019247 hR; omega)
      clear A1019245
      have l1019249 := L3 (0) (s 0 + q) (by clear * - hs1019248; omega) (by clear * - m3 hs1019248; omega)
      have l1019250 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1019248; omega) (by clear * - hs1019248; omega)
      have A1019251 := loc2t (s 1 + q)
      have w1019252 := Wc (s 1) (s 1 + q) (by ring)
      have w1019253 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      exfalso; (have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019251 (by clear * - hA m4 m5 m6 m7 m8 hs1019219 hs1019242; omega) (by clear * - m1 m2 m3 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 p0 g1 g2 w1019217 l1019231 w1019247 l1019250 w1019253 hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w1019217 l1019231 w1019247 l1019250 w1019253 hR; omega); (next => clear * - j0 j2 j3 j6 j7 j8 k3 p1 p2 p3 p4 p6 p7 p8 p0 g2 g6 g7 g8 w1019218 l1019232 w1019240 l1019243 w1019253 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w1019252 w1019253 hR; omega); (next => clear * - j0 j2 j3 j7 j8 k3 p1 p2 p3 p4 p7 p8 p0 g2 g7 g8 w1019218 l1019232 w1019240 l1019243 w1019253 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019217 l1019231 w1019240 l1019243 w1019252 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019217 l1019231 w1019240 l1019243 w1019252 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1019217 l1019231 w1019240 l1019243 w1019252 hR; omega); (next => clear * - j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 w1019217 l1019231 w1019240 l1019243 w1019252 hR; omega))
    ·
      have l1019254 := L2 (1) (s 9 + q) (by clear * - hs1019242; omega) (by clear * - m2 hs1019242; omega)
      have l1019255 := L1 (1) (s 9 + q - 1) (by clear * - m1 hs1019242; omega) (by clear * - hs1019242; omega)
      have A1019256 := loc2t (s 0 + q)
      have w1019257 := Wc (s 0) (s 0 + q) (by ring)
      have w1019258 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs1019259 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019256 (by clear * - m9 hlast hs1019242; omega) (by clear * - m0 m1 m2 m3 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1019257 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019240 l1019254 w1019257 w1019258 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019217 l1019231 w1019240 l1019254 w1019257 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019217 l1019231 w1019240 l1019254 w1019257 hR; omega); (next => clear * - j0 j3 j6 j7 j8 k3 p3 p4 p6 p7 p8 p0 g6 g7 g8 w1019218 l1019232 w1019240 l1019254 w1019257 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019240 l1019254 w1019257 w1019258 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 p9 g1 g7 g8 w1019241 l1019255 w1019257 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019240 l1019254 w1019257 w1019258 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1019217 l1019231 w1019258 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019240 l1019254 w1019257 w1019258 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1019217 l1019231 w1019258 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019240 l1019254 w1019257 w1019258 hR; omega)
      clear A1019256
      have l1019260 := L3 (0) (s 0 + q) (by clear * - hs1019259; omega) (by clear * - m3 hs1019259; omega)
      have l1019261 := L2 (0) (s 0 + q - 1) (by clear * - m9 hlast hs1019242; omega) (by clear * - hs1019259; omega)
      have A1019262 := loc2t (s 2 + q)
      have w1019263 := Wc (s 2) (s 2 + q) (by ring)
      have w1019264 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019262 (by clear * - hA m4 m5 m6 m7 m8 hs1019219 hs1019242; omega) (by clear * - hq1 hs1019242; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 j8 p2 p5 p6 p7 p8 p9 g5 g6 g7 g8 w1019241 l1019255 w1019264 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w1019263 w1019264 hR; omega); (next => clear * - j6 j7 j8 p2 p6 p7 p8 p9 g6 g7 g8 w1019241 l1019255 w1019264 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w1019263 w1019264 hR; omega); (next => clear * - j7 j8 p2 p7 p8 p9 g7 g8 w1019241 l1019255 w1019264 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019217 l1019231 w1019240 l1019254 w1019263 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 g5 g6 g7 w1019217 l1019231 w1019240 l1019254 w1019263 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w1019218 l1019232 w1019257 l1019260 w1019263 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w1019218 l1019232 w1019257 l1019260 w1019263 hR; omega))
  ·
    have l1019265 := L9 (0) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have l1019266 := L9 (0) (s 4 + q - 1) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019267 := loc2t (s 0 + q)
    have w1019268 := Wc (s 0) (s 0 + q) (by ring)
    have w1019269 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1019270 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019267 (by clear * - hq1 hq2; omega) (by clear * - hq1 m4 m5 m6 m7 m8 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019269 hR; omega); (next => clear * - j1 p1 g1 w1019268 hR; omega); (next => clear * - j1 p1 g1 w1019268 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w1019268 w1019269 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019268 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1019218 l1019266 w1019268 w1019269 hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 p0 g1 g2 w1019218 l1019266 w1019268 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w1019218 l1019266 w1019268 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w1019218 l1019266 w1019268 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019268 w1019269 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019268 w1019269 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w1019217 l1019265 w1019269 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019268 w1019269 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1019217 l1019265 w1019269 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019268 w1019269 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019268 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019268 hR; omega)
    clear A1019267
    rcases hs1019270 with hs1019270 | hs1019270
    ·
      have l1019271 := L5 (0) (s 0 + q) (by clear * - hs1019270; omega) (by clear * - m5 hs1019270; omega)
      have l1019272 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1019270; omega) (by clear * - hs1019270; omega)
      have A1019273 := loc2t (s 1 + q)
      have w1019274 := Wc (s 1) (s 1 + q) (by ring)
      have w1019275 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1019276 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019273 (by clear * - m0 hs1019270; omega) (by clear * - m1 m2 m3 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1019268 l1019271 w1019274 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w1019268 l1019271 w1019274 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 g1 g6 g7 w1019268 l1019271 w1019274 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 g1 g6 g7 w1019268 l1019271 w1019274 hR; omega); (next => clear * - j6 j7 p1 p6 p7 g6 g7 w1019268 l1019271 w1019275 hR; omega); (next => clear * - j1 j6 j7 j8 p1 p6 p7 p8 g1 g6 g7 g8 w1019268 l1019271 w1019274 hR; omega); (next => clear * - j6 j7 j8 p1 p6 p7 p8 g6 g7 g8 w1019268 l1019271 w1019275 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019275 hR; omega)
      clear A1019273
      have l1019277 := L5 (0) (s 1 + q) (by clear * - hs1019276; omega) (by clear * - hs1019276; omega)
      have l1019278 := L5 (0) (s 1 + q - 1) (by clear * - hs1019276; omega) (by clear * - hs1019276; omega)
      have A1019279 := loc2t (s 2 + q)
      have w1019280 := Wc (s 2) (s 2 + q) (by ring)
      have w1019281 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1019282 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by have hR := rT_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019279 (by clear * - m1 hs1019276; omega) (by clear * - m2 m3 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1019268 l1019271 w1019280 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p6 g1 g2 g6 w1019268 l1019271 w1019280 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p6 g1 g2 g6 w1019268 l1019271 w1019280 hR; omega); (next => clear * - j1 j6 p1 p2 p6 g1 g6 w1019268 l1019271 w1019281 hR; omega); (next => clear * - j1 j2 j6 j7 p1 p2 p6 p7 g1 g2 g6 g7 w1019268 l1019271 w1019280 hR; omega); (next => clear * - j1 j6 j7 p1 p2 p6 p7 g1 g6 g7 w1019268 l1019271 w1019281 hR; omega); (next => clear * - j1 j2 j6 j7 j8 p1 p2 p6 p7 p8 g1 g2 g6 g7 g8 w1019268 l1019271 w1019280 hR; omega); (next => clear * - j1 j6 j7 j8 p1 p2 p6 p7 p8 g1 g6 g7 g8 w1019268 l1019271 w1019281 hR; omega); (next => clear * - hR; omega)
      clear A1019279
      have l1019283 := L9 (0) (s 2 + q) (by clear * - hs1019282; omega) (by clear * - hs1019282; omega)
      have l1019284 := L9 (0) (s 2 + q - 1) (by clear * - hs1019282; omega) (by clear * - hs1019282; omega)
      have A1019285 := loc2t (s 3 + q)
      have w1019286 := Wc (s 3) (s 3 + q) (by ring)
      have w1019287 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1019288 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m2 m3 hs1019219 hs1019282; omega
      clear A1019285
      have l1019289 := L9 (0) (s 3 + q) (by clear * - hs1019288; omega) (by clear * - hs1019288; omega)
      have l1019290 := L9 (0) (s 3 + q - 1) (by clear * - hs1019288; omega) (by clear * - hs1019288; omega)
      have A1019291 := loc2t (s 5 + q)
      have w1019292 := Wc (s 5) (s 5 + q) (by ring)
      have w1019293 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019291 (by clear * - m2 m3 m4 hs1019282; omega) (by clear * - hq1 hs1019270; omega); clear * - j1 j2 p1 p2 g1 g2 w1019268 l1019271 w1019280 l1019283 w1019292 hR; omega)
    ·
      have l1019294 := L6 (0) (s 0 + q) (by clear * - hs1019270; omega) (by clear * - m6 hs1019270; omega)
      have l1019295 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1019270; omega) (by clear * - hs1019270; omega)
      have A1019296 := loc2t (s 1 + q)
      have w1019297 := Wc (s 1) (s 1 + q) (by ring)
      have w1019298 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs1019299 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019296 (by clear * - m0 hs1019270; omega) (by clear * - m1 m2 m3 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1019268 l1019294 w1019297 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w1019268 l1019294 w1019297 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 g1 g7 g8 w1019268 l1019294 w1019297 hR; omega); (next => clear * - j1 j7 j8 p1 p7 p8 g1 g7 g8 w1019268 l1019294 w1019297 hR; omega); (next => clear * - j7 j8 p1 p7 p8 g7 g8 w1019268 l1019294 w1019298 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w1019217 l1019265 w1019298 hR; omega)
      clear A1019296
      have l1019300 := L6 (0) (s 1 + q) (by clear * - hs1019299; omega) (by clear * - hs1019299; omega)
      have l1019301 := L6 (0) (s 1 + q - 1) (by clear * - hs1019299; omega) (by clear * - hs1019299; omega)
      have A1019302 := loc2t (s 2 + q)
      have w1019303 := Wc (s 2) (s 2 + q) (by ring)
      have w1019304 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs1019305 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019302 (by clear * - m1 hs1019299; omega) (by clear * - m2 m3 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1019268 l1019294 w1019303 hR; omega); (next => clear * - j3 j5 j6 j7 p3 p4 p5 p6 p7 g3 g5 g6 g7 w1019217 w1019218 l1019265 l1019266 w1019303 hR; omega); (next => clear * - j3 j5 j6 j7 p3 p4 p5 p6 p7 g3 g5 g6 g7 w1019217 w1019218 l1019265 l1019266 w1019303 hR; omega); (next => clear * - j1 j7 p1 p2 p7 g1 g7 w1019268 l1019294 w1019304 hR; omega); (next => clear * - j3 j5 j6 j7 j8 p3 p4 p5 p6 p7 p8 g3 g5 g6 g7 g8 w1019217 w1019218 l1019265 l1019266 w1019303 hR; omega); (next => clear * - j1 j7 j8 p1 p2 p7 p8 g1 g7 g8 w1019268 l1019294 w1019304 hR; omega); (next => clear * - hR; omega)
      clear A1019302
      have l1019306 := L9 (0) (s 2 + q) (by clear * - hs1019305; omega) (by clear * - hs1019305; omega)
      have l1019307 := L9 (0) (s 2 + q - 1) (by clear * - hs1019305; omega) (by clear * - hs1019305; omega)
      have A1019308 := loc2t (s 3 + q)
      have w1019309 := Wc (s 3) (s 3 + q) (by ring)
      have w1019310 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs1019311 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m2 m3 hs1019219 hs1019305; omega
      clear A1019308
      have l1019312 := L9 (0) (s 3 + q) (by clear * - hs1019311; omega) (by clear * - hs1019311; omega)
      have l1019313 := L9 (0) (s 3 + q - 1) (by clear * - hs1019311; omega) (by clear * - hs1019311; omega)
      have A1019314 := loc2t (s 5 + q)
      have w1019315 := Wc (s 5) (s 5 + q) (by ring)
      have w1019316 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs1019317 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 hs1019270 hs1019305; omega
      clear A1019314
      have l1019318 := L9 (0) (s 5 + q) (by clear * - hs1019317; omega) (by clear * - hs1019317; omega)
      have l1019319 := L9 (0) (s 5 + q - 1) (by clear * - hs1019317; omega) (by clear * - hs1019317; omega)
      have A1019320 := loc2t (s 6 + q)
      have w1019321 := Wc (s 6) (s 6 + q) (by ring)
      have w1019322 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019320 (by clear * - m2 m3 m4 m5 hs1019305; omega) (by clear * - hq1 hs1019270; omega); clear * - j1 j2 p1 p2 g1 g2 w1019268 l1019294 w1019303 l1019306 w1019321 hR; omega)
  ·
    have l1019323 := L0 (1) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have l1019324 := L0 (1) (s 4 + q - 1) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019325 := loc2t (s 0 + q)
    have w1019326 := Wc (s 0) (s 0 + q) (by ring)
    have w1019327 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1019328 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019325 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 g1 g2 w1019218 l1019324 w1019327 hR; omega); (next => clear * - j1 p1 g1 w1019326 hR; omega); (next => clear * - j1 p1 g1 w1019326 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019326 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019326 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 g1 g2 w1019218 l1019324 w1019327 hR; omega)
    clear A1019325
    have l1019329 := L3 (0) (s 0 + q) (by clear * - hs1019328; omega) (by clear * - hq1 hs1019219; omega)
    have l1019330 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1019328; omega) (by clear * - hs1019328; omega)
    have A1019331 := loc2t (s 2 + q)
    have w1019332 := Wc (s 2) (s 2 + q) (by ring)
    have w1019333 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019331 (by clear * - m1 hs1019219 hs1019328; omega) (by clear * - hq1 m2 hs1019328; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p4 g1 g2 w1019218 l1019324 w1019332 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019217 l1019323 w1019332 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019217 l1019323 w1019332 hR; omega); (next => clear * - j1 j2 j5 p1 p2 p5 g1 g2 g5 w1019217 l1019323 w1019332 hR; omega); (next => clear * - j1 j2 j5 p1 p2 p5 g1 g2 g5 w1019217 l1019323 w1019332 hR; omega); (next => clear * - j1 j5 p1 p2 p5 g1 g5 w1019217 l1019323 w1019333 hR; omega); (next => clear * - j1 j2 j5 j6 p1 p2 p5 p6 g1 g2 g5 g6 w1019217 l1019323 w1019332 hR; omega); (next => clear * - j1 j5 j6 p1 p2 p5 p6 g1 g5 g6 w1019217 l1019323 w1019333 hR; omega); (next => clear * - j1 j2 j5 j6 j7 p1 p2 p5 p6 p7 g1 g2 g5 g6 g7 w1019217 l1019323 w1019332 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p2 p5 p6 p7 g1 g5 g6 g7 w1019217 l1019323 w1019333 hR; omega); (next => clear * - j1 j2 j5 j6 j7 j8 p1 p2 p5 p6 p7 p8 g1 g2 g5 g6 g7 g8 w1019217 l1019323 w1019332 hR; omega); (next => clear * - j1 j5 j6 j7 j8 p1 p2 p5 p6 p7 p8 g1 g5 g6 g7 g8 w1019217 l1019323 w1019333 hR; omega); (next => clear * - j0 j2 j3 j4 k3 p3 p4 p0 g2 g4 w1019217 l1019323 w1019333 hR; omega))
  ·
    have l1019334 := L1 (1) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - m1 hs1019219; omega)
    have l1019335 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019336 := loc2t (s 0 + q)
    have w1019337 := Wc (s 0) (s 0 + q) (by ring)
    have w1019338 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1019339 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019336 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1019219; omega) (by clear * - hq1 m0 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1019337 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w1019337 w1019338 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019337 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019338 hR; omega)
    clear A1019336
    have l1019340 := L3 (0) (s 0 + q) (by clear * - hs1019339; omega) (by clear * - hq1 m0 hs1019219; omega)
    have l1019341 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1019339; omega) (by clear * - hs1019339; omega)
    have A1019342 := loc2t (s 1 + q)
    have w1019343 := Wc (s 1) (s 1 + q) (by ring)
    have w1019344 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1019345 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 hs1019219 hs1019339; omega
    clear A1019342
    have l1019346 := L3 (0) (s 1 + q) (by clear * - hs1019345; omega) (by clear * - hs1019345; omega)
    have l1019347 := L3 (0) (s 1 + q - 1) (by clear * - hs1019345; omega) (by clear * - hs1019345; omega)
    have A1019348 := loc2t (s 3 + q)
    have w1019349 := Wc (s 3) (s 3 + q) (by ring)
    have w1019350 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019351 : s 3 + q = (s 5 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019348 (by clear * - hq1 hq2; omega) (by clear * - hs1019219 hs1019339 hs1019345; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019350 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019350 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019349 w1019350 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019349 w1019350 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w1019217 l1019334 w1019350 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019349 w1019350 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w1019217 l1019334 w1019350 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019349 w1019350 hR; omega); (next => clear * - j2 j5 j6 j7 p2 p3 p5 p6 p7 g2 g5 g6 g7 w1019217 l1019334 w1019350 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p4 g1 g2 w1019218 l1019335 w1019349 w1019350 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1019218 l1019335 w1019338 l1019341 w1019349 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w1019218 l1019335 w1019338 l1019341 w1019349 hR; omega)
    clear A1019348
    have l1019352 := L5 (0) (s 3 + q) (by clear * - hs1019351; omega) (by clear * - m5 hs1019351; omega)
    have l1019353 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs1019351; omega) (by clear * - hs1019351; omega)
    have A1019354 := loc2t (s 5 + q)
    have w1019355 := Wc (s 5) (s 5 + q) (by ring)
    have w1019356 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1019357 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019354 (by clear * - m4 hs1019219; omega) (by clear * - m5 m6 m7 m8 m9 hlast hs1019339; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w1019218 l1019335 w1019349 l1019352 w1019355 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w1019218 l1019335 w1019349 l1019352 w1019355 hR; omega)
    clear A1019354
    have l1019358 := L1 (1) (s 5 + q) (by clear * - hs1019357; omega) (by clear * - hs1019357; omega)
    have l1019359 := L1 (1) (s 5 + q - 1) (by clear * - hs1019357; omega) (by clear * - hs1019357; omega)
    have A1019360 := loc2t (s 6 + q)
    have w1019361 := Wc (s 6) (s 6 + q) (by ring)
    have w1019362 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019360 (by clear * - m4 m5 hs1019219; omega) (by clear * - m6 m7 m8 m9 hlast hs1019339; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p1 p4 p6 g1 g6 w1019218 l1019335 w1019349 l1019352 w1019361 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p4 p6 g1 g2 g6 w1019218 l1019335 w1019349 l1019352 w1019361 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p6 g1 g2 w1019218 l1019335 w1019349 l1019352 w1019362 hR; omega))
  ·
    have l1019363 := L1 (1) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have l1019364 := L1 (1) (s 4 + q - 1) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019365 := loc2t (s 0 + q)
    have w1019366 := Wc (s 0) (s 0 + q) (by ring)
    have w1019367 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1019368 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_4_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019365 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1019219; omega) (by clear * - hq1 m0 hs1019219; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 p1 g1 w1019366 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w1019366 w1019367 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019366 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w1019366 w1019367 hR; omega)
    clear A1019365
    have l1019369 := L3 (0) (s 0 + q) (by clear * - hs1019368; omega) (by clear * - hq1 m0 hs1019219; omega)
    have l1019370 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1019368; omega) (by clear * - hs1019368; omega)
    have A1019371 := loc2t (s 1 + q)
    have w1019372 := Wc (s 1) (s 1 + q) (by ring)
    have w1019373 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1019374 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 hs1019219 hs1019368; omega
    clear A1019371
    have l1019375 := L3 (0) (s 1 + q) (by clear * - hs1019374; omega) (by clear * - hs1019374; omega)
    have l1019376 := L3 (0) (s 1 + q - 1) (by clear * - hs1019374; omega) (by clear * - hs1019374; omega)
    have A1019377 := loc2t (s 3 + q)
    have w1019378 := Wc (s 3) (s 3 + q) (by ring)
    have w1019379 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1019380 : s 3 + q = (s 5 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019377 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1019368; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019366 l1019369 w1019379 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019366 l1019369 w1019379 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019366 l1019369 w1019378 w1019379 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019366 l1019369 w1019378 w1019379 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w1019217 l1019363 w1019379 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019366 l1019369 w1019378 w1019379 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w1019217 l1019363 w1019379 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019366 l1019369 w1019378 w1019379 hR; omega); (next => clear * - j2 j5 j6 j7 p2 p3 p5 p6 p7 g2 g5 g6 g7 w1019217 l1019363 w1019379 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w1019366 l1019369 w1019378 w1019379 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019366 w1019367 l1019369 l1019370 w1019378 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w1019366 w1019367 l1019369 l1019370 w1019378 hR; omega)
    clear A1019377
    have l1019381 := L5 (0) (s 3 + q) (by clear * - hs1019380; omega) (by clear * - m5 hs1019380; omega)
    have l1019382 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs1019380; omega) (by clear * - hs1019380; omega)
    have A1019383 := loc2t (s 5 + q)
    have w1019384 := Wc (s 5) (s 5 + q) (by ring)
    have w1019385 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1019386 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019383 (by clear * - m4 hs1019219; omega) (by clear * - m5 m6 m7 m8 m9 hlast hs1019368; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019366 l1019369 w1019378 l1019381 w1019384 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w1019366 l1019369 w1019378 l1019381 w1019384 hR; omega)
    clear A1019383
    have l1019387 := L1 (1) (s 5 + q) (by clear * - hs1019386; omega) (by clear * - hs1019386; omega)
    have l1019388 := L1 (1) (s 5 + q - 1) (by clear * - hs1019386; omega) (by clear * - hs1019386; omega)
    have A1019389 := loc2t (s 6 + q)
    have w1019390 := Wc (s 6) (s 6 + q) (by ring)
    have w1019391 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019389 (by clear * - m4 m5 hs1019219; omega) (by clear * - m6 m7 m8 m9 hlast hs1019368; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p1 p6 g1 g6 w1019366 l1019369 w1019378 l1019381 w1019390 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p6 g1 g2 g6 w1019366 l1019369 w1019378 l1019381 w1019390 hR; omega); (next => clear * - j1 j2 p1 p2 p6 g1 g2 w1019366 l1019369 w1019378 l1019381 w1019391 hR; omega))
  ·
    have l1019392 := L2 (1) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - m2 hs1019219; omega)
    have l1019393 := L1 (1) (s 4 + q - 1) (by clear * - m1 hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019394 := loc2t (s 0 + q)
    have w1019395 := Wc (s 0) (s 0 + q) (by ring)
    have w1019396 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1019397 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019394 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1019219; omega) (by clear * - hq1 m0 m1 hs1019219; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1019395 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w1019395 w1019396 hR; omega)
    clear A1019394
    have l1019398 := L3 (0) (s 0 + q) (by clear * - hs1019397; omega) (by clear * - hq1 m0 m1 hs1019219; omega)
    have l1019399 := L2 (0) (s 0 + q - 1) (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1019219; omega) (by clear * - hs1019397; omega)
    have A1019400 := loc2t (s 1 + q)
    have w1019401 := Wc (s 1) (s 1 + q) (by ring)
    have w1019402 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1019403 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 m1 hs1019219 hs1019397; omega
    clear A1019400
    have l1019404 := L3 (0) (s 1 + q) (by clear * - hs1019403; omega) (by clear * - hs1019403; omega)
    have l1019405 := L3 (0) (s 1 + q - 1) (by clear * - hs1019403; omega) (by clear * - hs1019403; omega)
    have A1019406 := loc2t (s 2 + q)
    have w1019407 := Wc (s 2) (s 2 + q) (by ring)
    have w1019408 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_8_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019406 (by clear * - m1 hs1019403; omega) (by clear * - hq1 hs1019219; omega); clear * - j1 j2 p1 p2 g1 g2 w1019395 l1019398 w1019407 hR; omega)
  ·
    have l1019409 := L2 (1) (s 4 + q) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have l1019410 := L2 (1) (s 4 + q - 1) (by clear * - hs1019219; omega) (by clear * - hs1019219; omega)
    have A1019411 := loc2t (s 0 + q)
    have w1019412 := Wc (s 0) (s 0 + q) (by ring)
    have w1019413 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (have hR := rT_6_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1019411 (by clear * - m4 m5 m6 m7 m8 m9 hlast hs1019219; omega) (by clear * - hq1 m0 m1 hs1019219; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w1019412 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w1019218 l1019410 w1019412 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w1019218 l1019410 w1019412 hR; omega))
theorem sub2011186 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    (hs2011183 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w2011181 := Wc (s 1) (s 1 + q) (by ring)
  have w2011182 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have l2011184 := L3 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
  have l2011185 := L3 (0) (s 1 + q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
  have A2011187 := loc2t (s 0 + q)
  have w2011188 := Wc (s 0) (s 0 + q) (by ring)
  have w2011189 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2011190 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011187 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k3 p2 p3 g1 g2 w2011182 l2011185 w2011189 hR; omega); (next => clear * - j1 p1 g1 w2011188 hR; omega); (next => clear * - j1 p1 g1 w2011188 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2011188 w2011189 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011188 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w2011182 l2011185 w2011189 hR; omega)
  clear A2011187
  have l2011191 := L3 (0) (s 0 + q) (by clear * - hs2011190; omega) (by clear * - m0 hs2011183; omega)
  have l2011192 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2011190; omega) (by clear * - hs2011190; omega)
  have A2011193 := loc2u (s 3 - q)
  have w2011194 := Wc (s 3 - q) (s 3) (by ring)
  have w2011195 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs2011196 : s 3 - q = (s 0 + 0 * K) := by clear * - hs2011190; omega
  clear A2011193
  have l2011197 := L0 (0) (s 3 - q) (by clear * - hs2011190; omega) (by clear * - hs2011183; omega)
  have l2011198 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs2011190; omega) (by clear * - hs2011190; omega)
  have A2011199 := loc2t (s 9 + q)
  have w2011200 := Wc (s 9) (s 9 + q) (by ring)
  have w2011201 := Wc (s 9 - 1) (s 9 + q - 1) (by ring)
  have hs2011202 : ((s 9 + 0 * K) < s 9 + q ∧ s 9 + q < (s 0 + 1 * K)) ∨ ((s 2 + 1 * K) < s 9 + q ∧ s 9 + q < (s 3 + 1 * K)) := by have hR := rT_20_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011199 (by clear * - hq1 hq2; omega) (by clear * - m9 hlast hs2011190; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2011189 l2011192 w2011200 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2011189 l2011192 w2011200 hR; omega); (next => clear * - j1 j2 j9 p1 p2 p0 g1 g2 g9 w2011189 l2011192 w2011201 hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w2011189 l2011192 w2011201 hR; omega); (next => clear * - j2 j9 p2 p0 g2 g9 w2011189 l2011192 w2011201 hR; omega); (next => clear * - hR; omega)
  clear A2011199
  rcases hs2011202 with hs2011202 | hs2011202
  ·
    have l2011203 := L9 (0) (s 9 + q) (by clear * - hs2011202; omega) (by clear * - hs2011202; omega)
    have l2011204 := L9 (0) (s 9 + q - 1) (by clear * - hs2011202; omega) (by clear * - hs2011202; omega)
    have A2011205 := loc2t (s 3 + q)
    have w2011206 := Wc (s 3) (s 3 + q) (by ring)
    have w2011207 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011205 (by clear * - hA hs2011190 hs2011202; omega) (by clear * - m4 m5 m6 m7 m8 hs2011183 hs2011202; omega); clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011185 w2011189 l2011192 w2011206 hR; omega)
  ·
    have l2011208 := L2 (1) (s 9 + q) (by clear * - hs2011202; omega) (by clear * - hs2011202; omega)
    have l2011209 := L2 (1) (s 9 + q - 1) (by clear * - hs2011202; omega) (by clear * - hs2011202; omega)
    have A2011210 := loc2u (s 4 - q)
    have w2011211 := Wc (s 4 - q) (s 4) (by ring)
    have w2011212 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2011213 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) ∨ s 4 - q = (s 2 + 0 * K) := by have hR := rU_24_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011210 (by clear * - hs2011183; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p2 p4 g1 g2 w2011182 l2011185 w2011212 hR; omega); (next => clear * - j1 j2 p2 p4 g1 g2 w2011182 l2011185 w2011212 hR; omega); (next => clear * - j4 p4 g4 w2011211 hR; omega)
    clear A2011210
    rcases hs2011213 with hs2011213 | hs2011213
    ·
      have l2011214 := L1 (0) (s 4 - q) (by clear * - hs2011183; omega) (by clear * - hs2011213; omega)
      have l2011215 := L1 (0) (s 4 - q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011213; omega)
      have A2011216 := loc2t (s 2 + q)
      have w2011217 := Wc (s 2) (s 2 + q) (by ring)
      have w2011218 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2011219 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by have hR := rT_10_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011216 (by clear * - hs2011213; omega) (by clear * - hq1 hs2011202; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w2011211 l2011214 w2011217 hR; omega); (next => clear * - j2 j5 p2 p5 g2 g5 w2011211 l2011214 w2011217 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 g2 g5 g6 w2011211 l2011214 w2011217 hR; omega); (next => clear * - j2 j5 j6 p2 p5 p6 g2 g5 g6 w2011211 l2011214 w2011217 hR; omega); (next => clear * - j5 j6 p2 p5 p6 g5 g6 w2011211 l2011214 w2011218 hR; omega); (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w2011211 l2011214 w2011218 hR; omega); (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w2011211 l2011214 w2011218 hR; omega); (next => clear * - j2 j9 p9 p0 g2 g9 w2011189 l2011192 w2011218 hR; omega)
      clear A2011216
      have l2011220 := L4 (0) (s 2 + q) (by clear * - hs2011213; omega) (by clear * - hs2011219; omega)
      have l2011221 := L4 (0) (s 2 + q - 1) (by clear * - hs2011213; omega) (by clear * - hs2011219; omega)
      have A2011222 := loc2t (s 3 + q)
      have w2011223 := Wc (s 3) (s 3 + q) (by ring)
      have w2011224 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2011225 : s 3 + q = (s 5 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011222 (by clear * - m2 hs2011213; omega) (by clear * - hq1 hs2011190; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011185 w2011217 l2011220 w2011223 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011185 w2011223 w2011224 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w2011211 l2011214 w2011224 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011185 w2011223 w2011224 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w2011211 l2011214 w2011224 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011185 w2011223 w2011224 hR; omega); (next => clear * - j1 j2 p2 p9 g1 g2 w2011182 l2011185 w2011201 l2011209 w2011223 hR; omega); (next => clear * - j1 j2 p2 p9 g1 g2 w2011182 l2011185 w2011201 l2011209 w2011223 hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011185 w2011189 l2011192 w2011223 hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011185 w2011189 l2011192 w2011223 hR; omega)
      clear A2011222
      have l2011226 := L5 (0) (s 3 + q) (by clear * - hs2011225; omega) (by clear * - m5 hs2011225; omega)
      have l2011227 := L4 (0) (s 3 + q - 1) (by clear * - m2 hs2011213; omega) (by clear * - hs2011225; omega)
      have A2011228 := loc2t (s 5 + q)
      have w2011229 := Wc (s 5) (s 5 + q) (by ring)
      have w2011230 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2011231 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011228 (by clear * - hA m0 hs2011190 hs2011213 hs2011219 hs2011225; omega) (by clear * - m5 m6 m7 m8 hs2011202; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p5 g1 g2 w2011217 l2011220 w2011230 hR; omega); (next => clear * - j1 j2 p1 p2 p5 g1 g2 w2011217 l2011220 w2011230 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011185 w2011223 l2011226 w2011229 hR; omega); (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011185 w2011223 l2011226 w2011229 hR; omega)
      clear A2011228
      have l2011232 := L1 (1) (s 5 + q) (by clear * - hs2011231; omega) (by clear * - hs2011231; omega)
      have l2011233 := L1 (1) (s 5 + q - 1) (by clear * - hs2011231; omega) (by clear * - hs2011231; omega)
      have A2011234 := loc2t (s 6 + q)
      have w2011235 := Wc (s 6) (s 6 + q) (by ring)
      have w2011236 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011234 (by clear * - m5 hs2011231; omega) (by clear * - m6 m7 m8 hs2011202; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p6 g1 g6 w2011182 l2011185 w2011223 l2011226 w2011235 hR; omega); (next => clear * - j1 j2 j6 p2 p6 g1 g2 g6 w2011182 l2011185 w2011223 l2011226 w2011235 hR; omega); (next => clear * - j1 j2 p2 p6 g1 g2 w2011182 l2011185 w2011223 l2011226 w2011236 hR; omega))
    ·
      have l2011237 := L2 (0) (s 4 - q) (by clear * - hs2011213; omega) (by clear * - hs2011202 hs2011213; omega)
      have l2011238 := L1 (0) (s 4 - q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011213; omega)
      have A2011239 := loc2t (s 2 + q)
      have w2011240 := Wc (s 2) (s 2 + q) (by ring)
      have w2011241 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs2011242 : s 2 + q = (s 4 + 0 * K) := by clear * - hs2011213; omega
      clear A2011239
      have l2011243 := L4 (0) (s 2 + q) (by clear * - hs2011213; omega) (by clear * - m4 hs2011213; omega)
      have l2011244 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs2011183; omega) (by clear * - hs2011213; omega)
      have A2011245 := loc2t (s 8 + q)
      have w2011246 := Wc (s 8) (s 8 + q) (by ring)
      have w2011247 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
      have hs2011248 : s 8 + q = (s 2 + 1 * K) := by have hR := rT_18_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011245 (by clear * - hq1 hq2; omega) (by clear * - m8 hs2011202; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 p9 g5 g6 g7 w2011201 l2011209 w2011211 l2011237 w2011247 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 p9 g5 g6 g7 w2011201 l2011209 w2011211 l2011237 w2011247 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 p0 g5 g6 g7 w2011189 l2011192 w2011211 l2011237 w2011247 hR; omega); (next => clear * - j1 j2 p1 p2 p9 g1 g2 w2011201 l2011209 w2011246 hR; omega); (next => clear * - j1 j2 p1 p2 p9 g1 g2 w2011201 l2011209 w2011246 hR; omega); (next => clear * - j2 j9 p2 p9 p0 g2 g9 w2011189 l2011192 w2011246 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 p9 g5 g6 g7 w2011201 l2011209 w2011211 l2011237 w2011246 w2011247 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2011211 l2011237 w2011247 hR; omega)
      clear A2011245
      have l2011249 := L2 (1) (s 8 + q) (by clear * - hs2011248; omega) (by clear * - m8 hs2011202; omega)
      have l2011250 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2011248; omega) (by clear * - hs2011248; omega)
      have A2011251 := loc2t (s 3 + q)
      have w2011252 := Wc (s 3) (s 3 + q) (by ring)
      have w2011253 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011251 (by clear * - hs2011202 hs2011213; omega) (by clear * - hq1 hs2011190; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011185 w2011211 l2011237 w2011252 hR; omega); (next => clear * - j1 j6 j7 p6 p7 p8 g1 g6 g7 w2011182 l2011185 w2011247 l2011250 w2011252 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011185 w2011252 w2011253 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2011182 l2011185 w2011247 l2011250 w2011252 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011185 w2011252 w2011253 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w2011211 l2011237 w2011253 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011185 w2011252 w2011253 hR; omega); (next => clear * - j1 j2 p2 p9 g1 g2 w2011182 l2011185 w2011201 l2011209 w2011252 hR; omega); (next => clear * - j1 j2 p2 p9 g1 g2 w2011182 l2011185 w2011201 l2011209 w2011252 hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011185 w2011189 l2011192 w2011252 hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011185 w2011189 l2011192 w2011252 hR; omega))

theorem sub2011179 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A2011180 := loc2t (s 1 + q)
  have w2011181 := Wc (s 1) (s 1 + q) (by ring)
  have w2011182 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2011183 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) ∨ s 1 + q = (s 8 + 0 * K) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_4_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011180 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 g1 w2011182 hR; omega); (next => clear * - j1 g1 w2011182 hR; omega); (next => clear * - j1 j2 p2 g1 g2 w2011182 hR; omega); (next => clear * - j1 j2 p2 g1 g2 w2011182 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j5 p5 g1 g5 w2011181 w2011182 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p6 g1 g6 w2011181 w2011182 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j7 p7 g1 g7 w2011181 w2011182 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2011182 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2011182 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w2011181 hR; omega); (next => clear * - j1 p1 g1 w2011181 hR; omega)
  clear A2011180
  rcases hs2011183 with hs2011183 | hs2011183 | hs2011183 | hs2011183 | hs2011183 | hs2011183 | hs2011183 | hs2011183
  ·
    have l2011184 := L3 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have l2011185 := L3 (0) (s 1 + q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    exact sub2011186 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs2011183
  ·
    have l2011254 := L4 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - m4 hs2011183; omega)
    have l2011255 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2011183; omega) (by clear * - hs2011183; omega)
    have A2011256 := loc2t (s 0 + q)
    have w2011257 := Wc (s 0) (s 0 + q) (by ring)
    have w2011258 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2011259 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011256 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 k3 p2 p3 g1 g2 w2011182 l2011255 w2011258 hR; omega); (next => clear * - j1 p1 g1 w2011257 hR; omega); (next => clear * - j1 p1 g1 w2011257 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2011257 w2011258 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011257 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w2011182 l2011255 w2011258 hR; omega)
    clear A2011256
    have l2011260 := L3 (0) (s 0 + q) (by clear * - hs2011259; omega) (by clear * - m0 hs2011183; omega)
    have l2011261 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2011259; omega) (by clear * - hs2011259; omega)
    have A2011262 := loc2t (s 3 + q)
    have w2011263 := Wc (s 3) (s 3 + q) (by ring)
    have w2011264 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2011265 : s 3 + q = (s 5 + 0 * K) := by have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011262 (by clear * - m1 m2 hs2011183; omega) (by clear * - hq1 hs2011259; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011255 w2011263 w2011264 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011255 w2011263 w2011264 hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w2011181 l2011254 w2011264 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011255 w2011263 w2011264 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w2011181 l2011254 w2011264 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011255 w2011263 w2011264 hR; omega); (next => clear * - j2 j5 j6 j7 p2 p3 p5 p6 p7 g2 g5 g6 g7 w2011181 l2011254 w2011264 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w2011182 l2011255 w2011263 w2011264 hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011255 w2011258 l2011261 w2011263 hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011255 w2011258 l2011261 w2011263 hR; omega)
    clear A2011262
    have l2011266 := L5 (0) (s 3 + q) (by clear * - hs2011265; omega) (by clear * - m5 hs2011265; omega)
    have l2011267 := L4 (0) (s 3 + q - 1) (by clear * - m1 m2 hs2011183; omega) (by clear * - hs2011265; omega)
    have A2011268 := loc2t (s 2 + q)
    have w2011269 := Wc (s 2) (s 2 + q) (by ring)
    have w2011270 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2011271 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m1 m2 hs2011183 hs2011265; omega
    clear A2011268
    have l2011272 := L4 (0) (s 2 + q) (by clear * - hs2011271; omega) (by clear * - hs2011271; omega)
    have l2011273 := L4 (0) (s 2 + q - 1) (by clear * - hs2011271; omega) (by clear * - hs2011271; omega)
    have A2011274 := loc2t (s 4 + q)
    have w2011275 := Wc (s 4) (s 4 + q) (by ring)
    have w2011276 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2011277 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011274 (by clear * - m3 hs2011265; omega) (by clear * - hq1 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 j6 p2 p3 p6 g1 g2 g6 w2011182 l2011255 w2011263 w2011264 l2011266 l2011267 w2011275 hR; omega); (next => clear * - j1 j2 j6 p2 p3 p6 g1 g2 g6 w2011182 l2011255 w2011263 w2011264 l2011266 l2011267 w2011275 hR; omega); (next => clear * - j1 j6 j7 p6 p7 g1 g6 g7 w2011181 w2011182 l2011254 l2011255 w2011263 l2011266 w2011275 hR; omega); (next => clear * - j1 j6 j7 p6 p7 g1 g6 g7 w2011181 w2011182 l2011254 l2011255 w2011263 l2011266 w2011275 hR; omega); (next => clear * - j6 j7 p4 p6 p7 g6 g7 w2011263 l2011266 w2011276 hR; omega); (next => clear * - j1 j2 j9 p2 p4 p9 p0 g1 g2 g9 w2011182 l2011255 w2011258 l2011261 w2011276 hR; omega); (next => clear * - j1 j2 j9 p2 p4 p9 p0 g1 g2 g9 w2011182 l2011255 w2011258 l2011261 w2011276 hR; omega); (next => clear * - j1 j2 p2 p4 p0 g1 g2 w2011182 l2011255 w2011258 l2011261 w2011276 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011264 l2011267 w2011275 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w2011264 l2011267 w2011275 hR; omega)
    clear A2011274
    have l2011278 := L5 (0) (s 4 + q) (by clear * - hs2011277; omega) (by clear * - hs2011277; omega)
    have l2011279 := L5 (0) (s 4 + q - 1) (by clear * - hs2011277; omega) (by clear * - hs2011277; omega)
    have A2011280 := loc2t (s 5 + q)
    have w2011281 := Wc (s 5) (s 5 + q) (by ring)
    have w2011282 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2011283 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011280 (by clear * - hA m6 m7 m8 m9 hlast hs2011183 hs2011259 hs2011265 hs2011277; omega) (by clear * - m6 m7 m8 m9 hlast hs2011259 hs2011277; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011255 w2011263 l2011266 w2011281 hR; omega); (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011255 w2011263 l2011266 w2011281 hR; omega)
    clear A2011280
    have l2011284 := L1 (1) (s 5 + q) (by clear * - hs2011283; omega) (by clear * - hs2011283; omega)
    have l2011285 := L1 (1) (s 5 + q - 1) (by clear * - hs2011283; omega) (by clear * - hs2011283; omega)
    have A2011286 := loc2t (s 6 + q)
    have w2011287 := Wc (s 6) (s 6 + q) (by ring)
    have w2011288 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011286 (by clear * - hs2011277 hs2011283; omega) (by clear * - m6 m7 m8 m9 hlast hs2011259; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p6 g1 g6 w2011182 l2011255 w2011263 l2011266 w2011287 hR; omega); (next => clear * - j1 j2 j6 p2 p6 g1 g2 g6 w2011182 l2011255 w2011263 l2011266 w2011287 hR; omega); (next => clear * - j1 j2 p2 p6 g1 g2 w2011182 l2011255 w2011263 l2011266 w2011288 hR; omega))
  ·
    have l2011289 := L4 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have l2011290 := L4 (0) (s 1 + q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have A2011291 := loc2t (s 0 + q)
    have w2011292 := Wc (s 0) (s 0 + q) (by ring)
    have w2011293 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2011294 : s 0 + q = (s 3 + 0 * K) := by have hR := rT_2_10 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011291 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k3 p2 p3 p4 g1 g2 g4 w2011182 l2011290 w2011293 hR; omega); (next => clear * - j1 p1 g1 w2011292 hR; omega); (next => clear * - j1 p1 g1 w2011292 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2011292 w2011293 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011292 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w2011292 w2011293 hR; omega); (next => clear * - j0 j4 p1 p4 g0 g4 w2011182 l2011290 w2011293 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w2011182 l2011290 w2011293 hR; omega)
    clear A2011291
    have l2011295 := L3 (0) (s 0 + q) (by clear * - hs2011294; omega) (by clear * - m3 hs2011294; omega)
    have l2011296 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2011294; omega) (by clear * - hs2011294; omega)
    have A2011297 := loc2t (s 2 + q)
    have w2011298 := Wc (s 2) (s 2 + q) (by ring)
    have w2011299 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011297 (by clear * - m1 hs2011183; omega) (by clear * - hq1 m2 hs2011294; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011290 w2011298 hR; omega); (next => clear * - j1 j2 j5 p2 p5 g1 g2 g5 w2011182 l2011290 w2011298 hR; omega); (next => clear * - j1 j2 j5 p2 p5 g1 g2 g5 w2011182 l2011290 w2011298 hR; omega); (next => clear * - j1 j5 p2 p5 g1 g5 w2011182 l2011290 w2011299 hR; omega); (next => clear * - j1 j2 j5 j6 p2 p5 p6 g1 g2 g5 g6 w2011182 l2011290 w2011298 hR; omega); (next => clear * - j1 j5 j6 p2 p5 p6 g1 g5 g6 w2011182 l2011290 w2011299 hR; omega); (next => clear * - j1 j2 j5 j6 j7 p2 p5 p6 p7 g1 g2 g5 g6 g7 w2011182 l2011290 w2011298 hR; omega); (next => clear * - j1 j5 j6 j7 p2 p5 p6 p7 g1 g5 g6 g7 w2011182 l2011290 w2011299 hR; omega); (next => clear * - j0 j2 j3 j4 j9 k3 p1 p3 p4 p9 p0 g2 g4 g9 w2011182 l2011290 w2011299 hR; omega); (next => clear * - j0 j2 j3 j4 j9 k3 p1 p3 p4 p9 p0 g2 g4 g9 w2011182 l2011290 w2011299 hR; omega); (next => clear * - j0 j2 j3 j4 k3 p1 p3 p4 p0 g2 g4 w2011182 l2011290 w2011299 hR; omega))
  ·
    have l2011300 := L5 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have l2011301 := L5 (0) (s 1 + q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have A2011302 := loc2t (s 2 + q)
    have w2011303 := Wc (s 2) (s 2 + q) (by ring)
    have w2011304 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2011305 : ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by have hR := rT_12_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011302 (by clear * - m1 hs2011183; omega) (by clear * - hq1 m2 m3 m4 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011301 w2011303 hR; omega); (next => clear * - j1 j2 j6 p2 p6 g1 g2 g6 w2011182 l2011301 w2011303 hR; omega); (next => clear * - j1 j2 j6 p2 p6 g1 g2 g6 w2011182 l2011301 w2011303 hR; omega); (next => clear * - j1 j6 p2 p6 g1 g6 w2011182 l2011301 w2011304 hR; omega); (next => clear * - j1 j6 j7 p2 p6 p7 g1 g6 g7 w2011182 l2011301 w2011304 hR; omega); (next => clear * - j1 j6 j7 p2 p6 p7 g1 g6 g7 w2011182 l2011301 w2011304 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j9 k3 k5 p1 p2 p3 p4 p5 p9 p0 g2 g4 g9 w2011181 w2011182 l2011300 l2011301 w2011304 hR; omega); (next => clear * - j2 j9 p9 g2 g9 w2011303 w2011304 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011303 hR; omega); (next => clear * - j1 p1 p2 g1 w2011304 hR; omega)
    clear A2011302
    have l2011306 := L9 (0) (s 2 + q) (by clear * - hs2011305; omega) (by clear * - hs2011305; omega)
    have l2011307 := L9 (0) (s 2 + q - 1) (by clear * - hs2011305; omega) (by clear * - hs2011305; omega)
    have A2011308 := loc2t (s 4 + q)
    have w2011309 := Wc (s 4) (s 4 + q) (by ring)
    have w2011310 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2011311 : ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011308 (by clear * - m2 m3 hs2011305; omega) (by clear * - hq1 m4 hs2011183; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 j4 p1 p2 g1 g2 g4 w2011303 l2011306 w2011309 w2011310 hR; omega); (next => clear * - j0 j2 j3 j4 k3 p3 p4 p0 g2 g4 w2011304 l2011307 w2011309 hR; omega)
    clear A2011308
    have l2011312 := L9 (0) (s 4 + q) (by clear * - hs2011311; omega) (by clear * - hs2011311; omega)
    have l2011313 := L9 (0) (s 4 + q - 1) (by clear * - hs2011311; omega) (by clear * - hs2011311; omega)
    have A2011314 := loc2t (s 0 + q)
    have w2011315 := Wc (s 0) (s 0 + q) (by ring)
    have w2011316 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2011317 : s 0 + q = (s 5 + 0 * K) := by have hR := rT_2_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011314 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p0 g1 g2 w2011303 l2011306 w2011316 hR; omega); (next => clear * - j1 p1 g1 w2011315 hR; omega); (next => clear * - j1 p1 g1 w2011315 hR; omega); (next => clear * - j0 j2 p0 g0 g2 w2011304 l2011307 w2011315 hR; omega); (next => clear * - j0 j2 p0 g0 g2 w2011304 l2011307 w2011315 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w2011303 l2011306 w2011310 l2011313 w2011315 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w2011303 l2011306 w2011310 l2011313 w2011315 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011303 l2011306 w2011309 l2011312 w2011315 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011303 l2011306 w2011309 l2011312 w2011315 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p2 p0 g1 g2 w2011182 l2011301 w2011303 l2011306 w2011316 hR; omega)
    clear A2011314
    have l2011318 := L5 (0) (s 0 + q) (by clear * - hs2011317; omega) (by clear * - m0 hs2011183; omega)
    have l2011319 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2011317; omega) (by clear * - hs2011317; omega)
    have A2011320 := loc2t (s 3 + q)
    have w2011321 := Wc (s 3) (s 3 + q) (by ring)
    have w2011322 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2011323 : ((s 9 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m2 m3 hs2011305 hs2011311; omega
    clear A2011320
    have l2011324 := L9 (0) (s 3 + q) (by clear * - hs2011323; omega) (by clear * - hs2011323; omega)
    have l2011325 := L9 (0) (s 3 + q - 1) (by clear * - hs2011323; omega) (by clear * - hs2011323; omega)
    have A2011326 := loc2t (s 5 + q)
    have w2011327 := Wc (s 5) (s 5 + q) (by ring)
    have w2011328 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011326 (by clear * - m2 m3 m4 hs2011305; omega) (by clear * - hq1 hs2011317; omega); clear * - j1 j2 p2 g1 g2 w2011182 l2011301 w2011303 l2011306 w2011327 hR; omega)
  ·
    have l2011329 := L6 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have l2011330 := L6 (0) (s 1 + q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have A2011331 := loc2u (s 8 - q)
    have w2011332 := Wc (s 8 - q) (s 8) (by ring)
    have w2011333 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs2011334 : s 8 - q = (s 4 + 0 * K) := by have hR := rU_24_36 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011331 (by clear * - m7 hs2011183; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 p7 p8 g1 g7 w2011182 l2011330 w2011333 hR; omega); (next => clear * - j1 j7 p7 p8 g1 g7 w2011182 l2011330 w2011333 hR; omega); (next => clear * - j1 j2 j7 p2 p7 p8 g1 g2 g7 w2011182 l2011330 w2011333 hR; omega); (next => clear * - j1 j2 j7 p2 p7 p8 g1 g2 g7 w2011182 l2011330 w2011333 hR; omega); (next => clear * - j0 j1 j2 j3 j7 j9 k3 p1 p2 p3 p7 p8 p9 p0 g1 g2 g7 g9 w2011182 l2011330 w2011332 w2011333 hR; omega); (next => clear * - hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2011333 hR; omega); (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2011333 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2011333 hR; omega); (next => clear * - j6 j7 p6 p7 p8 g6 g7 w2011333 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w2011182 l2011330 w2011332 hR; omega); (next => clear * - j8 p8 g8 w2011332 hR; omega); (next => clear * - j8 p8 g8 w2011332 hR; omega)
    clear A2011331
    have l2011335 := L4 (0) (s 8 - q) (by clear * - hs2011334; omega) (by clear * - m4 hs2011334; omega)
    have l2011336 := L3 (0) (s 8 - q - 1) (by clear * - m3 hs2011334; omega) (by clear * - hs2011334; omega)
    have A2011337 := loc2t (s 2 + q)
    have w2011338 := Wc (s 2) (s 2 + q) (by ring)
    have w2011339 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_14_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011337 (by clear * - m1 hs2011183; omega) (by clear * - m2 m3 hs2011334; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011330 w2011338 hR; omega); (next => clear * - j1 j2 j7 p2 p7 g1 g2 g7 w2011182 l2011330 w2011338 hR; omega); (next => clear * - j1 j2 j7 p2 p7 g1 g2 g7 w2011182 l2011330 w2011338 hR; omega))
  ·
    have l2011340 := L7 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have l2011341 := L7 (0) (s 1 + q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have A2011342 := loc2t (s 2 + q)
    have w2011343 := Wc (s 2) (s 2 + q) (by ring)
    have w2011344 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2011345 : s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) ∨ ((s 9 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011342 (by clear * - m1 hs2011183; omega) (by clear * - hq1 m2 m3 m4 m5 m6 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011341 w2011343 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j9 p9 g2 g9 w2011343 w2011344 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011343 hR; omega); (next => clear * - j1 p1 p2 g1 w2011344 hR; omega)
    clear A2011342
    rcases hs2011345 with hs2011345 | hs2011345 | hs2011345
    ·
      have l2011346 := L8 (0) (s 2 + q) (by clear * - hs2011345; omega) (by clear * - m8 hs2011345; omega)
      have l2011347 := L7 (0) (s 2 + q - 1) (by clear * - m1 hs2011183; omega) (by clear * - hs2011345; omega)
      have A2011348 := loc2u (s 8 - q)
      have w2011349 := Wc (s 8 - q) (s 8) (by ring)
      have w2011350 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      have hs2011351 : s 8 - q = (s 2 + 0 * K) := by clear * - hs2011345; omega
      clear A2011348
      have l2011352 := L2 (0) (s 8 - q) (by clear * - hs2011345; omega) (by clear * - m2 hs2011345; omega)
      have l2011353 := L1 (0) (s 8 - q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011345; omega)
      have A2011354 := loc2t (s 4 + q)
      have w2011355 := Wc (s 4) (s 4 + q) (by ring)
      have w2011356 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs2011357 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) ∨ ((s 9 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011354 (by clear * - m2 m3 hs2011345; omega) (by clear * - hq1 m4 m5 m6 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 p9 g4 g9 w2011355 w2011356 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w2011355 w2011356 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p5 p6 p7 g1 g5 g6 g7 w2011181 l2011340 w2011355 hR; omega)
      clear A2011354
      rcases hs2011357 with hs2011357 | hs2011357
      ·
        have l2011358 := L8 (0) (s 4 + q) (by clear * - hs2011357; omega) (by clear * - hs2011357; omega)
        have l2011359 := L8 (0) (s 4 + q - 1) (by clear * - hs2011357; omega) (by clear * - hs2011357; omega)
        have A2011360 := loc2t (s 0 + q)
        have w2011361 := Wc (s 0) (s 0 + q) (by ring)
        have w2011362 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
        have hs2011363 : s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011360 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j5 j6 j7 j9 k9 p1 p5 p6 p7 p9 p0 g1 g5 g6 g7 w2011181 l2011340 w2011355 l2011358 w2011362 hR; omega); (next => clear * - j1 p1 g1 w2011361 hR; omega); (next => clear * - j1 p1 g1 w2011361 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2011361 w2011362 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011361 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w2011343 l2011346 w2011356 l2011359 w2011361 hR; omega); (next => clear * - j1 j2 p1 p2 p4 g1 g2 w2011343 l2011346 w2011356 l2011359 w2011361 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011343 l2011346 w2011355 l2011358 w2011361 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011343 l2011346 w2011355 l2011358 w2011361 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 g1 g6 g7 w2011181 l2011340 w2011361 hR; omega); (next => clear * - j0 j1 j2 j4 j5 k5 p1 p2 p5 g1 g2 g4 w2011343 l2011346 w2011356 l2011359 w2011361 w2011362 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2011181 l2011340 w2011361 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2011181 l2011340 w2011361 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j9 k9 p1 p5 p6 p7 p9 p0 g5 g6 g7 w2011182 l2011341 w2011355 l2011358 w2011362 hR; omega)
        clear A2011360
        have l2011364 := L7 (0) (s 0 + q) (by clear * - hs2011363; omega) (by clear * - m0 hs2011183; omega)
        have l2011365 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs2011363; omega) (by clear * - hs2011363; omega)
        have A2011366 := loc2t (s 3 + q)
        have w2011367 := Wc (s 3) (s 3 + q) (by ring)
        have w2011368 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs2011369 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m2 m3 hs2011345 hs2011357; omega
        clear A2011366
        have l2011370 := L8 (0) (s 3 + q) (by clear * - hs2011369; omega) (by clear * - hs2011369; omega)
        have l2011371 := L8 (0) (s 3 + q - 1) (by clear * - hs2011369; omega) (by clear * - hs2011369; omega)
        have A2011372 := loc2t (s 7 + q)
        have w2011373 := Wc (s 7) (s 7 + q) (by ring)
        have w2011374 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011372 (by clear * - m4 m5 m6 hs2011357; omega) (by clear * - hq1 hs2011363; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011341 w2011343 l2011346 w2011373 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w2011355 l2011358 w2011374 hR; omega); (next => clear * - j0 j5 j6 j7 j9 k9 p1 p5 p6 p7 p9 p0 g5 g6 g7 w2011182 l2011341 w2011355 l2011358 w2011373 hR; omega))
      ·
        have l2011375 := L9 (0) (s 4 + q) (by clear * - hs2011357; omega) (by clear * - hs2011357; omega)
        have l2011376 := L9 (0) (s 4 + q - 1) (by clear * - hs2011357; omega) (by clear * - hs2011357; omega)
        have A2011377 := loc2t (s 0 + q)
        have w2011378 := Wc (s 0) (s 0 + q) (by ring)
        have w2011379 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
        exfalso; (have hR := rT_2_16 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011377 (by clear * - hq1 hq2; omega) (by clear * - m0 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w2011355 l2011375 w2011379 hR; omega); (next => clear * - j1 p1 g1 w2011378 hR; omega); (next => clear * - j1 p1 g1 w2011378 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w2011378 w2011379 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011378 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w2011356 l2011376 w2011378 w2011379 hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 p4 p0 g1 g2 w2011356 l2011376 w2011378 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2011356 l2011376 w2011378 hR; omega); (next => clear * - j0 j4 p0 g0 g4 w2011356 l2011376 w2011378 hR; omega); (next => clear * - j1 j6 j7 p1 p6 p7 g1 g6 g7 w2011181 l2011340 w2011378 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w2011355 l2011375 w2011378 w2011379 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w2011181 l2011340 w2011378 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w2011355 l2011375 w2011378 w2011379 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w2011355 l2011375 w2011379 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w2011182 l2011341 w2011355 l2011375 w2011379 hR; omega))
    ·
      have l2011380 := L8 (0) (s 2 + q) (by clear * - hs2011345; omega) (by clear * - hs2011345; omega)
      have l2011381 := L8 (0) (s 2 + q - 1) (by clear * - hs2011345; omega) (by clear * - hs2011345; omega)
      have A2011382 := loc2t (s 4 + q)
      have w2011383 := Wc (s 4) (s 4 + q) (by ring)
      have w2011384 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011382 (by clear * - m2 m3 hs2011345; omega) (by clear * - hq1 m4 m5 m6 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w2011181 l2011340 w2011344 l2011381 w2011383 hR; omega); (next => clear * - j5 j6 j7 j9 p2 p5 p6 p7 p9 g5 g6 g7 g9 w2011181 l2011340 w2011344 l2011381 w2011383 hR; omega); (next => clear * - j3 j5 j6 j7 p2 p3 p4 p5 p6 p7 g3 g5 g6 g7 w2011181 l2011340 w2011343 w2011344 l2011380 l2011381 w2011383 w2011384 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w2011383 w2011384 hR; omega); (next => clear * - j1 j5 j6 j7 p1 p5 p6 p7 g1 g5 g6 g7 w2011181 l2011340 w2011383 hR; omega))
    ·
      have l2011385 := L9 (0) (s 2 + q) (by clear * - hs2011345; omega) (by clear * - hs2011345; omega)
      have l2011386 := L9 (0) (s 2 + q - 1) (by clear * - hs2011345; omega) (by clear * - hs2011345; omega)
      have A2011387 := loc2t (s 4 + q)
      have w2011388 := Wc (s 4) (s 4 + q) (by ring)
      have w2011389 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011387 (by clear * - m2 m3 hs2011345; omega) (by clear * - hq1 m4 m5 m6 hs2011183; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 j7 p2 p5 p6 p7 g5 g6 g7 w2011181 l2011340 w2011344 l2011386 w2011388 hR; omega); (next => clear * - j1 j2 j4 p1 p2 g1 g2 g4 w2011343 l2011385 w2011388 w2011389 hR; omega); (next => clear * - j0 j2 j3 j4 k3 p3 p4 p0 g2 g4 w2011344 l2011386 w2011388 hR; omega))
  ·
    have l2011390 := L8 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - m8 hs2011183; omega)
    have l2011391 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs2011183; omega) (by clear * - hs2011183; omega)
    have A2011392 := loc2t (s 2 + q)
    have w2011393 := Wc (s 2) (s 2 + q) (by ring)
    have w2011394 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2011395 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011392 (by clear * - m1 hs2011183; omega) (by clear * - hq1 m2 m3 m4 m5 m6 m7 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w2011181 l2011390 w2011393 hR; omega); (next => clear * - j2 j9 p2 p9 g2 g9 w2011181 l2011390 w2011393 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011393 hR; omega); (next => clear * - j1 p1 p2 g1 w2011394 hR; omega)
    clear A2011392
    have l2011396 := L8 (0) (s 2 + q) (by clear * - hs2011395; omega) (by clear * - hs2011395; omega)
    have l2011397 := L8 (0) (s 2 + q - 1) (by clear * - hs2011395; omega) (by clear * - hs2011395; omega)
    have A2011398 := loc2t (s 8 + q)
    have w2011399 := Wc (s 8) (s 8 + q) (by ring)
    have w2011400 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2011401 : ((s 9 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) := by have hR := rT_18_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011398 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs2011183; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p2 p8 g1 g2 w2011182 l2011391 w2011393 l2011396 w2011400 hR; omega); (next => clear * - j1 j2 p2 p8 g1 g2 w2011182 l2011391 w2011393 l2011396 w2011400 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011393 l2011396 w2011399 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011393 l2011396 w2011399 hR; omega)
    clear A2011398
    have l2011402 := L9 (0) (s 8 + q) (by clear * - hs2011401; omega) (by clear * - hs2011401; omega)
    have l2011403 := L9 (0) (s 8 + q - 1) (by clear * - hs2011401; omega) (by clear * - hs2011401; omega)
    have A2011404 := loc2t (s 4 + q)
    have w2011405 := Wc (s 4) (s 4 + q) (by ring)
    have w2011406 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011404 (by clear * - m2 m3 hs2011395; omega) (by clear * - m4 m5 m6 m7 hs2011401; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w2011399 w2011400 l2011402 l2011403 w2011405 hR; omega); (next => clear * - j1 j2 j4 p2 p8 g1 g2 g4 w2011182 l2011391 w2011393 l2011396 w2011400 l2011403 w2011405 w2011406 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p8 p0 g1 g2 g4 w2011182 l2011391 w2011400 l2011403 w2011405 hR; omega))
  ·
    have l2011407 := L9 (0) (s 1 + q) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have l2011408 := L9 (0) (s 1 + q - 1) (by clear * - hs2011183; omega) (by clear * - hs2011183; omega)
    have A2011409 := loc2t (s 2 + q)
    have w2011410 := Wc (s 2) (s 2 + q) (by ring)
    have w2011411 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_20_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A2011409 (by clear * - m1 hs2011183; omega) (by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hs2011183; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j2 p2 g1 g2 w2011182 l2011408 w2011410 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w2011410 hR; omega); (next => clear * - j1 p1 p2 g1 w2011411 hR; omega))
theorem sub3009039 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    (hs3009036 : s 0 + q = (s 3 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w3009034 := Wc (s 0) (s 0 + q) (by ring)
  have w3009035 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3009037 := L3 (0) (s 0 + q) (by clear * - hs3009036; omega) (by clear * - m3 hs3009036; omega)
  have l3009038 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3009036; omega) (by clear * - hs3009036; omega)
  have A3009040 := loc2u (s 3 - q)
  have w3009041 := Wc (s 3 - q) (s 3) (by ring)
  have w3009042 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
  have hs3009043 : s 3 - q = (s 0 + 0 * K) := by clear * - hs3009036; omega
  clear A3009040
  have l3009044 := L0 (0) (s 3 - q) (by clear * - hs3009036; omega) (by clear * - m0 hs3009036; omega)
  have l3009045 := L9 (-1) (s 3 - q - 1) (by clear * - m9 hlast hs3009036; omega) (by clear * - hs3009036; omega)
  have A3009046 := loc2t (s 3 + q)
  have w3009047 := Wc (s 3) (s 3 + q) (by ring)
  have w3009048 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs3009049 : s 3 + q = (s 5 + 0 * K) ∨ s 3 + q = (s 6 + 0 * K) ∨ s 3 + q = (s 7 + 0 * K) := by have hR := rT_8_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009046 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs3009036; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009034 l3009037 w3009048 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009034 l3009037 w3009048 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009034 l3009037 w3009047 w3009048 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009034 l3009037 w3009047 w3009048 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009034 l3009037 w3009047 w3009048 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009034 l3009037 w3009047 w3009048 hR; omega); (next => clear * - j3 j8 p8 g3 g8 w3009047 w3009048 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009034 l3009037 w3009047 w3009048 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3009034 w3009035 l3009037 l3009038 w3009047 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w3009034 w3009035 l3009037 l3009038 w3009047 hR; omega)
  clear A3009046
  rcases hs3009049 with hs3009049 | hs3009049 | hs3009049
  ·
    have l3009050 := L5 (0) (s 3 + q) (by clear * - hs3009049; omega) (by clear * - m5 hs3009049; omega)
    have l3009051 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs3009049; omega) (by clear * - hs3009049; omega)
    have A3009052 := loc2t (s 5 + q)
    have w3009053 := Wc (s 5) (s 5 + q) (by ring)
    have w3009054 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3009055 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009052 (by clear * - hA m5 m6 m7 m8 m9 hlast hs3009036 hs3009049; omega) (by clear * - m5 m6 m7 m8 m9 hlast hs3009036; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p5 g1 g2 w3009048 l3009051 w3009054 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p5 g1 g2 w3009048 l3009051 w3009054 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3009034 l3009037 w3009047 l3009050 w3009053 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3009034 l3009037 w3009047 l3009050 w3009053 hR; omega)
    clear A3009052
    have l3009056 := L1 (1) (s 5 + q) (by clear * - hs3009055; omega) (by clear * - hs3009055; omega)
    have l3009057 := L1 (1) (s 5 + q - 1) (by clear * - hs3009055; omega) (by clear * - hs3009055; omega)
    have A3009058 := loc2t (s 6 + q)
    have w3009059 := Wc (s 6) (s 6 + q) (by ring)
    have w3009060 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009058 (by clear * - m5 hs3009055; omega) (by clear * - m6 m7 m8 m9 hlast hs3009036; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j6 p1 p6 g1 g6 w3009034 l3009037 w3009047 l3009050 w3009059 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p6 g1 g2 g6 w3009034 l3009037 w3009047 l3009050 w3009059 hR; omega); (next => clear * - j1 j2 p1 p2 p6 g1 g2 w3009034 l3009037 w3009047 l3009050 w3009060 hR; omega))
  ·
    have l3009061 := L6 (0) (s 3 + q) (by clear * - hs3009049; omega) (by clear * - m6 hs3009049; omega)
    have l3009062 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs3009049; omega) (by clear * - hs3009049; omega)
    have A3009063 := loc2t (s 1 + q)
    have w3009064 := Wc (s 1) (s 1 + q) (by ring)
    have w3009065 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3009066 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by have hR := rT_8_12 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009063 (by clear * - m0 hs3009036; omega) (by clear * - m1 m2 hs3009049; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 p2 p3 p5 g2 g5 w3009048 l3009062 w3009064 hR; omega); (next => clear * - j1 j2 j5 p2 p3 p5 g1 g2 g5 w3009048 l3009062 w3009065 hR; omega); (next => clear * - j1 j2 j5 p2 p3 p5 g1 g2 g5 w3009048 l3009062 w3009065 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w3009048 l3009062 w3009065 hR; omega)
    clear A3009063
    have l3009067 := L3 (0) (s 1 + q) (by clear * - hs3009066; omega) (by clear * - hs3009066; omega)
    have l3009068 := L3 (0) (s 1 + q - 1) (by clear * - hs3009066; omega) (by clear * - hs3009066; omega)
    have A3009069 := loc2t (s 6 + q)
    have w3009070 := Wc (s 6) (s 6 + q) (by ring)
    have w3009071 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs3009072 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by have hR := rT_22_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009069 (by clear * - hA m4 m5 hs3009036 hs3009049 hs3009066; omega) (by clear * - m6 m7 m8 m9 hlast hs3009036; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w3009048 l3009062 w3009071 hR; omega); (next => clear * - j1 j2 p1 p2 p3 p6 g1 g2 w3009048 l3009062 w3009071 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3009034 l3009037 w3009047 l3009061 w3009070 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3009034 l3009037 w3009047 l3009061 w3009070 hR; omega)
    clear A3009069
    have l3009073 := L1 (1) (s 6 + q) (by clear * - hs3009072; omega) (by clear * - hs3009072; omega)
    have l3009074 := L1 (1) (s 6 + q - 1) (by clear * - hs3009072; omega) (by clear * - hs3009072; omega)
    have A3009075 := loc2t (s 7 + q)
    have w3009076 := Wc (s 7) (s 7 + q) (by ring)
    have w3009077 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (have hR := rT_24_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009075 (by clear * - m6 hs3009072; omega) (by clear * - m7 m8 m9 hlast hs3009036; omega); rcases hR with hR | hR | hR; (next => clear * - j1 j7 p1 p7 g1 g7 w3009034 l3009037 w3009047 l3009061 w3009076 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p7 g1 g2 g7 w3009034 l3009037 w3009047 l3009061 w3009076 hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w3009034 l3009037 w3009047 l3009061 w3009077 hR; omega))
  ·
    have l3009078 := L7 (0) (s 3 + q) (by clear * - hs3009049; omega) (by clear * - m7 hs3009049; omega)
    have l3009079 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs3009049; omega) (by clear * - hs3009049; omega)
    have A3009080 := loc2t (s 1 + q)
    have w3009081 := Wc (s 1) (s 1 + q) (by ring)
    have w3009082 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3009083 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009080 (by clear * - m0 hs3009036; omega) (by clear * - m1 m2 hs3009049; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w3009048 l3009079 w3009081 hR; omega); (next => clear * - j1 j2 j5 j6 p2 p3 p5 p6 g1 g2 g5 g6 w3009048 l3009079 w3009082 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w3009081 w3009082 hR; omega); (next => clear * - j1 j2 j6 p2 p3 p6 g1 g2 g6 w3009048 l3009079 w3009082 hR; omega); (next => clear * - j1 j2 j6 p2 p3 p6 g1 g2 g6 w3009048 l3009079 w3009082 hR; omega); (next => clear * - j1 j2 p2 p3 g1 g2 w3009048 l3009079 w3009082 hR; omega)
    clear A3009080
    have l3009084 := L3 (0) (s 1 + q) (by clear * - hs3009083; omega) (by clear * - hs3009083; omega)
    have l3009085 := L3 (0) (s 1 + q - 1) (by clear * - hs3009083; omega) (by clear * - hs3009083; omega)
    have A3009086 := loc2t (s 2 + q)
    have w3009087 := Wc (s 2) (s 2 + q) (by ring)
    have w3009088 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3009089 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by have hR := rT_8_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009086 (by clear * - m1 hs3009083; omega) (by clear * - m2 hs3009049; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w3009034 l3009037 w3009087 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3009048 l3009079 w3009087 hR; omega); (next => clear * - j5 j6 p3 p5 p6 g5 g6 w3009048 l3009079 w3009087 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w3009087 w3009088 hR; omega); (next => clear * - j2 j6 p3 p6 g2 g6 w3009048 l3009079 w3009088 hR; omega); (next => clear * - j2 j6 p3 p6 g2 g6 w3009048 l3009079 w3009088 hR; omega); (next => clear * - hR; omega)
    clear A3009086
    have l3009090 := L6 (0) (s 2 + q) (by clear * - hs3009089; omega) (by clear * - hs3009089; omega)
    have l3009091 := L6 (0) (s 2 + q - 1) (by clear * - hs3009089; omega) (by clear * - hs3009089; omega)
    have A3009092 := loc2t (s 4 + q)
    have w3009093 := Wc (s 4) (s 4 + q) (by ring)
    have w3009094 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3009095 : s 4 + q = (s 9 + 0 * K) := by have hR := rT_16_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009092 (by clear * - hs3009049 hs3009083; omega) (by clear * - hq1 m4 m5 hs3009089; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j3 j5 j6 p5 p6 g3 g5 g6 w3009047 w3009048 l3009078 l3009079 w3009093 hR; omega); (next => clear * - j5 j6 j9 p3 p5 p6 p9 p0 g5 g6 g9 w3009035 l3009038 w3009048 l3009079 w3009093 hR; omega); (next => clear * - j3 j5 j6 p4 p5 p6 g3 g5 g6 w3009048 l3009079 w3009093 w3009094 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w3009034 w3009035 l3009037 l3009038 w3009094 hR; omega); (next => clear * - j1 j2 p1 p2 p4 p0 g1 g2 w3009034 w3009035 l3009037 l3009038 w3009094 hR; omega); (next => clear * - j1 j4 p1 p4 g1 g4 w3009081 l3009084 w3009093 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w3009048 l3009079 w3009093 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p5 p6 g2 g5 g6 w3009048 l3009079 w3009093 hR; omega)
    clear A3009092
    have l3009096 := L9 (0) (s 4 + q) (by clear * - hs3009095; omega) (by clear * - m9 hlast hs3009095; omega)
    have l3009097 := L8 (0) (s 4 + q - 1) (by clear * - m8 hs3009095; omega) (by clear * - hs3009095; omega)
    have A3009098 := loc2t (s 5 + q)
    have w3009099 := Wc (s 5) (s 5 + q) (by ring)
    have w3009100 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3009101 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009098 (by clear * - m4 hs3009095; omega) (by clear * - hq1 m5 hs3009089; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w3009048 l3009079 w3009099 hR; omega); (next => clear * - j1 j2 p1 p2 p5 p0 g1 g2 w3009035 l3009038 w3009093 l3009096 w3009100 hR; omega); (next => clear * - j1 j2 p1 p2 p5 p0 g1 g2 w3009035 l3009038 w3009093 l3009096 w3009100 hR; omega); (next => clear * - j2 j5 j6 p2 p3 p6 g2 g5 g6 w3009048 l3009079 w3009100 hR; omega)
    clear A3009098
    have l3009102 := L9 (0) (s 5 + q) (by clear * - hs3009101; omega) (by clear * - hs3009101; omega)
    have l3009103 := L9 (0) (s 5 + q - 1) (by clear * - hs3009101; omega) (by clear * - hs3009101; omega)
    have A3009104 := loc2t (s 6 + q)
    have w3009105 := Wc (s 6) (s 6 + q) (by ring)
    have w3009106 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009104 (by clear * - m5 hs3009101; omega) (by clear * - m0 m4 hs3009083 hs3009089 hs3009101; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j5 j6 p5 p6 g5 g6 w3009093 l3009096 w3009105 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009048 l3009079 w3009105 hR; omega); (next => clear * - j1 j2 p1 p2 p3 g1 g2 w3009048 l3009079 w3009105 hR; omega); (next => clear * - j1 j2 p1 p2 p6 p0 g1 g2 w3009035 l3009038 w3009099 l3009102 w3009106 hR; omega); (next => clear * - j2 j6 p2 p3 g2 g6 w3009048 l3009079 w3009106 hR; omega))

theorem sub3009032 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A3009033 := loc2t (s 0 + q)
  have w3009034 := Wc (s 0) (s 0 + q) (by ring)
  have w3009035 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3009036 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009033 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g8 g9 w3009035 hR; omega); (next => clear * - j1 p1 g1 w3009034 hR; omega); (next => clear * - j1 p1 g1 w3009034 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w3009034 w3009035 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w3009034 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w3009034 w3009035 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w3009034 w3009035 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3009034 w3009035 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 g1 g2 g4 w3009034 w3009035 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k7 p7 p8 p9 p0 g8 g9 w3009034 w3009035 hR; omega); (next => clear * - hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w3009035 hR; omega); (next => clear * - j0 j8 p8 g0 g8 w3009034 w3009035 hR; omega); (next => clear * - j9 p9 p0 g9 w3009035 hR; omega); (next => clear * - j9 p9 p0 g9 w3009035 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g8 g9 w3009034 hR; omega)
  clear A3009033
  rcases hs3009036 with hs3009036 | hs3009036 | hs3009036 | hs3009036
  ·
    have l3009037 := L3 (0) (s 0 + q) (by clear * - hs3009036; omega) (by clear * - m3 hs3009036; omega)
    have l3009038 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs3009036; omega) (by clear * - hs3009036; omega)
    exact sub3009039 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs3009036
  ·
    have l3009107 := L5 (0) (s 0 + q) (by clear * - hs3009036; omega) (by clear * - m5 hs3009036; omega)
    have l3009108 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3009036; omega) (by clear * - hs3009036; omega)
    have A3009109 := loc2u (s 0 - q)
    have w3009110 := Wc (s 0 - q) (s 0) (by ring)
    have w3009111 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (have hR := rU_12_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009109 (by clear * - hq1 hs3009036; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3009034 w3009035 l3009107 l3009108 w3009111 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3009034 w3009035 l3009107 l3009108 w3009111 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3009035 l3009108 w3009110 w3009111 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k3 p1 p2 p3 p4 p6 g1 g2 g4 g6 w3009034 w3009035 l3009107 l3009108 w3009111 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3009035 l3009108 w3009110 w3009111 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j7 k3 p1 p2 p3 p4 p6 p7 g1 g2 g4 g6 g7 w3009034 w3009035 l3009107 l3009108 w3009111 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w3009035 l3009108 w3009110 w3009111 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w3009035 l3009108 w3009110 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w3009035 l3009108 w3009110 hR; omega))
  ·
    have l3009112 := L6 (0) (s 0 + q) (by clear * - hs3009036; omega) (by clear * - m6 hs3009036; omega)
    have l3009113 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs3009036; omega) (by clear * - hs3009036; omega)
    have A3009114 := loc2t (s 5 + q)
    have w3009115 := Wc (s 5) (s 5 + q) (by ring)
    have w3009116 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3009117 : ((s 9 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009114 (by clear * - m0 m1 m2 m3 m4 hs3009036; omega) (by clear * - hq1 m5 hs3009036; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 k3 p1 p2 p3 p4 p5 g1 g2 g4 g5 w3009034 w3009035 l3009112 l3009113 w3009116 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 p1 p2 p3 p4 p5 g1 g2 g4 g5 w3009034 w3009035 l3009112 l3009113 w3009116 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j7 k3 p1 p2 p3 p4 p5 p7 g1 g2 g4 g7 w3009034 w3009035 l3009112 l3009113 w3009115 w3009116 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j7 k3 p1 p2 p3 p4 p5 p7 g1 g2 g4 g5 g7 w3009034 w3009035 l3009112 l3009113 w3009116 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3009035 l3009113 w3009116 hR; omega); (next => clear * - j5 j9 p9 p0 g5 g9 w3009035 l3009113 w3009116 hR; omega); (next => clear * - hR; omega)
    clear A3009114
    have l3009118 := L9 (0) (s 5 + q) (by clear * - hs3009117; omega) (by clear * - hs3009117; omega)
    have l3009119 := L9 (0) (s 5 + q - 1) (by clear * - hs3009117; omega) (by clear * - hs3009117; omega)
    have A3009120 := loc2t (s 6 + q)
    have w3009121 := Wc (s 6) (s 6 + q) (by ring)
    have w3009122 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009120 (by clear * - m5 hs3009117; omega) (by clear * - hq1 hs3009036; omega); clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p5 p0 g1 g2 g4 w3009034 l3009112 w3009116 l3009119 w3009121 hR; omega)
  ·
    have l3009123 := L7 (0) (s 0 + q) (by clear * - hs3009036; omega) (by clear * - m7 hs3009036; omega)
    have l3009124 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs3009036; omega) (by clear * - hs3009036; omega)
    have A3009125 := loc2t (s 4 + q)
    have w3009126 := Wc (s 4) (s 4 + q) (by ring)
    have w3009127 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A3009125 (by clear * - m0 m1 m2 m3 hs3009036; omega) (by clear * - hq1 m4 m5 m6 hs3009036; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 k3 p1 p2 p3 p4 p5 p6 g1 g2 g4 g5 g6 w3009034 w3009035 l3009123 l3009124 w3009126 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3009035 l3009124 w3009126 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p9 p0 g5 g6 g9 w3009035 l3009124 w3009126 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3009035 l3009124 w3009126 hR; omega); (next => clear * - j5 j6 p5 p6 p0 g5 g6 w3009035 l3009124 w3009126 hR; omega))
theorem sub5317 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : v 9 ≤ -1)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A5318 := loc2t (s 0 + q)
  have w5319 := Wc (s 0) (s 0 + q) (by ring)
  have w5320 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5321 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 9 + 0 * K) ∨ ((s 9 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5318 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 p1 g1 w5319 hR; omega); (next => clear * - j1 p1 g1 w5319 hR; omega); (next => clear * - j0 j2 p2 g0 g2 w5319 w5320 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w5319 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w5319 w5320 hR; omega); (next => clear * - j0 j4 p4 g0 g4 w5319 w5320 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 g1 g2 g4 w5319 w5320 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 g1 g2 g4 w5319 w5320 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g4 g7 w5319 w5320 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g4 g7 w5319 w5320 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w5319 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w5319 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
  clear A5318
  rcases hs5321 with hs5321 | hs5321 | hs5321 | hs5321 | hs5321 | hs5321 | hs5321
  ·
    have l5322 := L0 (0) (s 0 + q) (by clear * - hs5321; omega) (by clear * - hs5321; omega)
    have l5323 := L0 (0) (s 0 + q - 1) (by clear * - hs5321; omega) (by clear * - hs5321; omega)
    have A5324 := loc2t (s 7 + q)
    have w5325 := Wc (s 7) (s 7 + q) (by ring)
    have w5326 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs5327 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_22 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5324 (by clear * - hs5321; omega) (by clear * - m7 m8 m9 hlast hs5321; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w5326 hR; omega); (next => clear * - j7 g7 w5326 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w5325 w5326 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w5325 hR; omega); (next => clear * - j0 j7 p0 g0 g7 w5325 w5326 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 g1 g2 g4 g7 w5320 l5323 w5325 hR; omega)
    clear A5324
    have l5328 := L8 (0) (s 7 + q) (by clear * - hs5327; omega) (by clear * - hs5327; omega)
    have l5329 := L8 (0) (s 7 + q - 1) (by clear * - hs5327; omega) (by clear * - hs5327; omega)
    have A5330 := loc2t (s 1 + q)
    have w5331 := Wc (s 1) (s 1 + q) (by ring)
    have w5332 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_16_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5330 (by clear * - hA m9 hlast hs5321 hs5327; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs5327; omega); rcases hR with hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p2 p3 p4 p5 p6 p7 g1 g2 g4 g7 w5320 l5323 w5332 hR; omega); (next => clear * - j1 j7 g1 g7 w5326 l5329 w5331 w5332 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w5332 hR; omega))
  ·
    have l5333 := L3 (0) (s 0 + q) (by clear * - hs5321; omega) (by clear * - m3 hs5321; omega)
    have l5334 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5321; omega) (by clear * - hs5321; omega)
    have A5335 := loc2t (s 7 + q)
    have w5336 := Wc (s 7) (s 7 + q) (by ring)
    have w5337 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs5338 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) := by have hR := rT_16_26 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5335 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs5321; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w5337 hR; omega); (next => clear * - j7 g7 w5337 hR; omega); (next => clear * - hR; omega); (next => clear * - j7 j9 p9 g7 g9 w5336 w5337 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w5336 hR; omega); (next => clear * - j1 j2 j7 p1 p2 p0 g1 g2 g7 w5320 l5334 w5336 w5337 hR; omega); (next => clear * - j1 j2 j8 j9 p1 p2 p8 p9 p0 g1 g2 g8 g9 w5320 l5334 w5336 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w5320 l5334 w5336 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 p0 g2 g8 g9 w5320 l5334 w5336 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w5320 l5334 w5336 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w5320 l5334 w5336 hR; omega)
    clear A5335
    have l5339 := L8 (0) (s 7 + q) (by clear * - hs5338; omega) (by clear * - hs5338; omega)
    have l5340 := L8 (0) (s 7 + q - 1) (by clear * - hs5338; omega) (by clear * - hs5338; omega)
    have A5341 := loc2t (s 1 + q)
    have w5342 := Wc (s 1) (s 1 + q) (by ring)
    have w5343 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5344 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5341 (by clear * - m0 hs5321; omega) (by clear * - m1 m2 m3 m4 m5 m6 hs5338; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j5 j6 j9 p2 p5 p6 p7 p9 p0 g2 g5 g6 g9 w5320 l5334 w5337 l5340 w5342 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j9 k3 p1 p2 p3 p4 p5 p6 p7 p9 p0 g1 g2 g4 g5 g6 g9 w5337 l5340 w5343 hR; omega); (next => clear * - j1 j5 p5 g1 g5 w5342 w5343 hR; omega); (next => clear * - j1 j2 j6 j9 p2 p6 p7 p9 p0 g1 g2 g6 g9 w5320 l5334 w5337 l5340 w5343 hR; omega); (next => clear * - j1 j6 p6 g1 g6 w5342 w5343 hR; omega); (next => clear * - j1 j2 j9 p2 p7 p9 p0 g1 g2 g9 w5320 l5334 w5337 l5340 w5343 hR; omega); (next => clear * - j1 j2 j9 p2 p7 p9 p0 g1 g2 g9 w5320 l5334 w5337 l5340 w5343 hR; omega); (next => clear * - j1 j2 j7 j9 p2 p9 p0 g1 g2 g7 g9 w5320 l5334 w5337 l5340 w5343 hR; omega); (next => clear * - j1 j7 g1 g7 w5337 l5340 w5342 w5343 hR; omega); (next => clear * - j1 j2 j9 p2 p9 p0 g1 g2 g9 w5320 l5334 w5343 hR; omega)
    clear A5341
    have l5345 := L3 (0) (s 1 + q) (by clear * - hs5344; omega) (by clear * - hs5344; omega)
    have l5346 := L3 (0) (s 1 + q - 1) (by clear * - hs5344; omega) (by clear * - hs5344; omega)
    have A5347 := loc2t (s 2 + q)
    have w5348 := Wc (s 2) (s 2 + q) (by ring)
    have w5349 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_8_18 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5347 (by clear * - m1 hs5344; omega) (by clear * - m2 m4 m5 m6 hs5338 hs5344; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w5319 l5333 w5348 hR; omega); (next => clear * - j5 j6 j9 p5 p6 p7 p9 p0 g5 g6 g9 w5320 l5334 w5337 l5340 w5348 hR; omega); (next => clear * - j2 j5 j6 j9 p5 p6 p7 p9 p0 g2 g5 g6 g9 w5320 l5334 w5337 l5340 w5349 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w5348 w5349 hR; omega); (next => clear * - j2 j6 j9 p6 p7 p9 p0 g2 g6 g9 w5320 l5334 w5337 l5340 w5349 hR; omega); (next => clear * - j2 j6 p6 g2 g6 w5348 w5349 hR; omega); (next => clear * - j2 j9 p7 p9 p0 g2 g9 w5320 l5334 w5337 l5340 w5349 hR; omega); (next => clear * - j2 j9 p7 p9 p0 g2 g9 w5320 l5334 w5337 l5340 w5349 hR; omega); (next => clear * - j2 j9 p9 p0 g2 g9 w5320 l5334 w5336 l5339 w5349 hR; omega); (next => clear * - j2 j7 g2 g7 w5337 l5340 w5348 w5349 hR; omega); (next => clear * - j2 j9 p9 p0 g2 g9 w5320 l5334 w5349 hR; omega))
  ·
    have l5350 := L5 (0) (s 0 + q) (by clear * - hs5321; omega) (by clear * - m5 hs5321; omega)
    have l5351 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs5321; omega) (by clear * - hs5321; omega)
    have A5352 := loc2t (s 7 + q)
    have w5353 := Wc (s 7) (s 7 + q) (by ring)
    have w5354 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs5355 : s 7 + q = (s 1 + 1 * K) := by have hR := rT_16_30 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5352 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs5321; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w5354 hR; omega); (next => clear * - j7 g7 w5354 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j9 k3 p1 p2 p3 p4 p6 p7 p9 p0 g1 g2 g4 g6 g9 w5319 w5320 l5350 l5351 w5354 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 j9 k3 p1 p2 p3 p4 p6 p7 p9 p0 g1 g2 g4 g6 g9 w5319 w5320 l5350 l5351 w5354 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k3 p1 p2 p3 p4 p6 p7 p0 g1 g2 g4 g6 w5319 w5320 l5350 l5351 w5354 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j6 k3 p1 p2 p3 p4 p6 p7 p0 g1 g2 g4 g6 w5319 w5320 l5350 l5351 w5354 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j8 j9 k3 p1 p2 p3 p4 p8 p9 p0 g1 g2 g4 g8 g9 w5320 l5351 w5353 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w5319 l5350 w5354 hR; omega); (next => clear * - j1 j6 p1 p6 p7 g1 g6 w5319 l5350 w5354 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p6 p7 g1 g2 g6 w5319 l5350 w5354 hR; omega); (next => clear * - j1 j2 j6 p1 p2 p6 p7 g1 g2 g6 w5319 l5350 w5354 hR; omega); (next => clear * - j0 j1 j2 j3 j6 j8 j9 k3 p1 p2 p3 p6 p7 p8 p9 p0 g1 g2 g6 g8 g9 w5319 l5350 w5353 w5354 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w5320 l5351 w5353 hR; omega); (next => clear * - j5 j6 p5 p6 p7 g5 g6 w5354 hR; omega)
    clear A5352
    have l5356 := L1 (1) (s 7 + q) (by clear * - hs5355; omega) (by clear * - m1 hs5355; omega)
    have l5357 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs5355; omega) (by clear * - hs5355; omega)
    have A5358 := loc2t (s 1 + q)
    have w5359 := Wc (s 1) (s 1 + q) (by ring)
    have w5360 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (have hR := rT_12_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5358 (by clear * - m0 hs5321; omega) (by clear * - hq1 hs5355; omega); rcases hR with hR | hR | hR; (next => clear * - j5 j8 j9 p5 p8 p9 p0 g5 g8 g9 w5320 l5351 w5353 l5356 w5359 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w5319 l5350 w5359 hR; omega); (next => clear * - j1 j6 p1 p6 g1 g6 w5319 l5350 w5359 hR; omega))
  ·
    have l5361 := L6 (0) (s 0 + q) (by clear * - hs5321; omega) (by clear * - m6 hs5321; omega)
    have l5362 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs5321; omega) (by clear * - hs5321; omega)
    have A5363 := loc2u (s 6 - q)
    have w5364 := Wc (s 6 - q) (s 6) (by ring)
    have w5365 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs5366 : s 6 - q = (s 0 + 0 * K) := by clear * - hs5321; omega
    clear A5363
    have l5367 := L0 (0) (s 6 - q) (by clear * - hs5321; omega) (by clear * - m0 hs5321; omega)
    have l5368 := L9 (-1) (s 6 - q - 1) (by clear * - m9 hlast hs5321; omega) (by clear * - hs5321; omega)
    have A5369 := loc2t (s 1 + q)
    have w5370 := Wc (s 1) (s 1 + q) (by ring)
    have w5371 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5372 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5369 (by clear * - m0 hs5321; omega) (by clear * - hq1 m1 m2 m3 m4 m5 hs5321; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g2 g4 g7 g8 g9 w5371 hR; omega); (next => clear * - j1 j8 p8 g1 g8 w5370 w5371 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w5371 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w5371 hR; omega); (next => clear * - hR; omega)
    clear A5369
    rcases hs5372 with hs5372 | hs5372 | hs5372
    ·
      have l5373 := L6 (0) (s 1 + q) (by clear * - hs5372; omega) (by clear * - hs5372; omega)
      have l5374 := L6 (0) (s 1 + q - 1) (by clear * - hs5372; omega) (by clear * - hs5372; omega)
      have A5375 := loc2t (s 7 + q)
      have w5376 := Wc (s 7) (s 7 + q) (by ring)
      have w5377 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs5378 : s 7 + q = (s 2 + 1 * K) ∨ s 7 + q = (s 4 + 1 * K) := by have hR := rT_16_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5375 (by clear * - hq1 hq2; omega) (by clear * - m7 m8 m9 hlast hs5321; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j7 g7 w5377 hR; omega); (next => clear * - j7 g7 w5377 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w5319 l5361 w5377 hR; omega); (next => clear * - j0 j9 p7 p9 p0 g0 g9 w5319 l5361 w5377 hR; omega); (next => clear * - j8 j9 p8 p9 g8 g9 w5376 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w5370 l5373 w5376 hR; omega); (next => clear * - j1 j7 p1 p7 g1 g7 w5370 l5373 w5376 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w5319 l5361 w5370 l5373 w5376 hR; omega); (next => clear * - j0 j8 j9 p8 p9 p0 g0 g8 g9 w5319 l5361 w5370 l5373 w5376 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w5319 l5361 w5377 hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w5319 l5361 w5377 hR; omega); (next => clear * - j0 j8 j9 p7 p8 p9 p0 g0 g8 g9 w5319 l5361 w5376 w5377 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 p1 p2 p3 p4 p5 p7 g1 g2 g4 g5 w5319 w5320 l5361 l5362 w5377 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k3 p1 p2 p3 p4 p5 p7 g1 g2 g4 g5 w5319 w5320 l5361 l5362 w5377 hR; omega); (next => clear * - j8 j9 p8 p9 p0 g8 g9 w5320 l5362 w5376 hR; omega)
      clear A5375
      rcases hs5378 with hs5378 | hs5378
      ·
        have l5379 := L2 (1) (s 7 + q) (by clear * - hs5378; omega) (by clear * - m2 hs5378; omega)
        have l5380 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs5378; omega) (by clear * - hs5378; omega)
        have A5381 := loc2t (s 2 + q)
        have w5382 := Wc (s 2) (s 2 + q) (by ring)
        have w5383 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5381 (by clear * - m1 hs5372; omega) (by clear * - hq1 hs5378; omega); clear * - j1 j2 p1 p2 g1 g2 w5319 l5361 w5382 hR; omega)
      ·
        have l5384 := L4 (1) (s 7 + q) (by clear * - hs5378; omega) (by clear * - m4 hs5378; omega)
        have l5385 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs5378; omega) (by clear * - hs5378; omega)
        have A5386 := loc2t (s 2 + q)
        have w5387 := Wc (s 2) (s 2 + q) (by ring)
        have w5388 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        exfalso; (have hR := rT_14_14 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5386 (by clear * - m1 hs5372; omega) (by clear * - hq1 m2 m3 hs5378; omega); clear * - j1 j2 p1 p2 g1 g2 w5319 l5361 w5387 hR; omega)
    ·
      have l5389 := L7 (0) (s 1 + q) (by clear * - hs5372; omega) (by clear * - m7 hs5372; omega)
      have l5390 := L6 (0) (s 1 + q - 1) (by clear * - m0 hs5321; omega) (by clear * - hs5372; omega)
      have A5391 := loc2t (s 2 + q)
      have w5392 := Wc (s 2) (s 2 + q) (by ring)
      have w5393 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs5394 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5391 (by clear * - m1 hs5372; omega) (by clear * - hq1 m2 m3 m4 m5 hs5321; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w5370 l5389 w5392 hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w5370 l5389 w5392 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 g2 g8 g9 w5370 l5389 w5392 hR; omega); (next => clear * - j2 j8 j9 p2 p8 p9 g2 g8 g9 w5370 l5389 w5392 hR; omega)
      clear A5391
      have l5395 := L7 (0) (s 2 + q) (by clear * - hs5394; omega) (by clear * - hs5394; omega)
      have l5396 := L7 (0) (s 2 + q - 1) (by clear * - hs5394; omega) (by clear * - hs5394; omega)
      have A5397 := loc2t (s 6 + q)
      have w5398 := Wc (s 6) (s 6 + q) (by ring)
      have w5399 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5397 (by clear * - m2 m3 m4 m5 hs5394; omega) (by clear * - hq1 hs5321; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w5319 l5361 w5392 l5395 w5398 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w5319 l5361 w5398 hR; omega); (next => clear * - j0 j9 p9 p0 g0 g9 w5319 l5361 w5398 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j8 j9 k3 k5 p2 p3 p4 p5 p8 p9 p0 g2 g4 g8 g9 w5319 w5320 l5361 l5362 w5370 l5389 w5398 hR; omega); (next => clear * - j0 j2 j3 j4 j5 j8 j9 k3 k5 p2 p3 p4 p5 p8 p9 p0 g2 g4 g8 g9 w5319 w5320 l5361 l5362 w5370 l5389 w5398 hR; omega))
    ·
      have l5400 := L9 (0) (s 1 + q) (by clear * - hs5372; omega) (by clear * - hs5372; omega)
      have l5401 := L9 (0) (s 1 + q - 1) (by clear * - hs5372; omega) (by clear * - hs5372; omega)
      have A5402 := loc2t (s 2 + q)
      have w5403 := Wc (s 2) (s 2 + q) (by ring)
      have w5404 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5402 (by clear * - m1 hs5372; omega) (by clear * - hq1 m2 m3 m4 m5 hs5321; omega); clear * - j1 j2 p2 g1 g2 w5371 l5401 w5403 hR; omega)
  ·
    have l5405 := L6 (0) (s 0 + q) (by clear * - hs5321; omega) (by clear * - hs5321; omega)
    have l5406 := L6 (0) (s 0 + q - 1) (by clear * - hs5321; omega) (by clear * - hs5321; omega)
    have A5407 := loc2t (s 1 + q)
    have w5408 := Wc (s 1) (s 1 + q) (by ring)
    have w5409 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5410 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5407 (by clear * - m0 hs5321; omega) (by clear * - hq1 m1 m2 m3 m4 m5 hs5321; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j2 j3 j4 j5 j6 j8 j9 k3 k5 k6 p2 p3 p4 p5 p6 p8 p9 p0 g2 g4 g8 g9 w5319 w5320 l5405 l5406 w5408 hR; omega); (next => clear * - j0 j7 p1 p7 g0 g7 w5320 l5406 w5409 hR; omega); (next => clear * - j0 j7 p1 p7 g0 g7 w5320 l5406 w5409 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w5409 hR; omega); (next => clear * - j0 j9 p1 p9 p0 g0 g9 w5409 hR; omega); (next => clear * - hR; omega)
    clear A5407
    rcases hs5410 with hs5410 | hs5410
    ·
      have l5411 := L6 (0) (s 1 + q) (by clear * - hs5410; omega) (by clear * - hs5410; omega)
      have l5412 := L6 (0) (s 1 + q - 1) (by clear * - hs5410; omega) (by clear * - hs5410; omega)
      have A5413 := loc2t (s 2 + q)
      have w5414 := Wc (s 2) (s 2 + q) (by ring)
      have w5415 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs5416 : s 2 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by have hR := rT_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5413 (by clear * - m0 m1 hs5321; omega) (by clear * - hq1 m2 m3 m4 m5 hs5321; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 g1 g2 w5319 l5405 w5414 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j8 j9 p2 p8 p9 p0 g0 g8 g9 w5319 l5405 w5408 l5411 w5415 hR; omega); (next => clear * - j2 j8 p8 g2 g8 w5414 w5415 hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w5319 w5320 l5405 l5406 w5414 hR; omega); (next => clear * - j1 j2 p1 p2 p0 g1 g2 w5319 w5320 l5405 l5406 w5414 hR; omega)
      clear A5413
      rcases hs5416 with hs5416 | hs5416
      ·
        have l5417 := L7 (0) (s 2 + q) (by clear * - hs5416; omega) (by clear * - m7 hs5416; omega)
        have l5418 := L6 (0) (s 2 + q - 1) (by clear * - m0 m1 hs5321; omega) (by clear * - hs5416; omega)
        have A5419 := loc2t (s 4 + q)
        have w5420 := Wc (s 4) (s 4 + q) (by ring)
        have w5421 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs5422 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_16_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5419 (by clear * - m2 m3 hs5416; omega) (by clear * - hq1 m4 m5 hs5321; omega); rcases hR with hR | hR | hR | hR | hR; (next => clear * - j0 j4 j5 j6 j8 j9 k5 k6 p5 p6 p8 p9 p0 g4 g8 g9 w5319 w5320 l5405 l5406 w5421 hR; omega); (next => clear * - j4 j8 p8 g4 g8 w5420 w5421 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w5319 w5320 l5405 l5406 w5420 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w5319 w5320 l5405 l5406 w5420 hR; omega)
        clear A5419
        have l5423 := L8 (0) (s 4 + q) (by clear * - hs5422; omega) (by clear * - hs5422; omega)
        have l5424 := L8 (0) (s 4 + q - 1) (by clear * - hs5422; omega) (by clear * - hs5422; omega)
        have A5425 := loc2t (s 7 + q)
        have w5426 := Wc (s 7) (s 7 + q) (by ring)
        have w5427 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        exfalso; (have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5425 (by clear * - m4 m5 hs5410 hs5422; omega) (by clear * - hq1 hs5416; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p7 g1 g2 g4 w5319 w5320 l5405 l5406 w5420 l5423 w5427 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p7 g1 g2 g4 w5319 w5320 l5405 l5406 w5420 l5423 w5427 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j8 k3 p1 p2 p3 p4 p8 p0 g1 g2 g4 g8 w5319 w5320 l5405 l5406 w5420 l5423 w5426 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w5414 l5417 w5426 hR; omega); (next => clear * - j1 j2 p1 p2 g1 g2 w5414 l5417 w5426 hR; omega); (next => clear * - j0 j2 j3 j4 j8 k3 p2 p3 p4 p8 g2 g4 g8 w5319 w5320 l5405 l5406 w5420 l5423 w5426 hR; omega); (next => clear * - j0 j2 j3 j4 j8 k3 p2 p3 p4 p8 g2 g4 g8 w5319 w5320 l5405 l5406 w5420 l5423 w5426 hR; omega))
      ·
        have l5428 := L8 (0) (s 2 + q) (by clear * - hs5416; omega) (by clear * - hs5416; omega)
        have l5429 := L8 (0) (s 2 + q - 1) (by clear * - hs5416; omega) (by clear * - hs5416; omega)
        have A5430 := loc2t (s 4 + q)
        have w5431 := Wc (s 4) (s 4 + q) (by ring)
        have w5432 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
        have hs5433 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5430 (by clear * - m2 m3 hs5416; omega) (by clear * - hq1 m4 m5 hs5321; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j1 j2 j4 p1 p2 p0 g1 g2 g4 w5319 w5320 l5405 l5406 w5414 l5428 w5431 w5432 hR; omega); (next => clear * - j0 j1 j2 j3 j4 k3 p1 p2 p3 p4 p0 g1 g2 g4 w5319 w5320 l5405 l5406 w5431 hR; omega)
        clear A5430
        have l5434 := L8 (0) (s 4 + q) (by clear * - hs5433; omega) (by clear * - hs5433; omega)
        have l5435 := L8 (0) (s 4 + q - 1) (by clear * - hs5433; omega) (by clear * - hs5433; omega)
        have A5436 := loc2t (s 3 + q)
        have w5437 := Wc (s 3) (s 3 + q) (by ring)
        have w5438 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs5439 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m2 m3 hs5416 hs5433; omega
        clear A5436
        have l5440 := L8 (0) (s 3 + q) (by clear * - hs5439; omega) (by clear * - hs5439; omega)
        have l5441 := L8 (0) (s 3 + q - 1) (by clear * - hs5439; omega) (by clear * - hs5439; omega)
        have A5442 := loc2t (s 7 + q)
        have w5443 := Wc (s 7) (s 7 + q) (by ring)
        have w5444 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        exfalso; (have hR := rT_18_24 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5442 (by clear * - m2 m3 m4 m5 hs5321 hs5416; omega) (by clear * - hq1 m7 hs5416; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j2 p1 p2 p7 g1 g2 w5319 l5405 w5414 l5428 w5444 hR; omega); (next => clear * - j1 j2 p1 p2 p7 g1 g2 w5319 l5405 w5414 l5428 w5444 hR; omega); (next => clear * - j1 j2 j8 p1 p2 p8 p0 g1 g2 g8 w5319 w5320 l5405 l5406 w5414 l5428 w5443 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w5320 l5406 w5443 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w5320 l5406 w5443 hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w5414 l5428 w5443 hR; omega); (next => clear * - j2 j8 p2 p8 g2 g8 w5414 l5428 w5443 hR; omega))
    ·
      have l5445 := L9 (0) (s 1 + q) (by clear * - hs5410; omega) (by clear * - hs5410; omega)
      have l5446 := L9 (0) (s 1 + q - 1) (by clear * - hs5410; omega) (by clear * - hs5410; omega)
      have A5447 := loc2t (s 2 + q)
      have w5448 := Wc (s 2) (s 2 + q) (by ring)
      have w5449 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5447 (by clear * - m1 hs5410; omega) (by clear * - hq1 m2 m3 m4 m5 hs5321; omega); clear * - j1 j2 p1 p2 p0 g1 g2 w5319 w5320 l5405 l5406 w5448 hR; omega)
  ·
    have l5450 := L9 (0) (s 0 + q) (by clear * - hs5321; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega)
    have l5451 := L8 (0) (s 0 + q - 1) (by clear * - m8 hs5321; omega) (by clear * - hs5321; omega)
    have A5452 := loc2t (s 1 + q)
    have w5453 := Wc (s 1) (s 1 + q) (by ring)
    have w5454 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5455 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs5321; omega
    clear A5452
    have l5456 := L9 (0) (s 1 + q) (by clear * - hs5455; omega) (by clear * - hs5455; omega)
    have l5457 := L9 (0) (s 1 + q - 1) (by clear * - hs5455; omega) (by clear * - hs5455; omega)
    have A5458 := loc2t (s 2 + q)
    have w5459 := Wc (s 2) (s 2 + q) (by ring)
    have w5460 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5458 (by clear * - m1 hs5455; omega) (by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hs5321; omega); clear * - j1 j2 p1 p2 g1 g2 w5319 l5450 w5459 hR; omega)
  ·
    have l5461 := L9 (0) (s 0 + q) (by clear * - hs5321; omega) (by clear * - hs5321; omega)
    have l5462 := L9 (0) (s 0 + q - 1) (by clear * - hs5321; omega) (by clear * - hs5321; omega)
    have A5463 := loc2t (s 1 + q)
    have w5464 := Wc (s 1) (s 1 + q) (by ring)
    have w5465 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5466 : ((s 9 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hs5321; omega
    clear A5463
    have l5467 := L9 (0) (s 1 + q) (by clear * - hs5466; omega) (by clear * - hs5466; omega)
    have l5468 := L9 (0) (s 1 + q - 1) (by clear * - hs5466; omega) (by clear * - hs5466; omega)
    have A5469 := loc2t (s 2 + q)
    have w5470 := Wc (s 2) (s 2 + q) (by ring)
    have w5471 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (have hR := rT_20_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A5469 (by clear * - m0 m1 hs5321; omega) (by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hs5321; omega); clear * - j1 j2 p1 p2 g1 g2 w5319 l5461 w5470 hR; omega)

end J10CycleWords
