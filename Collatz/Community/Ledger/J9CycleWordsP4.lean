import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 4

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
---++++--, ---++++-+, ---+++++-, ---++++++, --+------, --+-----+, --+----+-, --+----++, --+---+--, --+---+-+, --+---++-, --+---+++, --+--+---, --+--+--+, --+--+-+-, --+--+-++, --+--++--, --+--++-+, --+--+++-, --+--++++ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub1601 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1602 := loc2t (s 3 + q)
  have w1603 := Wc (s 3) (s 3 + q) (by ring)
  have w1604 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1605 : ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g5 g6 g8 w1603 w1604 A1602; rcases A1602 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1602
  have l1606 := L1 (1) (s 3 + q) (by clear * - hs1605; omega) (by clear * - hs1605; omega)
  have l1607 := L1 (1) (s 3 + q - 1) (by clear * - hs1605; omega) (by clear * - hs1605; omega)
  have A1608 := loc2t (s 0 + q)
  have w1609 := Wc (s 0) (s 0 + q) (by ring)
  have w1610 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1605 w1610 A1608; rcases A1608 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1611 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1612 := loc2t (s 0 + q)
  have w1613 := Wc (s 0) (s 0 + q) (by ring)
  have w1614 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1615 : s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g8 w1613 w1614 A1612; rcases A1612 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1612
  have l1616 := L7 (0) (s 0 + q) (by clear * - hs1615; omega) (by clear * - m7 hs1615; omega)
  have l1617 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs1615; omega) (by clear * - hs1615; omega)
  have A1618 := loc2t (s 1 + q)
  have w1619 := Wc (s 1) (s 1 + q) (by ring)
  have w1620 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1621 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j7 j8 k7 p1 p7 p8 g1 g8 w1614 hs1615 l1617 w1619 A1618; rcases A1618 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1618
  have l1622 := L7 (0) (s 1 + q) (by clear * - hs1621; omega) (by clear * - hs1621; omega)
  have l1623 := L7 (0) (s 1 + q - 1) (by clear * - hs1621; omega) (by clear * - hs1621; omega)
  have A1624 := loc2t (s 2 + q)
  have w1625 := Wc (s 2) (s 2 + q) (by ring)
  have w1626 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j2 k2 p1 p2 p0 g1 g2 w1613 hs1615 l1616 hs1621 w1625 A1624; rcases A1624 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1627 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1628 := loc2t (s 0 + q)
  have w1629 := Wc (s 0) (s 0 + q) (by ring)
  have w1630 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g7 w1629 w1630 A1628; rcases A1628 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1631 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1632 := loc2t (s 0 + q)
  have w1633 := Wc (s 0) (s 0 + q) (by ring)
  have w1634 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g6 g7 g8 w1633 w1634 A1632; rcases A1632 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1635 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1636 := loc2t (s 2 + q)
  have w1637 := Wc (s 2) (s 2 + q) (by ring)
  have w1638 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g3 g4 g5 g6 g7 g8 w1637 w1638 A1636; rcases A1636 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1639 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1640 := loc2t (s 2 + q)
  have w1641 := Wc (s 2) (s 2 + q) (by ring)
  have w1642 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1643 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g3 g4 g5 g6 g7 w1641 w1642 A1640; rcases A1640 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1640
  rcases hs1643 with hs1643 | hs1643 | hs1643
  ·
    have l1644 := L3 (0) (s 2 + q) (by clear * - hs1643; omega) (by clear * - hs1643; omega)
    have l1645 := L3 (0) (s 2 + q - 1) (by clear * - hs1643; omega) (by clear * - hs1643; omega)
    have A1646 := loc2t (s 7 + q)
    have w1647 := Wc (s 7) (s 7 + q) (by ring)
    have w1648 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1649 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g6 w1642 hs1643 l1645 w1647 w1648 A1646; rcases A1646 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1646
    have l1650 := L7 (0) (s 7 + q) (by clear * - hs1649; omega) (by clear * - hs1649; omega)
    have l1651 := L7 (0) (s 7 + q - 1) (by clear * - hs1649; omega) (by clear * - hs1649; omega)
    have A1652 := loc2t (s 4 + q)
    have w1653 := Wc (s 4) (s 4 + q) (by ring)
    have w1654 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m8 hlast j5 j6 j7 p5 p6 p7 g5 g6 g7 hs1643 hs1649 w1653 A1652; rcases A1652 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1655 := L8 (0) (s 2 + q) (by clear * - hs1643; omega) (by clear * - m8 hlast hs1643; omega)
    have l1656 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1643; omega) (by clear * - hs1643; omega)
    have A1657 := loc2t (s 5 + q)
    have w1658 := Wc (s 5) (s 5 + q) (by ring)
    have w1659 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1660 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j6 j7 p2 p3 p4 p5 p6 p7 g3 g4 g6 g7 w1641 w1642 hs1643 l1655 l1656 w1658 w1659 A1657; rcases A1657 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1657
    have l1661 := L0 (1) (s 5 + q) (by clear * - hs1660; omega) (by clear * - hs1660; omega)
    have l1662 := L0 (1) (s 5 + q - 1) (by clear * - hs1660; omega) (by clear * - hs1660; omega)
    have A1663 := loc2t (s 0 + q)
    have w1664 := Wc (s 0) (s 0 + q) (by ring)
    have w1665 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1666 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m1 m2 m5 m6 m7 m8 hlast j3 j4 j5 p3 p4 p5 p0 g3 g4 g5 w1641 l1655 w1658 hs1660 l1661 w1664 w1665 A1663; rcases A1663 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1663
    have l1667 := L4 (0) (s 0 + q) (by clear * - hs1666; omega) (by clear * - hq1 hs1660; omega)
    have l1668 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1666; omega) (by clear * - hs1666; omega)
    have A1669 := loc2t (s 1 + q)
    have w1670 := Wc (s 1) (s 1 + q) (by ring)
    have w1671 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1672 : s 1 + q = (s 6 + 0 * K) := by clear * - m1 m5 m6 m7 m8 hlast j4 j5 j6 j7 p1 p2 p4 p5 p6 p7 g4 g5 g6 g7 w1642 hs1643 l1656 w1659 hs1660 l1662 w1670 w1671 A1669; rcases A1669 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1669
    have l1673 := L6 (0) (s 1 + q) (by clear * - hs1672; omega) (by clear * - m6 hs1672; omega)
    have l1674 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1672; omega) (by clear * - hs1672; omega)
    have A1675 := loc2t (s 3 + q)
    have w1676 := Wc (s 3) (s 3 + q) (by ring)
    have w1677 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1678 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs1643 hs1666; omega
    clear A1675
    have l1679 := L8 (0) (s 3 + q) (by clear * - hs1678; omega) (by clear * - hs1678; omega)
    have l1680 := L8 (0) (s 3 + q - 1) (by clear * - hs1678; omega) (by clear * - hs1678; omega)
    have A1681 := loc2t (s 4 + q)
    have w1682 := Wc (s 4) (s 4 + q) (by ring)
    have w1683 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m3 m5 m6 m7 j3 j4 p3 p4 g3 g4 w1641 hs1643 l1655 hs1660 hs1666 hs1678 w1682 A1681; rcases A1681 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1684 := L0 (1) (s 2 + q) (by clear * - hs1643; omega) (by clear * - hs1643; omega)
    have l1685 := L0 (1) (s 2 + q - 1) (by clear * - hs1643; omega) (by clear * - hs1643; omega)
    have A1686 := loc2t (s 5 + q)
    have w1687 := Wc (s 5) (s 5 + q) (by ring)
    have w1688 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w1641 w1642 hs1643 l1684 l1685 w1687 A1686; rcases A1686 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1689 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1690 := loc2t (s 2 + q)
  have w1691 := Wc (s 2) (s 2 + q) (by ring)
  have w1692 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1693 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g5 g6 g8 w1691 w1692 A1690; rcases A1690 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1690
  rcases hs1693 with hs1693 | hs1693 | hs1693
  ·
    have l1694 := L3 (0) (s 2 + q) (by clear * - hs1693; omega) (by clear * - hs1693; omega)
    have l1695 := L3 (0) (s 2 + q - 1) (by clear * - hs1693; omega) (by clear * - hs1693; omega)
    have A1696 := loc2t (s 6 + q)
    have w1697 := Wc (s 6) (s 6 + q) (by ring)
    have w1698 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1699 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j8 p1 p2 p4 p5 p6 p8 p0 g0 g1 g2 g4 g5 g8 w1692 hs1693 l1695 w1697 w1698 A1696; rcases A1696 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1696
    have l1700 := L6 (0) (s 6 + q) (by clear * - hs1699; omega) (by clear * - hs1699; omega)
    have l1701 := L6 (0) (s 6 + q - 1) (by clear * - hs1699; omega) (by clear * - hs1699; omega)
    have A1702 := loc2t (s 4 + q)
    have w1703 := Wc (s 4) (s 4 + q) (by ring)
    have w1704 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m7 m8 hlast j4 j5 j6 p5 p6 g4 g5 g6 hs1693 hs1699 w1704 A1702; rcases A1702 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1705 := L7 (0) (s 2 + q) (by clear * - hs1693; omega) (by clear * - m7 hs1693; omega)
    have l1706 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1693; omega) (by clear * - hs1693; omega)
    have A1707 := loc2t (s 7 + q)
    have w1708 := Wc (s 7) (s 7 + q) (by ring)
    have w1709 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j8 p1 p2 p7 p8 p0 g0 g1 g8 w1692 hs1693 l1706 w1708 w1709 A1707; rcases A1707 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1710 := L0 (1) (s 2 + q) (by clear * - hs1693; omega) (by clear * - hs1693; omega)
    have l1711 := L0 (1) (s 2 + q - 1) (by clear * - hs1693; omega) (by clear * - hs1693; omega)
    have A1712 := loc2t (s 5 + q)
    have w1713 := Wc (s 5) (s 5 + q) (by ring)
    have w1714 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w1691 w1692 hs1693 l1710 l1711 w1713 A1712; rcases A1712 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1715 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1716 := loc2t (s 7 + q)
  have w1717 := Wc (s 7) (s 7 + q) (by ring)
  have w1718 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1719 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 j5 j6 j7 j8 p1 p3 p4 p5 p6 p7 p8 g1 g3 g4 g5 g6 g7 g8 w1717 w1718 A1716; rcases A1716 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1716
  rcases hs1719 with hs1719 | hs1719 | hs1719 | hs1719
  ·
    have l1720 := L0 (1) (s 7 + q) (by clear * - hs1719; omega) (by clear * - hs1719; omega)
    have l1721 := L0 (1) (s 7 + q - 1) (by clear * - hs1719; omega) (by clear * - hs1719; omega)
    have A1722 := loc2t (s 2 + q)
    have w1723 := Wc (s 2) (s 2 + q) (by ring)
    have w1724 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g5 g6 g7 w1717 w1718 hs1719 l1720 l1721 w1723 w1724 A1722; rcases A1722 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1725 := L1 (1) (s 7 + q) (by clear * - hs1719; omega) (by clear * - hs1719; omega)
    have l1726 := L1 (1) (s 7 + q - 1) (by clear * - hs1719; omega) (by clear * - hs1719; omega)
    have A1727 := loc2t (s 2 + q)
    have w1728 := Wc (s 2) (s 2 + q) (by ring)
    have w1729 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1730 : s 2 + q = (s 8 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 k1 p1 p2 p3 p4 p5 p6 p7 p0 g3 g4 g5 g6 w1717 w1718 hs1719 l1725 l1726 w1728 w1729 A1727; rcases A1727 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1727
    have l1731 := L8 (0) (s 2 + q) (by clear * - hs1730; omega) (by clear * - m8 hlast hs1730; omega)
    have l1732 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1730; omega) (by clear * - hs1730; omega)
    have A1733 := loc2t (s 8 + q)
    have w1734 := Wc (s 8) (s 8 + q) (by ring)
    have w1735 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 j6 p3 p4 p5 p6 p7 g3 g4 g5 g6 w1718 hs1719 l1726 w1728 hs1730 l1731 w1734 A1733; rcases A1733 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1736 := L2 (1) (s 7 + q) (by clear * - hs1719; omega) (by clear * - m2 hs1719; omega)
    have l1737 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs1719; omega) (by clear * - hs1719; omega)
    have A1738 := loc2t (s 0 + q)
    have w1739 := Wc (s 0) (s 0 + q) (by ring)
    have w1740 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1741 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m1 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k1 p1 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g8 w1717 w1718 hs1719 l1736 l1737 w1739 w1740 A1738; rcases A1738 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1738
    have l1742 := L3 (0) (s 0 + q) (by clear * - hs1741; omega) (by clear * - m3 hs1741; omega)
    have l1743 := L2 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs1719; omega) (by clear * - hs1741; omega)
    have A1744 := loc2t (s 1 + q)
    have w1745 := Wc (s 1) (s 1 + q) (by ring)
    have w1746 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1747 : s 1 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 j0 j1 j4 j5 j6 k1 p1 p4 p5 p6 p7 p0 g4 g5 g6 w1718 hs1719 l1737 w1739 hs1741 l1742 w1745 w1746 A1744; rcases A1744 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1744
    have l1748 := L5 (0) (s 1 + q) (by clear * - hs1747; omega) (by clear * - m5 hs1747; omega)
    have l1749 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs1747; omega) (by clear * - hs1747; omega)
    have A1750 := loc2t (s 2 + q)
    have w1751 := Wc (s 2) (s 2 + q) (by ring)
    have w1752 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m7 m8 hlast j3 j4 j5 j6 p3 p4 p5 p6 g3 g4 g5 g6 hs1719 hs1741 hs1747 w1751 A1750; rcases A1750 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1753 := L5 (1) (s 7 + q) (by clear * - hs1719; omega) (by clear * - hs1719; omega)
    have l1754 := L5 (1) (s 7 + q - 1) (by clear * - hs1719; omega) (by clear * - hs1719; omega)
    have A1755 := loc2t (s 0 + q)
    have w1756 := Wc (s 0) (s 0 + q) (by ring)
    have w1757 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 m8 hlast j7 j8 p7 p8 p0 g7 g8 w1718 hs1719 l1754 w1757 A1755; rcases A1755 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1758 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1759 := loc2t (s 2 + q)
  have w1760 := Wc (s 2) (s 2 + q) (by ring)
  have w1761 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1762 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w1760 w1761 A1759; rcases A1759 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1759
  rcases hs1762 with hs1762 | hs1762 | hs1762
  ·
    have l1763 := L3 (0) (s 2 + q) (by clear * - hs1762; omega) (by clear * - hs1762; omega)
    have l1764 := L3 (0) (s 2 + q - 1) (by clear * - hs1762; omega) (by clear * - hs1762; omega)
    have A1765 := loc2t (s 5 + q)
    have w1766 := Wc (s 5) (s 5 + q) (by ring)
    have w1767 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1768 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j7 j8 p1 p2 p4 p5 p7 p8 p0 g0 g1 g2 g4 g5 g7 g8 w1761 hs1762 l1764 w1766 A1765; rcases A1765 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1765
    have l1769 := L5 (0) (s 5 + q) (by clear * - hs1768; omega) (by clear * - hs1768; omega)
    have l1770 := L5 (0) (s 5 + q - 1) (by clear * - hs1768; omega) (by clear * - hs1768; omega)
    have A1771 := loc2t (s 4 + q)
    have w1772 := Wc (s 4) (s 4 + q) (by ring)
    have w1773 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m6 m7 m8 hlast j4 j5 p5 g4 g5 hs1762 hs1768 w1773 A1771; rcases A1771 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1774 := L6 (0) (s 2 + q) (by clear * - hs1762; omega) (by clear * - m6 hs1762; omega)
    have l1775 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1762; omega) (by clear * - hs1762; omega)
    have A1776 := loc2t (s 6 + q)
    have w1777 := Wc (s 6) (s 6 + q) (by ring)
    have w1778 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j7 j8 p1 p2 p6 p7 p8 p0 g0 g1 g7 g8 w1761 hs1762 l1775 w1777 w1778 A1776; rcases A1776 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1779 := L0 (1) (s 2 + q) (by clear * - hs1762; omega) (by clear * - hs1762; omega)
    have l1780 := L0 (1) (s 2 + q - 1) (by clear * - hs1762; omega) (by clear * - hs1762; omega)
    have A1781 := loc2t (s 5 + q)
    have w1782 := Wc (s 5) (s 5 + q) (by ring)
    have w1783 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w1760 w1761 hs1762 l1779 l1780 w1782 A1781; rcases A1781 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1784 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1785 := loc2t (s 2 + q)
  have w1786 := Wc (s 2) (s 2 + q) (by ring)
  have w1787 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1788 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w1786 w1787 A1785; rcases A1785 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1785
  rcases hs1788 with hs1788 | hs1788 | hs1788 | hs1788 | hs1788 | hs1788
  ·
    have l1789 := L3 (0) (s 2 + q) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have l1790 := L3 (0) (s 2 + q - 1) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have A1791 := loc2t (s 6 + q)
    have w1792 := Wc (s 6) (s 6 + q) (by ring)
    have w1793 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1794 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 k7 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g6 w1787 hs1788 l1790 w1792 w1793 A1791; rcases A1791 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1791
    have l1795 := L7 (0) (s 6 + q) (by clear * - hs1794; omega) (by clear * - hs1794; omega)
    have l1796 := L7 (0) (s 6 + q - 1) (by clear * - hs1794; omega) (by clear * - hs1794; omega)
    have A1797 := loc2t (s 7 + q)
    have w1798 := Wc (s 7) (s 7 + q) (by ring)
    have w1799 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1800 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m4 m5 m6 m8 hlast j0 j1 j2 j4 j5 p1 p2 p4 p5 p6 p0 g0 g1 g2 g4 g5 w1787 hs1788 l1790 w1793 hs1794 l1796 w1798 A1797; rcases A1797 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1797
    have l1801 := L7 (0) (s 7 + q) (by clear * - hs1800; omega) (by clear * - hs1800; omega)
    have l1802 := L7 (0) (s 7 + q - 1) (by clear * - hs1800; omega) (by clear * - hs1800; omega)
    have A1803 := loc2t (s 4 + q)
    have w1804 := Wc (s 4) (s 4 + q) (by ring)
    have w1805 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m8 hlast j4 j5 p5 p6 g4 g5 hs1788 w1793 l1796 hs1800 w1805 A1803; rcases A1803 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1806 := L6 (0) (s 2 + q) (by clear * - hs1788; omega) (by clear * - m6 hs1788; omega)
    have l1807 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1788; omega) (by clear * - hs1788; omega)
    have A1808 := loc2t (s 6 + q)
    have w1809 := Wc (s 6) (s 6 + q) (by ring)
    have w1810 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1811 : s 6 + q = (s 8 + 0 * K) := by clear * - hq1 hA m0 m1 m6 m7 m8 hlast j0 j3 j4 j5 p2 p3 p4 p5 p6 p0 g0 g3 g4 g5 w1786 w1787 hs1788 l1806 l1807 w1809 w1810 A1808; rcases A1808 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1808
    have l1812 := L8 (0) (s 6 + q) (by clear * - hs1811; omega) (by clear * - m8 hlast hs1811; omega)
    have l1813 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs1811; omega) (by clear * - hs1811; omega)
    have A1814 := loc2t (s 0 + q)
    have w1815 := Wc (s 0) (s 0 + q) (by ring)
    have w1816 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1817 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m2 m6 m8 hlast j0 j1 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 w1786 w1787 hs1788 l1806 l1807 w1809 w1810 hs1811 l1812 l1813 w1815 w1816 A1814; rcases A1814 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1814
    have l1818 := L4 (0) (s 0 + q) (by clear * - hs1817; omega) (by clear * - m4 hs1817; omega)
    have l1819 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1817; omega) (by clear * - hs1817; omega)
    have A1820 := loc2t (s 3 + q)
    have w1821 := Wc (s 3) (s 3 + q) (by ring)
    have w1822 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1823 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m8 hlast j4 j5 p4 p5 p6 g4 g5 hs1788 w1810 hs1811 l1813 hs1817 w1821 A1820; rcases A1820 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1820
    have l1824 := L6 (0) (s 3 + q) (by clear * - hs1823; omega) (by clear * - hs1823; omega)
    have l1825 := L6 (0) (s 3 + q - 1) (by clear * - hs1823; omega) (by clear * - hs1823; omega)
    have A1826 := loc2t (s 4 + q)
    have w1827 := Wc (s 4) (s 4 + q) (by ring)
    have w1828 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1829 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1786 l1806 w1810 hs1811 l1813 hs1823 w1827 w1828 A1826; rcases A1826 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1826
    have l1830 := L7 (0) (s 4 + q) (by clear * - hs1829; omega) (by clear * - m4 m5 hs1811; omega)
    have l1831 := L6 (0) (s 4 + q - 1) (by clear * - m3 hs1823; omega) (by clear * - hs1829; omega)
    have A1832 := loc2t (s 5 + q)
    have w1833 := Wc (s 5) (s 5 + q) (by ring)
    have w1834 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1835 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - m4 m5 hs1811 hs1829; omega
    clear A1832
    have l1836 := L7 (0) (s 5 + q) (by clear * - hs1835; omega) (by clear * - hs1835; omega)
    have l1837 := L7 (0) (s 5 + q - 1) (by clear * - hs1835; omega) (by clear * - hs1835; omega)
    have A1838 := loc2t (s 7 + q)
    have w1839 := Wc (s 7) (s 7 + q) (by ring)
    have w1840 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m8 hlast j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 hs1788 w1810 hs1811 l1813 hs1817 hs1829 hs1835 w1839 A1838; rcases A1838 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1841 := L6 (0) (s 2 + q) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have l1842 := L6 (0) (s 2 + q - 1) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have A1843 := loc2t (s 5 + q)
    have w1844 := Wc (s 5) (s 5 + q) (by ring)
    have w1845 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1846 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j3 j4 j5 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 g5 w1786 w1787 hs1788 l1841 l1842 w1844 w1845 A1843; rcases A1843 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1843
    have l1847 := L7 (0) (s 5 + q) (by clear * - hs1846; omega) (by clear * - hs1846; omega)
    have l1848 := L7 (0) (s 5 + q - 1) (by clear * - hs1846; omega) (by clear * - hs1846; omega)
    have A1849 := loc2t (s 0 + q)
    have w1850 := Wc (s 0) (s 0 + q) (by ring)
    have w1851 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m5 m8 hlast j0 j1 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p7 g1 g3 g4 g5 w1786 w1787 hs1788 l1841 l1842 w1844 hs1846 l1847 w1851 A1849; rcases A1849 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1852 := L7 (0) (s 2 + q) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have l1853 := L7 (0) (s 2 + q - 1) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have A1854 := loc2t (s 5 + q)
    have w1855 := Wc (s 5) (s 5 + q) (by ring)
    have w1856 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j3 j4 j5 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 g5 w1786 w1787 hs1788 l1852 l1853 w1855 A1854; rcases A1854 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1857 := L8 (0) (s 2 + q) (by clear * - hs1788; omega) (by clear * - m8 hlast hs1788; omega)
    have l1858 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1788; omega) (by clear * - hs1788; omega)
    have A1859 := loc2t (s 8 + q)
    have w1860 := Wc (s 8) (s 8 + q) (by ring)
    have w1861 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1862 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 p1 p2 p8 p0 g0 g1 w1787 hs1788 l1858 w1860 w1861 A1859; rcases A1859 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1859
    have l1863 := L0 (1) (s 8 + q) (by clear * - hs1862; omega) (by clear * - hs1862; omega)
    have l1864 := L0 (1) (s 8 + q - 1) (by clear * - hs1862; omega) (by clear * - hs1862; omega)
    have A1865 := loc2t (s 5 + q)
    have w1866 := Wc (s 5) (s 5 + q) (by ring)
    have w1867 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p3 p4 p5 g3 g4 g5 w1786 hs1788 l1857 w1860 hs1862 l1863 w1866 A1865; rcases A1865 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1868 := L0 (1) (s 2 + q) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have l1869 := L0 (1) (s 2 + q - 1) (by clear * - hs1788; omega) (by clear * - hs1788; omega)
    have A1870 := loc2t (s 5 + q)
    have w1871 := Wc (s 5) (s 5 + q) (by ring)
    have w1872 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w1786 w1787 hs1788 l1868 l1869 w1871 A1870; rcases A1870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1873 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1874 := loc2t (s 2 + q)
  have w1875 := Wc (s 2) (s 2 + q) (by ring)
  have w1876 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1877 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g0 g1 g2 g3 g4 g5 g8 w1875 w1876 A1874; rcases A1874 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1874
  rcases hs1877 with hs1877 | hs1877 | hs1877 | hs1877 | hs1877
  ·
    have l1878 := L3 (0) (s 2 + q) (by clear * - hs1877; omega) (by clear * - hs1877; omega)
    have l1879 := L3 (0) (s 2 + q - 1) (by clear * - hs1877; omega) (by clear * - hs1877; omega)
    have A1880 := loc2t (s 5 + q)
    have w1881 := Wc (s 5) (s 5 + q) (by ring)
    have w1882 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1883 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g4 g5 g6 g7 w1876 hs1877 l1879 w1881 A1880; rcases A1880 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1880
    have l1884 := L5 (0) (s 5 + q) (by clear * - hs1883; omega) (by clear * - hs1883; omega)
    have l1885 := L5 (0) (s 5 + q - 1) (by clear * - hs1883; omega) (by clear * - hs1883; omega)
    have A1886 := loc2t (s 4 + q)
    have w1887 := Wc (s 4) (s 4 + q) (by ring)
    have w1888 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m6 m7 m8 hlast j4 j5 p5 g4 g5 hs1877 hs1883 w1888 A1886; rcases A1886 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1889 := L6 (0) (s 2 + q) (by clear * - hs1877; omega) (by clear * - m6 hs1877; omega)
    have l1890 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs1877; omega) (by clear * - hs1877; omega)
    have A1891 := loc2t (s 6 + q)
    have w1892 := Wc (s 6) (s 6 + q) (by ring)
    have w1893 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m0 m1 m6 m7 m8 hlast j0 j1 j3 j4 j5 j7 j8 k8 p1 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g7 w1875 hs1877 l1889 w1892 w1893 A1891; rcases A1891 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1894 := L6 (0) (s 2 + q) (by clear * - hs1877; omega) (by clear * - hs1877; omega)
    have l1895 := L6 (0) (s 2 + q - 1) (by clear * - hs1877; omega) (by clear * - hs1877; omega)
    have A1896 := loc2t (s 5 + q)
    have w1897 := Wc (s 5) (s 5 + q) (by ring)
    have w1898 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j3 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g0 g1 g3 g4 g5 g8 w1875 w1876 hs1877 l1894 l1895 w1897 A1896; rcases A1896 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1899 := L7 (0) (s 2 + q) (by clear * - hs1877; omega) (by clear * - m7 hs1877; omega)
    have l1900 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1877; omega) (by clear * - hs1877; omega)
    have A1901 := loc2t (s 6 + q)
    have w1902 := Wc (s 6) (s 6 + q) (by ring)
    have w1903 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1904 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j6 j8 p1 p2 p8 p0 g0 g1 g6 g8 w1876 hs1877 l1900 w1903 A1901; rcases A1901 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1901
    have l1905 := L1 (1) (s 6 + q) (by clear * - hs1904; omega) (by clear * - hs1904; omega)
    have l1906 := L1 (1) (s 6 + q - 1) (by clear * - hs1904; omega) (by clear * - hs1904; omega)
    have A1907 := loc2t (s 7 + q)
    have w1908 := Wc (s 7) (s 7 + q) (by ring)
    have w1909 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j8 p1 p8 p0 g0 g1 g8 hs1877 hs1904 w1908 A1907; rcases A1907 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1910 := L0 (1) (s 2 + q) (by clear * - hs1877; omega) (by clear * - hs1877; omega)
    have l1911 := L0 (1) (s 2 + q - 1) (by clear * - hs1877; omega) (by clear * - hs1877; omega)
    have A1912 := loc2t (s 5 + q)
    have w1913 := Wc (s 5) (s 5 + q) (by ring)
    have w1914 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w1875 w1876 hs1877 l1910 l1911 w1913 A1912; rcases A1912 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1915 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1916 := loc2t (s 6 + q)
  have w1917 := Wc (s 6) (s 6 + q) (by ring)
  have w1918 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1919 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 j5 j6 j7 j8 p1 p3 p4 p5 p6 p7 p8 g1 g3 g4 g5 g6 g7 g8 w1917 w1918 A1916; rcases A1916 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1916
  rcases hs1919 with hs1919 | hs1919 | hs1919 | hs1919
  ·
    have l1920 := L0 (1) (s 6 + q) (by clear * - hs1919; omega) (by clear * - hs1919; omega)
    have l1921 := L0 (1) (s 6 + q - 1) (by clear * - hs1919; omega) (by clear * - hs1919; omega)
    have A1922 := loc2t (s 2 + q)
    have w1923 := Wc (s 2) (s 2 + q) (by ring)
    have w1924 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g5 g6 g7 w1917 w1918 hs1919 l1920 l1921 w1923 w1924 A1922; rcases A1922 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1925 := L1 (1) (s 6 + q) (by clear * - hs1919; omega) (by clear * - hs1919; omega)
    have l1926 := L1 (1) (s 6 + q - 1) (by clear * - hs1919; omega) (by clear * - hs1919; omega)
    have A1927 := loc2t (s 2 + q)
    have w1928 := Wc (s 2) (s 2 + q) (by ring)
    have w1929 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1930 : s 2 + q = (s 7 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j5 j6 j7 j8 p2 p3 p4 p5 p6 p7 p8 g3 g4 g5 g6 g7 g8 w1917 w1918 hs1919 l1925 l1926 w1928 w1929 A1927; rcases A1927 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1927
    have l1931 := L7 (0) (s 2 + q) (by clear * - hs1930; omega) (by clear * - m7 hs1930; omega)
    have l1932 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs1930; omega) (by clear * - hs1930; omega)
    have A1933 := loc2t (s 0 + q)
    have w1934 := Wc (s 0) (s 0 + q) (by ring)
    have w1935 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1936 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m6 m7 m8 hlast j0 j1 j3 j4 j5 j8 k1 p1 p3 p4 p5 p6 p8 p0 g3 g4 g5 g8 w1918 hs1919 l1926 w1928 l1931 w1934 w1935 A1933; rcases A1933 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1933
    have l1937 := L3 (0) (s 0 + q) (by clear * - hs1936; omega) (by clear * - m3 hs1936; omega)
    have l1938 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs1936; omega) (by clear * - hs1936; omega)
    have A1939 := loc2t (s 3 + q)
    have w1940 := Wc (s 3) (s 3 + q) (by ring)
    have w1941 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1942 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m2 m4 m5 m6 m7 j3 j4 j5 j8 p3 p4 p5 p8 g3 g4 g5 g8 hs1919 w1928 hs1930 l1931 hs1936 w1940 A1939; rcases A1939 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1939
    have l1943 := L7 (0) (s 3 + q) (by clear * - hs1942; omega) (by clear * - hs1942; omega)
    have l1944 := L7 (0) (s 3 + q - 1) (by clear * - hs1942; omega) (by clear * - hs1942; omega)
    have A1945 := loc2t (s 7 + q)
    have w1946 := Wc (s 7) (s 7 + q) (by ring)
    have w1947 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m4 m5 m6 m8 hlast j3 j4 j5 p3 p4 p5 p6 g3 g4 g5 w1918 hs1919 l1926 w1928 hs1930 l1931 hs1936 hs1942 w1946 A1945; rcases A1945 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1948 := L2 (1) (s 6 + q) (by clear * - hs1919; omega) (by clear * - m2 hs1919; omega)
    have l1949 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs1919; omega) (by clear * - hs1919; omega)
    have A1950 := loc2t (s 0 + q)
    have w1951 := Wc (s 0) (s 0 + q) (by ring)
    have w1952 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m6 m7 m8 hlast j3 j4 j5 j7 j8 p3 p4 p5 p7 p8 p0 g3 g4 g5 g7 g8 w1917 hs1919 l1948 w1952 A1950; rcases A1950 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1953 := L4 (1) (s 6 + q) (by clear * - hs1919; omega) (by clear * - hs1919; omega)
    have l1954 := L4 (1) (s 6 + q - 1) (by clear * - hs1919; omega) (by clear * - hs1919; omega)
    have A1955 := loc2t (s 0 + q)
    have w1956 := Wc (s 0) (s 0 + q) (by ring)
    have w1957 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j6 j7 j8 p6 p7 p8 p0 g6 g7 g8 w1917 hs1919 l1953 w1957 A1955; rcases A1955 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1958 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1959 := loc2t (s 2 + q)
  have w1960 := Wc (s 2) (s 2 + q) (by ring)
  have w1961 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1962 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g4 g6 g7 g8 w1960 w1961 A1959; rcases A1959 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1959
  rcases hs1962 with hs1962 | hs1962 | hs1962
  ·
    have l1963 := L3 (0) (s 2 + q) (by clear * - hs1962; omega) (by clear * - hs1962; omega)
    have l1964 := L3 (0) (s 2 + q - 1) (by clear * - hs1962; omega) (by clear * - hs1962; omega)
    have A1965 := loc2t (s 5 + q)
    have w1966 := Wc (s 5) (s 5 + q) (by ring)
    have w1967 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j4 j6 j7 j8 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g4 g6 g7 g8 w1960 w1961 hs1962 l1963 l1964 w1966 w1967 A1965; rcases A1965 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1968 := L5 (0) (s 2 + q) (by clear * - hs1962; omega) (by clear * - m5 hs1962; omega)
    have l1969 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1962; omega) (by clear * - hs1962; omega)
    have A1970 := loc2t (s 0 + q)
    have w1971 := Wc (s 0) (s 0 + q) (by ring)
    have w1972 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1973 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m5 m6 m7 m8 hlast j0 j1 j3 j4 j6 j7 j8 k3 k4 p1 p2 p3 p4 p6 p7 p8 p0 g1 g6 g7 g8 w1960 w1961 hs1962 l1968 l1969 w1971 w1972 A1970; rcases A1970 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1970
    have l1974 := L4 (0) (s 0 + q) (by clear * - hs1973; omega) (by clear * - m0 m1 hs1962; omega)
    have l1975 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1973; omega) (by clear * - hs1973; omega)
    have A1976 := loc2t (s 1 + q)
    have w1977 := Wc (s 1) (s 1 + q) (by ring)
    have w1978 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1979 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs1962 hs1973; omega
    clear A1976
    have l1980 := L4 (0) (s 1 + q) (by clear * - hs1979; omega) (by clear * - hs1979; omega)
    have l1981 := L4 (0) (s 1 + q - 1) (by clear * - hs1979; omega) (by clear * - hs1979; omega)
    have A1982 := loc2t (s 3 + q)
    have w1983 := Wc (s 3) (s 3 + q) (by ring)
    have w1984 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j1 j4 j6 j7 j8 k4 p1 p2 p3 p4 p6 p7 p8 p0 g1 g6 g7 g8 w1960 w1961 l1968 l1969 hs1979 w1983 w1984 A1982; rcases A1982 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1985 := L0 (1) (s 2 + q) (by clear * - hs1962; omega) (by clear * - hs1962; omega)
    have l1986 := L0 (1) (s 2 + q - 1) (by clear * - hs1962; omega) (by clear * - hs1962; omega)
    have A1987 := loc2t (s 5 + q)
    have w1988 := Wc (s 5) (s 5 + q) (by ring)
    have w1989 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j6 j7 j8 p1 p6 p7 p8 p0 g0 g1 g6 g7 g8 hs1962 w1988 A1987; rcases A1987 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1990 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1991 := loc2t (s 2 + q)
  have w1992 := Wc (s 2) (s 2 + q) (by ring)
  have w1993 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1994 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g4 g6 g7 w1992 w1993 A1991; rcases A1991 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1991
  rcases hs1994 with hs1994 | hs1994 | hs1994 | hs1994 | hs1994 | hs1994 | hs1994
  ·
    have l1995 := L3 (0) (s 2 + q) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have l1996 := L3 (0) (s 2 + q - 1) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have A1997 := loc2u (s 5 - q)
    have w1998 := Wc (s 5 - q) (s 5) (by ring)
    have w1999 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2000 : ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j2 j4 j5 p4 p5 g2 g4 g5 w1993 hs1994 l1996 w1998 w1999 A1997; rcases A1997 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1997
    have l2001 := L3 (0) (s 5 - q) (by clear * - hs2000; omega) (by clear * - hs2000; omega)
    have l2002 := L3 (0) (s 5 - q - 1) (by clear * - hs2000; omega) (by clear * - hs2000; omega)
    have A2003 := loc2t (s 7 + q)
    have w2004 := Wc (s 7) (s 7 + q) (by ring)
    have w2005 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2006 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j1 j2 j6 j7 j8 p1 p2 p6 p7 p8 g1 g2 g6 g7 g8 w1993 hs1994 l1996 w1998 l2001 w2004 A2003; rcases A2003 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2003
    have l2007 := L7 (0) (s 7 + q) (by clear * - hs2006; omega) (by clear * - hs2006; omega)
    have l2008 := L7 (0) (s 7 + q - 1) (by clear * - hs2006; omega) (by clear * - hs2006; omega)
    have A2009 := loc2t (s 0 + q)
    have w2010 := Wc (s 0) (s 0 + q) (by ring)
    have w2011 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m8 hlast j0 j1 j4 p1 p2 p4 g0 g1 g4 w1993 l1996 hs2000 hs2006 w2011 A2009; rcases A2009 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2012 := L5 (0) (s 2 + q) (by clear * - hs1994; omega) (by clear * - m5 hs1994; omega)
    have l2013 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs1994; omega) (by clear * - hs1994; omega)
    have A2014 := loc2u (s 5 - q)
    have w2015 := Wc (s 5 - q) (s 5) (by ring)
    have w2016 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2017 : s 5 - q = (s 2 + 0 * K) := by clear * - hs1994; omega
    clear A2014
    have l2018 := L2 (0) (s 5 - q) (by clear * - hs1994; omega) (by clear * - m2 hs1994; omega)
    have l2019 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs1994; omega) (by clear * - hs1994; omega)
    have A2020 := loc2t (s 8 + q)
    have w2021 := Wc (s 8) (s 8 + q) (by ring)
    have w2022 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2023 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 2 + 1 * K) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j6 j7 j8 p1 p2 p6 p7 p8 p0 g0 g1 g6 g7 g8 w1992 w1993 hs1994 l2012 l2013 w2021 w2022 A2020; rcases A2020 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2020
    rcases hs2023 with hs2023 | hs2023 | hs2023
    ·
      have l2024 := L0 (1) (s 8 + q) (by clear * - hs2023; omega) (by clear * - hs2023; omega)
      have l2025 := L0 (1) (s 8 + q - 1) (by clear * - hs2023; omega) (by clear * - hs2023; omega)
      have A2026 := loc2t (s 5 + q)
      have w2027 := Wc (s 5) (s 5 + q) (by ring)
      have w2028 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j6 j7 p1 p2 p5 p6 p7 p8 g1 g6 g7 w1993 hs1994 l2013 w2022 hs2023 l2025 w2027 w2028 A2026; rcases A2026 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2029 := L2 (1) (s 8 + q) (by clear * - hs2023; omega) (by clear * - m2 hs2023; omega)
      have l2030 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2023; omega) (by clear * - hs2023; omega)
      have A2031 := loc2t (s 5 + q)
      have w2032 := Wc (s 5) (s 5 + q) (by ring)
      have w2033 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2034 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j6 j7 p1 p2 p5 p6 p7 p8 p0 g0 g1 g6 g7 w1993 hs1994 l2013 w2022 hs2023 l2030 w2032 w2033 A2031; rcases A2031 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2031
      have l2035 := L0 (1) (s 5 + q) (by clear * - hs2034; omega) (by clear * - hs2034; omega)
      have l2036 := L0 (1) (s 5 + q - 1) (by clear * - hs2034; omega) (by clear * - hs2034; omega)
      have A2037 := loc2u (s 2 - q)
      have w2038 := Wc (s 2 - q) (s 2) (by ring)
      have w2039 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs2040 : s 2 - q = (s 8 - 1 * K) := by clear * - hs2023; omega
      clear A2037
      have l2041 := L8 (-1) (s 2 - q) (by clear * - hs2023; omega) (by clear * - m8 hlast hs2040; omega)
      have l2042 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs2023; omega) (by clear * - hs2023; omega)
      have A2043 := loc2u (s 8 - q)
      have w2044 := Wc (s 8 - q) (s 8) (by ring)
      have w2045 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      exfalso; (clear * - m1 m8 hlast j0 j4 j6 j7 p4 p6 p7 p8 p0 g0 g4 g6 g7 w1992 hs1994 l2012 hs2023 w2032 hs2034 l2035 w2044 w2045 A2043; rcases A2043 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2046 := L3 (1) (s 8 + q) (by clear * - hs2023; omega) (by clear * - hs2023; omega)
      have l2047 := L3 (1) (s 8 + q - 1) (by clear * - hs2023; omega) (by clear * - hs2023; omega)
      have A2048 := loc2t (s 5 + q)
      have w2049 := Wc (s 5) (s 5 + q) (by ring)
      have w2050 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2051 : s 5 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m1 m2 m8 hlast j0 j1 j6 j7 p1 p2 p5 p6 p7 p8 p0 g0 g1 g6 g7 w1993 hs1994 l2013 w2021 w2022 hs2023 l2046 l2047 w2049 w2050 A2048; rcases A2048 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2048
      have l2052 := L8 (0) (s 5 + q) (by clear * - hs2051; omega) (by clear * - m8 hlast hs2051; omega)
      have l2053 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs2051; omega) (by clear * - hs2051; omega)
      have A2054 := loc2u (s 2 - q)
      have w2055 := Wc (s 2 - q) (s 2) (by ring)
      have w2056 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m2 m5 m8 hlast j0 j1 j3 j4 j5 j7 k4 p1 p2 p3 p4 p5 p7 p0 g0 g1 g3 g5 g7 w2021 hs2023 l2046 hs2051 w2055 w2056 A2054; rcases A2054 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2057 := L5 (0) (s 2 + q) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have l2058 := L5 (0) (s 2 + q - 1) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have A2059 := loc2t (s 8 + q)
    have w2060 := Wc (s 8) (s 8 + q) (by ring)
    have w2061 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j4 j6 j7 p1 p2 p4 p6 p7 p8 p0 g0 g1 g4 g6 g7 w1992 w1993 hs1994 l2057 l2058 w2060 w2061 A2059; rcases A2059 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2062 := L6 (0) (s 2 + q) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have l2063 := L6 (0) (s 2 + q - 1) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have A2064 := loc2t (s 5 + q)
    have w2065 := Wc (s 5) (s 5 + q) (by ring)
    have w2066 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2067 : s 5 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j2 j3 j4 j6 p2 p3 p4 p5 p6 p0 g0 g2 g3 g4 g6 w1992 hs1994 l2062 w2065 w2066 A2064; rcases A2064 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2064
    have l2068 := L8 (0) (s 5 + q) (by clear * - hs2067; omega) (by clear * - m8 hlast hs2067; omega)
    have l2069 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs2067; omega) (by clear * - hs2067; omega)
    have A2070 := loc2t (s 8 + q)
    have w2071 := Wc (s 8) (s 8 + q) (by ring)
    have w2072 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs2073 : s 8 + q = (s 2 + 1 * K) := by clear * - hq1 m0 m1 m5 m7 m8 hlast j0 j1 j3 j4 j7 p1 p2 p3 p4 p7 p8 p0 g0 g1 g3 g4 g7 w1993 hs1994 l2063 hs2067 w2071 w2072 A2070; rcases A2070 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2070
    have l2074 := L2 (1) (s 8 + q) (by clear * - hs2073; omega) (by clear * - m2 hs2073; omega)
    have l2075 := L1 (1) (s 8 + q - 1) (by clear * - m1 hs2073; omega) (by clear * - hs2073; omega)
    have A2076 := loc2u (s 2 - q)
    have w2077 := Wc (s 2 - q) (s 2) (by ring)
    have w2078 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2079 : s 2 - q = (s 8 - 1 * K) := by clear * - hs2073; omega
    clear A2076
    have l2080 := L8 (-1) (s 2 - q) (by clear * - hs2073; omega) (by clear * - m8 hlast hs2073; omega)
    have l2081 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hs2073; omega) (by clear * - hs2073; omega)
    have A2082 := loc2u (s 5 - q)
    have w2083 := Wc (s 5 - q) (s 5) (by ring)
    have w2084 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (clear * - m0 m1 m5 m7 m8 hlast j0 j1 j3 j4 p1 p2 p3 p4 p5 p0 g0 g1 g3 g4 w1992 w1993 hs1994 l2062 l2063 w2065 hs2067 l2068 hs2073 w2083 w2084 A2082; rcases A2082 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2085 := L7 (0) (s 2 + q) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have l2086 := L7 (0) (s 2 + q - 1) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have A2087 := loc2t (s 5 + q)
    have w2088 := Wc (s 5) (s 5 + q) (by ring)
    have w2089 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j3 j4 j6 j7 p2 p3 p4 p5 p6 p7 p0 g0 g3 g4 g6 g7 w1992 w1993 hs1994 l2085 l2086 w2088 w2089 A2087; rcases A2087 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2090 := L8 (0) (s 2 + q) (by clear * - hs1994; omega) (by clear * - m8 hlast hs1994; omega)
    have l2091 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs1994; omega) (by clear * - hs1994; omega)
    have A2092 := loc2t (s 5 + q)
    have w2093 := Wc (s 5) (s 5 + q) (by ring)
    have w2094 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2095 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 j6 j7 p2 p3 p4 p5 p6 p7 g3 g4 g6 g7 w1992 w1993 hs1994 l2090 l2091 w2093 w2094 A2092; rcases A2092 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2092
    have l2096 := L0 (1) (s 5 + q) (by clear * - hs2095; omega) (by clear * - hs2095; omega)
    have l2097 := L0 (1) (s 5 + q - 1) (by clear * - hs2095; omega) (by clear * - hs2095; omega)
    have A2098 := loc2t (s 8 + q)
    have w2099 := Wc (s 8) (s 8 + q) (by ring)
    have w2100 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m5 m6 m7 m8 hlast j3 j4 j6 j7 p3 p4 p5 p6 p7 p8 g3 g4 g6 g7 w1992 hs1994 l2090 w2093 w2094 hs2095 l2096 l2097 w2099 w2100 A2098; rcases A2098 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2101 := L0 (1) (s 2 + q) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have l2102 := L0 (1) (s 2 + q - 1) (by clear * - hs1994; omega) (by clear * - hs1994; omega)
    have A2103 := loc2t (s 5 + q)
    have w2104 := Wc (s 5) (s 5 + q) (by ring)
    have w2105 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2106 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 p3 p4 p5 g3 g4 w1992 hs1994 l2101 w2105 A2103; rcases A2103 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2103
    have l2107 := L1 (1) (s 5 + q) (by clear * - hs2106; omega) (by clear * - hs2106; omega)
    have l2108 := L1 (1) (s 5 + q - 1) (by clear * - hs2106; omega) (by clear * - hs2106; omega)
    have A2109 := loc2t (s 0 + q)
    have w2110 := Wc (s 0) (s 0 + q) (by ring)
    have w2111 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m5 m6 m7 m8 hlast j0 j1 p1 g0 g1 hs1994 hs2106 w2111 A2109; rcases A2109 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2112 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2113 := loc2t (s 2 + q)
  have w2114 := Wc (s 2) (s 2 + q) (by ring)
  have w2115 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs2116 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g0 g1 g2 g3 g4 g6 g8 w2114 w2115 A2113; rcases A2113 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2113
  rcases hs2116 with hs2116 | hs2116 | hs2116 | hs2116 | hs2116 | hs2116
  ·
    have l2117 := L3 (0) (s 2 + q) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have l2118 := L3 (0) (s 2 + q - 1) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have A2119 := loc2t (s 7 + q)
    have w2120 := Wc (s 7) (s 7 + q) (by ring)
    have w2121 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2122 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j7 j8 p1 p2 p8 p0 g0 g1 g7 g8 w2114 w2115 hs2116 l2117 l2118 w2120 w2121 A2119; rcases A2119 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2119
    have l2123 := L8 (0) (s 7 + q) (by clear * - hs2122; omega) (by clear * - hs2122; omega)
    have l2124 := L8 (0) (s 7 + q - 1) (by clear * - hs2122; omega) (by clear * - hs2122; omega)
    have A2125 := loc2t (s 4 + q)
    have w2126 := Wc (s 4) (s 4 + q) (by ring)
    have w2127 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 m7 j0 j1 j7 p1 p2 p4 p0 g0 g1 g7 w2115 hs2116 l2118 w2121 hs2122 l2124 w2127 A2125; rcases A2125 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2128 := L5 (0) (s 2 + q) (by clear * - hs2116; omega) (by clear * - m5 hs2116; omega)
    have l2129 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs2116; omega) (by clear * - hs2116; omega)
    have A2130 := loc2u (s 5 - q)
    have w2131 := Wc (s 5 - q) (s 5) (by ring)
    have w2132 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2133 : s 5 - q = (s 2 + 0 * K) := by clear * - hs2116; omega
    clear A2130
    have l2134 := L2 (0) (s 5 - q) (by clear * - hs2116; omega) (by clear * - m2 hs2116; omega)
    have l2135 := L1 (0) (s 5 - q - 1) (by clear * - m1 hs2116; omega) (by clear * - hs2116; omega)
    have A2136 := loc2u (s 7 - q)
    have w2137 := Wc (s 7 - q) (s 7) (by ring)
    have w2138 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs2139 : ((s 2 + 0 * K) < s 7 - q ∧ s 7 - q < (s 3 + 0 * K)) ∨ ((s 5 + 0 * K) < s 7 - q ∧ s 7 - q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 m8 hlast j0 j1 j4 j6 j7 j8 k4 k6 p1 p2 p4 p6 p7 p8 p0 g0 g1 g7 g8 w2115 hs2116 l2129 w2137 w2138 A2136; rcases A2136 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2136
    rcases hs2139 with hs2139 | hs2139
    ·
      have l2140 := L2 (0) (s 7 - q) (by clear * - hs2139; omega) (by clear * - hs2139; omega)
      have l2141 := L2 (0) (s 7 - q - 1) (by clear * - hs2139; omega) (by clear * - hs2139; omega)
      have A2142 := loc2t (s 5 + q)
      have w2143 := Wc (s 5) (s 5 + q) (by ring)
      have w2144 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m3 m4 m7 m8 hlast j0 j1 j3 j4 j6 p1 p3 p4 p5 p6 p7 p0 g0 g1 g3 g4 g6 hs2116 w2137 w2138 hs2139 l2140 l2141 w2143 w2144 A2142; rcases A2142 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2145 := L5 (0) (s 7 - q) (by clear * - hs2139; omega) (by clear * - hs2139; omega)
      have l2146 := L5 (0) (s 7 - q - 1) (by clear * - hs2139; omega) (by clear * - hs2139; omega)
      have A2147 := loc2t (s 4 + q)
      have w2148 := Wc (s 4) (s 4 + q) (by ring)
      have w2149 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j8 p1 p2 p7 p8 p0 g0 g1 g8 w2115 hs2116 l2129 w2137 w2138 hs2139 l2145 l2146 w2148 A2147; rcases A2147 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2150 := L5 (0) (s 2 + q) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have l2151 := L5 (0) (s 2 + q - 1) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have A2152 := loc2t (s 7 + q)
    have w2153 := Wc (s 7) (s 7 + q) (by ring)
    have w2154 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j1 j3 j4 j6 j8 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g3 g4 g6 g8 w2114 w2115 hs2116 l2150 l2151 w2153 w2154 A2152; rcases A2152 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2155 := L6 (0) (s 2 + q) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have l2156 := L6 (0) (s 2 + q - 1) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have A2157 := loc2t (s 5 + q)
    have w2158 := Wc (s 5) (s 5 + q) (by ring)
    have w2159 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j2 j3 j4 j6 j8 p2 p3 p4 p5 p6 p8 p0 g0 g2 g3 g4 g6 g8 w2114 hs2116 l2155 w2158 w2159 A2157; rcases A2157 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2160 := L7 (0) (s 2 + q) (by clear * - hs2116; omega) (by clear * - m7 hs2116; omega)
    have l2161 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs2116; omega) (by clear * - hs2116; omega)
    have A2162 := loc2t (s 7 + q)
    have w2163 := Wc (s 7) (s 7 + q) (by ring)
    have w2164 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j8 p1 p2 p7 p8 p0 g0 g1 g8 w2115 hs2116 l2161 w2163 w2164 A2162; rcases A2162 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2165 := L0 (1) (s 2 + q) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have l2166 := L0 (1) (s 2 + q - 1) (by clear * - hs2116; omega) (by clear * - hs2116; omega)
    have A2167 := loc2t (s 5 + q)
    have w2168 := Wc (s 5) (s 5 + q) (by ring)
    have w2169 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2170 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j4 p3 p4 p5 g3 g4 w2114 hs2116 l2165 w2169 A2167; rcases A2167 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2167
    have l2171 := L1 (1) (s 5 + q) (by clear * - hs2170; omega) (by clear * - hs2170; omega)
    have l2172 := L1 (1) (s 5 + q - 1) (by clear * - hs2170; omega) (by clear * - hs2170; omega)
    have A2173 := loc2t (s 0 + q)
    have w2174 := Wc (s 0) (s 0 + q) (by ring)
    have w2175 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m5 m6 m7 m8 hlast j0 j1 p1 g0 g1 hs2116 hs2170 w2175 A2173; rcases A2173 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2176 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2177 := loc2t (s 0 + q)
  have w2178 := Wc (s 0) (s 0 + q) (by ring)
  have w2179 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2180 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j4 j5 j6 j7 j8 k4 k6 p1 p4 p5 p6 p7 p8 p0 g0 g1 g5 g7 g8 w2178 w2179 A2177; rcases A2177 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2177
  rcases hs2180 with hs2180 | hs2180 | hs2180 | hs2180 | hs2180 | hs2180 | hs2180
  ·
    have l2181 := L0 (0) (s 0 + q) (by clear * - hs2180; omega) (by clear * - hs2180; omega)
    have l2182 := L0 (0) (s 0 + q - 1) (by clear * - hs2180; omega) (by clear * - hs2180; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2179 l2182; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2179 l2182; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2179 l2182; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2179 l2182; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2179 l2182; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2179 l2182; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2179 l2182; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2179 l2182; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2179 l2182; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T7
  ·
    have l2183 := L1 (0) (s 0 + q) (by clear * - hs2180; omega) (by clear * - m1 hs2180; omega)
    have l2184 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs2180; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2179 l2184; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2179 l2184; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 w2179 l2183 l2184; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2179 l2184; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2179 l2184; omega
    have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 w2179 l2183 l2184; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2179 l2184; omega
    have e7 : v 7 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 w2179 l2183 l2184; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 w2179 l2183 l2184; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T7
  ·
    have l2185 := L2 (0) (s 0 + q) (by clear * - hs2180; omega) (by clear * - hs2180; omega)
    have l2186 := L2 (0) (s 0 + q - 1) (by clear * - hs2180; omega) (by clear * - hs2180; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2178 w2179 l2185 l2186; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2178 w2179 l2185 l2186; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w2178 w2179 l2185 l2186; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2178 w2179 l2185 l2186; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2178 w2179 l2185 l2186; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k4 k6 p3 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2178 w2179 l2185 l2186; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2178 w2179 l2185 l2186; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k4 k6 p3 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2178 w2179 l2185 l2186; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k4 k6 p3 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2178 w2179 l2185 l2186; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T7
  ·
    have l2187 := L3 (0) (s 0 + q) (by clear * - hs2180; omega) (by clear * - m3 hs2180; omega)
    have l2188 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2180; omega) (by clear * - hs2180; omega)
    have A2189 := loc2u (s 0 - q)
    have w2190 := Wc (s 0 - q) (s 0) (by ring)
    have w2191 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2192 : s 0 - q = (s 6 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j4 j5 j6 j7 j8 k4 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2178 hs2180 l2187 w2190 w2191 A2189; rcases A2189 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2189
    rcases hs2192 with hs2192 | hs2192
    ·
      have l2193 := L6 (-1) (s 0 - q) (by clear * - hs2192; omega) (by clear * - m6 hs2192; omega)
      have l2194 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2192; omega) (by clear * - hs2192; omega)
      have A2195 := loc2t (s 3 + q)
      have w2196 := Wc (s 3) (s 3 + q) (by ring)
      have w2197 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2198 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p3 p7 p8 p0 g7 g8 w2178 w2179 hs2180 l2187 l2188 w2190 hs2192 l2193 w2196 w2197 A2195; rcases A2195 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2195
      have l2199 := L7 (0) (s 3 + q) (by clear * - hs2198; omega) (by clear * - hs2198; omega)
      have l2200 := L7 (0) (s 3 + q - 1) (by clear * - hs2198; omega) (by clear * - hs2198; omega)
      have A2201 := loc2t (s 4 + q)
      have w2202 := Wc (s 4) (s 4 + q) (by ring)
      have w2203 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j3 j4 j8 p4 p8 g3 g4 g8 hs2192 w2197 hs2198 l2200 w2202 A2201; rcases A2201 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2204 := L8 (-1) (s 0 - q) (by clear * - hs2192; omega) (by clear * - hs2192; omega)
      have l2205 := L8 (-1) (s 0 - q - 1) (by clear * - hs2192; omega) (by clear * - hs2192; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2190 l2204; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2190 l2204; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2190 l2204; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2190 l2204; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2190 l2204; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k4 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2178 l2187 w2190 l2204; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w2190 l2204; omega
      have e7 : v 7 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k4 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2178 l2187 w2190 l2204; omega
      have e8 : v 8 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k4 k6 p4 p5 p6 p7 p8 p0 g5 g7 g8 w2178 l2187 w2190 l2204; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T7
  ·
    have l2206 := L4 (0) (s 0 + q) (by clear * - hs2180; omega) (by clear * - m4 hs2180; omega)
    have l2207 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2180; omega) (by clear * - hs2180; omega)
    have A2208 := loc2u (s 0 - q)
    have w2209 := Wc (s 0 - q) (s 0) (by ring)
    have w2210 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2211 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 p0 g5 g7 g8 w2178 hs2180 l2206 w2209 w2210 A2208; rcases A2208 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2208
    have l2212 := L6 (-1) (s 0 - q) (by clear * - hs2211; omega) (by clear * - m6 hs2211; omega)
    have l2213 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2211; omega) (by clear * - hs2211; omega)
    have A2214 := loc2t (s 2 + q)
    have w2215 := Wc (s 2) (s 2 + q) (by ring)
    have w2216 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2217 : s 2 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j7 j8 p1 p2 p3 p7 p8 p0 g1 g3 g7 g8 w2179 hs2180 l2207 w2209 l2212 w2215 w2216 A2214; rcases A2214 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2214
    have l2218 := L5 (0) (s 2 + q) (by clear * - hs2217; omega) (by clear * - m5 hs2217; omega)
    have l2219 := L4 (0) (s 2 + q - 1) (by clear * - m0 m1 hs2180; omega) (by clear * - hs2217; omega)
    have A2220 := loc2t (s 1 + q)
    have w2221 := Wc (s 1) (s 1 + q) (by ring)
    have w2222 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2223 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 hs2180 hs2217; omega
    clear A2220
    have l2224 := L4 (0) (s 1 + q) (by clear * - hs2223; omega) (by clear * - hs2223; omega)
    have l2225 := L4 (0) (s 1 + q - 1) (by clear * - hs2223; omega) (by clear * - hs2223; omega)
    have A2226 := loc2t (s 4 + q)
    have w2227 := Wc (s 4) (s 4 + q) (by ring)
    have w2228 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m5 j1 j7 j8 p1 p2 p4 p7 p8 p0 g1 g7 g8 w2179 hs2180 l2207 w2209 hs2211 l2212 w2216 hs2217 l2219 w2227 w2228 A2226; rcases A2226 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2229 := L6 (0) (s 0 + q) (by clear * - hs2180; omega) (by clear * - m6 hs2180; omega)
    have l2230 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2180; omega) (by clear * - hs2180; omega)
    have A2231 := loc2t (s 1 + q)
    have w2232 := Wc (s 1) (s 1 + q) (by ring)
    have w2233 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2234 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w2178 hs2180 l2229 w2232 A2231; rcases A2231 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2231
    have l2235 := L6 (0) (s 1 + q) (by clear * - hs2234; omega) (by clear * - hs2234; omega)
    have l2236 := L6 (0) (s 1 + q - 1) (by clear * - hs2234; omega) (by clear * - hs2234; omega)
    have A2237 := loc2t (s 6 + q)
    have w2238 := Wc (s 6) (s 6 + q) (by ring)
    have w2239 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w2179 hs2180 l2230 hs2234 w2238 w2239 A2237; rcases A2237 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2240 := L8 (0) (s 0 + q) (by clear * - hs2180; omega) (by clear * - hs2180; omega)
    have l2241 := L8 (0) (s 0 + q - 1) (by clear * - hs2180; omega) (by clear * - hs2180; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2178 l2240; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2178 l2240; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 l2240; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2178 l2240; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2178 l2240; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 l2240; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w2178 l2240; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 l2240; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w2178 l2240; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T7
theorem sub2242 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2243 := loc2t (s 6 + q)
  have w2244 := Wc (s 6) (s 6 + q) (by ring)
  have w2245 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2246 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 6 + q ∧ s 6 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j5 j6 j7 j8 p1 p3 p5 p6 p7 p8 p0 g0 g1 g3 g5 g6 g7 g8 w2244 w2245 A2243; rcases A2243 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2243
  rcases hs2246 with hs2246 | hs2246 | hs2246 | hs2246
  ·
    have l2247 := L7 (0) (s 6 + q) (by clear * - hs2246; omega) (by clear * - hs2246; omega)
    have l2248 := L7 (0) (s 6 + q - 1) (by clear * - hs2246; omega) (by clear * - hs2246; omega)
    have A2249 := loc2t (s 4 + q)
    have w2250 := Wc (s 4) (s 4 + q) (by ring)
    have w2251 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2252 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j5 j6 p5 p6 g5 g6 w2244 hs2246 l2247 w2250 A2249; rcases A2249 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2249
    have l2253 := L4 (0) (s 4 + q) (by clear * - hs2252; omega) (by clear * - hs2252; omega)
    have l2254 := L4 (0) (s 4 + q - 1) (by clear * - hs2252; omega) (by clear * - hs2252; omega)
    have A2255 := loc2t (s 0 + q)
    have w2256 := Wc (s 0) (s 0 + q) (by ring)
    have w2257 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2258 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 hlast hs2246 hs2252; omega
    clear A2255
    have l2259 := L4 (0) (s 0 + q) (by clear * - hs2258; omega) (by clear * - hs2258; omega)
    have l2260 := L4 (0) (s 0 + q - 1) (by clear * - hs2258; omega) (by clear * - hs2258; omega)
    have A2261 := loc2t (s 1 + q)
    have w2262 := Wc (s 1) (s 1 + q) (by ring)
    have w2263 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m5 m8 hlast j0 j1 j5 j6 j7 k7 p1 p5 p6 p7 g0 g1 g5 g6 hs2246 hs2252 w2257 l2260 w2262 A2261; rcases A2261 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2264 := L2 (1) (s 6 + q) (by clear * - hs2246; omega) (by clear * - m2 hs2246; omega)
    have l2265 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs2246; omega) (by clear * - hs2246; omega)
    have A2266 := loc2t (s 0 + q)
    have w2267 := Wc (s 0) (s 0 + q) (by ring)
    have w2268 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 m7 m8 hlast j0 j1 j3 j4 j5 j7 j8 k3 k4 p1 p3 p4 p5 p6 p7 p8 p0 g1 g5 g7 g8 w2244 w2245 hs2246 l2264 l2265 w2268 A2266; rcases A2266 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2269 := L2 (1) (s 6 + q) (by clear * - hs2246; omega) (by clear * - hs2246; omega)
    have l2270 := L2 (1) (s 6 + q - 1) (by clear * - hs2246; omega) (by clear * - hs2246; omega)
    have A2271 := loc2t (s 1 + q)
    have w2272 := Wc (s 1) (s 1 + q) (by ring)
    have w2273 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2274 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m3 m6 m7 m8 hlast j0 j1 j3 j7 j8 k3 p1 p3 p6 p7 p8 p0 g0 g1 g7 g8 w2244 w2245 hs2246 l2269 l2270 w2272 w2273 A2271; rcases A2271 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2271
    have l2275 := L4 (0) (s 1 + q) (by clear * - hs2274; omega) (by clear * - hs2274; omega)
    have l2276 := L4 (0) (s 1 + q - 1) (by clear * - hs2274; omega) (by clear * - hs2274; omega)
    have A2277 := loc2t (s 0 + q)
    have w2278 := Wc (s 0) (s 0 + q) (by ring)
    have w2279 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2280 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m6 m7 m8 hlast j0 j1 j3 j4 j7 j8 k3 k4 p1 p3 p4 p7 p8 p0 g1 g7 g8 w2244 hs2246 l2269 w2272 l2275 w2278 w2279 A2277; rcases A2277 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2277
    have l2281 := L4 (0) (s 0 + q) (by clear * - hs2280; omega) (by clear * - m0 hs2274; omega)
    have l2282 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2280; omega) (by clear * - hs2280; omega)
    have A2283 := loc2t (s 2 + q)
    have w2284 := Wc (s 2) (s 2 + q) (by ring)
    have w2285 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2286 : s 2 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m6 m7 m8 hlast j0 j1 j3 j4 j7 j8 k3 k4 p1 p2 p3 p4 p7 p8 p0 g1 g7 g8 w2244 hs2246 l2269 w2272 hs2274 l2275 w2284 w2285 A2283; rcases A2283 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2283
    have l2287 := L5 (0) (s 2 + q) (by clear * - hs2286; omega) (by clear * - hq1 hs2246; omega)
    have l2288 := L4 (0) (s 2 + q - 1) (by clear * - m1 hs2274; omega) (by clear * - hs2286; omega)
    have A2289 := loc2t (s 3 + q)
    have w2290 := Wc (s 3) (s 3 + q) (by ring)
    have w2291 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2292 : s 3 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m1 m3 m6 j0 j1 j4 j7 j8 k4 p1 p3 p4 p7 p8 p0 g1 g7 g8 w2244 hs2246 l2269 w2272 l2275 hs2280 hs2286 w2290 w2291 A2289; rcases A2289 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2289
    have l2293 := L8 (0) (s 3 + q) (by clear * - hs2292; omega) (by clear * - hq1 m3 hs2280; omega)
    have l2294 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs2292; omega) (by clear * - hs2292; omega)
    have A2295 := loc2t (s 4 + q)
    have w2296 := Wc (s 4) (s 4 + q) (by ring)
    have w2297 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m6 m7 m8 hlast j0 j1 j3 j4 j7 j8 k3 k4 p1 p3 p4 p7 p8 p0 g1 g7 g8 w2244 hs2246 l2269 w2272 l2275 hs2280 w2296 w2297 A2295; rcases A2295 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2298 := L3 (1) (s 6 + q) (by clear * - hs2246; omega) (by clear * - hs2246; omega)
    have l2299 := L3 (1) (s 6 + q - 1) (by clear * - hs2246; omega) (by clear * - hs2246; omega)
    have A2300 := loc2t (s 0 + q)
    have w2301 := Wc (s 0) (s 0 + q) (by ring)
    have w2302 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 m7 m8 hlast j0 j4 j5 j6 j7 j8 k4 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w2244 hs2246 l2298 w2301 A2300; rcases A2300 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2303 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2304 := loc2t (s 0 + q)
  have w2305 := Wc (s 0) (s 0 + q) (by ring)
  have w2306 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2307 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 w2306 A2304; rcases A2304 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2304
  rcases hs2307 with hs2307 | hs2307 | hs2307 | hs2307 | hs2307 | hs2307 | hs2307 | hs2307
  ·
    have l2308 := L0 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have l2309 := L0 (0) (s 0 + q - 1) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2306 l2309; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2306 l2309; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2306 l2309; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2306 l2309; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2306 l2309; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2306 l2309; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2306 l2309; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2306 l2309; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2306 l2309; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T8
  ·
    have l2310 := L1 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - m1 hs2307; omega)
    have l2311 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs2307; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2306 l2311; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2306 l2311; omega
    have e2 : v 2 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 w2306 l2310 l2311; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2306 l2311; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2306 l2311; omega
    have e5 : v 5 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 w2306 l2310 l2311; omega
    have e6 : v 6 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 w2306 l2310 l2311; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2306 l2311; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 w2306 l2310 l2311; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T8
  ·
    have l2312 := L2 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have l2313 := L2 (0) (s 0 + q - 1) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2305 w2306 l2312 l2313; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2305 w2306 l2312 l2313; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 k1 p1 p2 g2 w2305 w2306 l2312 l2313; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2305 w2306 l2312 l2313; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2305 w2306 l2312 l2313; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k4 k7 p3 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 w2306 l2312 l2313; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k4 k7 p3 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 w2306 l2312 l2313; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2305 w2306 l2312 l2313; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k4 k7 p3 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 w2306 l2312 l2313; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T8
  ·
    have l2314 := L3 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - m3 hs2307; omega)
    have l2315 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2307; omega) (by clear * - hs2307; omega)
    have A2316 := loc2u (s 0 - q)
    have w2317 := Wc (s 0 - q) (s 0) (by ring)
    have w2318 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2319 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 j8 k4 k7 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 hs2307 l2314 w2317 w2318 A2316; rcases A2316 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2316
    rcases hs2319 with hs2319 | hs2319 | hs2319
    ·
      have l2320 := L6 (-1) (s 0 - q) (by clear * - hs2319; omega) (by clear * - hs2319; omega)
      have l2321 := L6 (-1) (s 0 - q - 1) (by clear * - hs2319; omega) (by clear * - hs2319; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w2317 w2318 l2320 l2321; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2317 w2318 l2320 l2321; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k4 p1 p2 p3 p4 p5 p6 g2 g5 g6 w2317 w2318 l2320 l2321; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2317 w2318 l2320 l2321; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2317 w2318 l2320 l2321; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 k4 p4 p5 p6 g5 g6 w2305 l2314 w2317 w2318 l2320 l2321; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 k4 p4 p5 p6 g5 g6 w2305 l2314 w2317 w2318 l2320 l2321; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2317 w2318 l2320 l2321; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w2317 w2318 l2320 l2321; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T8
    ·
      have l2322 := L7 (-1) (s 0 - q) (by clear * - hs2319; omega) (by clear * - m7 hs2319; omega)
      have l2323 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2319; omega) (by clear * - hs2319; omega)
      have A2324 := loc2t (s 3 + q)
      have w2325 := Wc (s 3) (s 3 + q) (by ring)
      have w2326 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs2327 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j4 j5 j6 j7 j8 k4 k7 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 hs2307 l2314 hs2319 w2325 A2324; rcases A2324 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2324
      have l2328 := L7 (0) (s 3 + q) (by clear * - hs2327; omega) (by clear * - hs2327; omega)
      have l2329 := L7 (0) (s 3 + q - 1) (by clear * - hs2327; omega) (by clear * - hs2327; omega)
      have A2330 := loc2t (s 4 + q)
      have w2331 := Wc (s 4) (s 4 + q) (by ring)
      have w2332 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j3 j4 j8 p4 p8 g3 g4 g8 hs2319 w2326 hs2327 l2329 w2331 A2330; rcases A2330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2333 := L8 (-1) (s 0 - q) (by clear * - hs2319; omega) (by clear * - hs2319; omega)
      have l2334 := L8 (-1) (s 0 - q - 1) (by clear * - hs2319; omega) (by clear * - hs2319; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2317 l2333; omega
      have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2317 l2333; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2317 l2333; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2317 l2333; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2317 l2333; omega
      have e5 : v 5 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k4 k7 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 l2314 w2317 l2333; omega
      have e6 : v 6 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k4 k7 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 l2314 w2317 l2333; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2317 l2333; omega
      have e8 : v 8 = 1 := by clear * - j0 j4 j5 j6 j7 j8 k4 k7 p4 p5 p6 p7 p8 p0 g5 g6 g8 w2305 l2314 w2317 l2333; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T8
  ·
    have l2335 := L4 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - m4 hs2307; omega)
    have l2336 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2307; omega) (by clear * - hs2307; omega)
    have A2337 := loc2u (s 0 - q)
    have w2338 := Wc (s 0 - q) (s 0) (by ring)
    have w2339 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2340 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w2305 hs2307 l2335 w2338 w2339 A2337; rcases A2337 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2337
    have l2341 := L7 (-1) (s 0 - q) (by clear * - hs2340; omega) (by clear * - m7 hs2340; omega)
    have l2342 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs2340; omega) (by clear * - hs2340; omega)
    have A2343 := loc2t (s 4 + q)
    have w2344 := Wc (s 4) (s 4 + q) (by ring)
    have w2345 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2346 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w2305 hs2307 l2335 hs2340 w2344 A2343; rcases A2343 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2343
    have l2347 := L7 (0) (s 4 + q) (by clear * - hs2346; omega) (by clear * - hs2346; omega)
    have l2348 := L7 (0) (s 4 + q - 1) (by clear * - hs2346; omega) (by clear * - hs2346; omega)
    have A2349 := loc2t (s 1 + q)
    have w2350 := Wc (s 1) (s 1 + q) (by ring)
    have w2351 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j5 j6 j7 k7 p1 p4 p5 p6 p7 g1 g5 g6 w2306 hs2307 l2336 w2344 w2345 hs2346 l2347 l2348 w2350 A2349; rcases A2349 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2352 := L6 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have l2353 := L6 (0) (s 0 + q - 1) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w2305 w2306 l2352 l2353; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w2305 w2306 l2352 l2353; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k4 p1 p2 p3 p4 p5 p6 g2 g5 g6 w2305 w2306 l2352 l2353; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2305 w2306 l2352 l2353; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w2305 w2306 l2352 l2353; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k4 p1 p2 p3 p4 p5 p6 g2 g5 g6 w2305 w2306 l2352 l2353; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k1 k3 k4 p1 p2 p3 p4 p5 p6 g2 g5 g6 w2305 w2306 l2352 l2353; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w2305 w2306 l2352 l2353; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w2305 w2306 l2352 l2353; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T8
  ·
    have l2354 := L7 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - m7 hs2307; omega)
    have l2355 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs2307; omega) (by clear * - hs2307; omega)
    have A2356 := loc2t (s 1 + q)
    have w2357 := Wc (s 1) (s 1 + q) (by ring)
    have w2358 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2359 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs2307 w2357 A2356; rcases A2356 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2356
    have l2360 := L7 (0) (s 1 + q) (by clear * - hs2359; omega) (by clear * - hs2359; omega)
    have l2361 := L7 (0) (s 1 + q - 1) (by clear * - hs2359; omega) (by clear * - hs2359; omega)
    have A2362 := loc2t (s 4 + q)
    have w2363 := Wc (s 4) (s 4 + q) (by ring)
    have w2364 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2365 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j5 j6 j7 k7 p1 p5 p6 p7 p0 g1 g5 g6 hs2307 w2357 hs2359 l2360 w2363 A2362; rcases A2362 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2362
    have l2366 := L7 (0) (s 4 + q) (by clear * - hs2365; omega) (by clear * - hs2365; omega)
    have l2367 := L7 (0) (s 4 + q - 1) (by clear * - hs2365; omega) (by clear * - hs2365; omega)
    have A2368 := loc2t (s 2 + q)
    have w2369 := Wc (s 2) (s 2 + q) (by ring)
    have w2370 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m8 hlast j3 j4 p3 p4 g3 g4 hs2307 hs2359 w2363 hs2365 l2366 w2369 A2368; rcases A2368 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2371 := L8 (0) (s 0 + q) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have l2372 := L8 (0) (s 0 + q - 1) (by clear * - hs2307; omega) (by clear * - hs2307; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2305 l2371; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w2305 l2371; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 l2371; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2305 l2371; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w2305 l2371; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 l2371; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 l2371; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w2305 l2371; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w2305 l2371; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T8
theorem sub2373 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2374 := loc2t (s 7 + q)
  have w2375 := Wc (s 7) (s 7 + q) (by ring)
  have w2376 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs2377 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 2 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j5 j6 j7 j8 p1 p3 p5 p6 p7 p8 p0 g0 g1 g3 g5 g6 g7 g8 w2375 w2376 A2374; rcases A2374 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2374
  rcases hs2377 with hs2377 | hs2377 | hs2377 | hs2377
  ·
    have l2378 := L8 (0) (s 7 + q) (by clear * - hs2377; omega) (by clear * - hs2377; omega)
    have l2379 := L8 (0) (s 7 + q - 1) (by clear * - hs2377; omega) (by clear * - hs2377; omega)
    have A2380 := loc2t (s 4 + q)
    have w2381 := Wc (s 4) (s 4 + q) (by ring)
    have w2382 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2383 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j5 j6 j7 p5 p6 p7 g5 g6 g7 w2375 hs2377 l2378 w2381 A2380; rcases A2380 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2380
    have l2384 := L4 (0) (s 4 + q) (by clear * - hs2383; omega) (by clear * - hs2383; omega)
    have l2385 := L4 (0) (s 4 + q - 1) (by clear * - hs2383; omega) (by clear * - hs2383; omega)
    have A2386 := loc2t (s 0 + q)
    have w2387 := Wc (s 0) (s 0 + q) (by ring)
    have w2388 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m5 m6 m7 j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w2375 hs2377 l2378 hs2383 w2388 A2386; rcases A2386 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2389 := L2 (1) (s 7 + q) (by clear * - hs2377; omega) (by clear * - m2 hs2377; omega)
    have l2390 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs2377; omega) (by clear * - hs2377; omega)
    have A2391 := loc2t (s 0 + q)
    have w2392 := Wc (s 0) (s 0 + q) (by ring)
    have w2393 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2394 : s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k3 k4 p1 p3 p4 p5 p6 p7 p8 p0 g1 g5 g6 g8 w2375 w2376 hs2377 l2389 l2390 w2392 w2393 A2391; rcases A2391 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2391
    have l2395 := L3 (0) (s 0 + q) (by clear * - hs2394; omega) (by clear * - m3 hs2394; omega)
    have l2396 := L2 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs2377; omega) (by clear * - hs2394; omega)
    have A2397 := loc2t (s 1 + q)
    have w2398 := Wc (s 1) (s 1 + q) (by ring)
    have w2399 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2400 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 j0 j1 j3 j4 j5 j6 j8 k3 k4 p1 p3 p4 p5 p6 p7 p8 p0 g1 g5 g6 g8 w2375 w2376 l2389 l2390 hs2394 w2398 w2399 A2397; rcases A2397 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2397
    have l2401 := L6 (0) (s 1 + q) (by clear * - hs2400; omega) (by clear * - hs2400; omega)
    have l2402 := L6 (0) (s 1 + q - 1) (by clear * - hs2400; omega) (by clear * - hs2400; omega)
    have A2403 := loc2t (s 2 + q)
    have w2404 := Wc (s 2) (s 2 + q) (by ring)
    have w2405 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m3 m4 m5 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k3 k4 p1 p3 p4 p5 p6 p7 p8 p0 g1 g5 g6 g8 w2375 w2376 hs2377 l2389 l2390 hs2394 hs2400 w2404 A2403; rcases A2403 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2406 := L2 (1) (s 7 + q) (by clear * - hs2377; omega) (by clear * - hs2377; omega)
    have l2407 := L2 (1) (s 7 + q - 1) (by clear * - hs2377; omega) (by clear * - hs2377; omega)
    have A2408 := loc2t (s 2 + q)
    have w2409 := Wc (s 2) (s 2 + q) (by ring)
    have w2410 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2411 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m7 m8 hlast j0 j1 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g5 g6 g7 g8 w2375 hs2377 l2406 w2409 w2410 A2408; rcases A2408 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2408
    have l2412 := L6 (0) (s 2 + q) (by clear * - hs2411; omega) (by clear * - hq1 hs2377; omega)
    have l2413 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2411; omega) (by clear * - hs2411; omega)
    have A2414 := loc2t (s 0 + q)
    have w2415 := Wc (s 0) (s 0 + q) (by ring)
    have w2416 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2417 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m1 m7 m8 hlast j0 j1 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p8 p0 g1 g5 g8 w2375 hs2377 l2406 w2410 l2413 w2415 w2416 A2414; rcases A2414 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2414
    have l2418 := L3 (0) (s 0 + q) (by clear * - hs2417; omega) (by clear * - m3 hs2417; omega)
    have l2419 := L2 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs2377; omega) (by clear * - hs2417; omega)
    have A2420 := loc2t (s 3 + q)
    have w2421 := Wc (s 3) (s 3 + q) (by ring)
    have w2422 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m7 j0 j1 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p8 p0 g1 g5 g8 w2375 hs2377 l2406 w2410 l2413 hs2417 w2421 w2422 A2420; rcases A2420 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2423 := L3 (1) (s 7 + q) (by clear * - hs2377; omega) (by clear * - hs2377; omega)
    have l2424 := L3 (1) (s 7 + q - 1) (by clear * - hs2377; omega) (by clear * - hs2377; omega)
    have A2425 := loc2t (s 0 + q)
    have w2426 := Wc (s 0) (s 0 + q) (by ring)
    have w2427 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2428 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m7 m8 hlast j0 j4 j5 j6 j7 k4 p4 p5 p6 p7 g5 g6 g7 w2375 hs2377 l2423 w2426 w2427 A2425; rcases A2425 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2425
    have l2429 := L4 (0) (s 0 + q) (by clear * - hs2428; omega) (by clear * - m4 hs2428; omega)
    have l2430 := L3 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs2377; omega) (by clear * - hs2428; omega)
    have A2431 := loc2t (s 1 + q)
    have w2432 := Wc (s 1) (s 1 + q) (by ring)
    have w2433 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m7 j0 j1 j4 j5 j6 j8 k4 p1 p4 p5 p6 p8 p0 g1 g5 g6 g8 w2375 hs2377 l2423 hs2428 w2432 A2431; rcases A2431 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2434 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A2435 := loc2t (s 0 + q)
  have w2436 := Wc (s 0) (s 0 + q) (by ring)
  have w2437 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2438 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g5 g6 g7 g8 w2436 w2437 A2435; rcases A2435 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2435
  rcases hs2438 with hs2438 | hs2438
  ·
    have l2439 := L3 (0) (s 0 + q) (by clear * - hs2438; omega) (by clear * - m3 hs2438; omega)
    have l2440 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2438; omega) (by clear * - hs2438; omega)
    have A2441 := loc2t (s 3 + q)
    have w2442 := Wc (s 3) (s 3 + q) (by ring)
    have w2443 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 j0 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w2436 w2437 hs2438 l2439 l2440 w2442 w2443 A2441; rcases A2441 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2444 := L4 (0) (s 0 + q) (by clear * - hs2438; omega) (by clear * - m4 hs2438; omega)
    have l2445 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2438; omega) (by clear * - hs2438; omega)
    have A2446 := loc2t (s 1 + q)
    have w2447 := Wc (s 1) (s 1 + q) (by ring)
    have w2448 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2449 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j5 j6 j7 j8 p1 p5 p6 p7 p8 g1 g5 g6 g7 g8 w2436 hs2438 l2444 w2447 A2446; rcases A2446 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2446
    have l2450 := L4 (0) (s 1 + q) (by clear * - hs2449; omega) (by clear * - hs2449; omega)
    have l2451 := L4 (0) (s 1 + q - 1) (by clear * - hs2449; omega) (by clear * - hs2449; omega)
    have A2452 := loc2t (s 2 + q)
    have w2453 := Wc (s 2) (s 2 + q) (by ring)
    have w2454 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j3 j5 j6 j7 j8 p1 p2 p3 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 g8 w2436 w2437 l2444 l2445 hs2449 w2453 w2454 A2452; rcases A2452 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
