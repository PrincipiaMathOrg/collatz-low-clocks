import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 4

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
--++-++-, --++-+++, --+++---, --+++--+, --+++-+-, --+++-++, --++++--, --++++-+, --+++++-, --++++++, -+------, -+-----+, -+----+-, -+----++, -+---+--, -+---+-+, -+---++- of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

set_option maxHeartbeats 4000000

theorem sub1602 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1603 := loc2t (s 0 + q)
  have w1604 := Wc (s 0) (s 0 + q) (by ring)
  have w1605 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1606 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 g6 w1604 w1605 A1603; rcases A1603 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1603
  have l1607 := L4 (0) (s 0 + q) (by clear * - hs1606; omega) (by clear * - m4 hs1606; omega)
  have l1608 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1606; omega) (by clear * - hs1606; omega)
  have A1609 := loc2t (s 1 + q)
  have w1610 := Wc (s 1) (s 1 + q) (by ring)
  have w1611 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1612 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j5 j7 k7 p1 p5 p7 p0 g1 g5 g7 w1604 hs1606 l1607 w1610 A1609; rcases A1609 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1609
  have l1613 := L4 (0) (s 1 + q) (by clear * - hs1612; omega) (by clear * - hs1612; omega)
  have l1614 := L4 (0) (s 1 + q - 1) (by clear * - hs1612; omega) (by clear * - hs1612; omega)
  have A1615 := loc2t (s 4 + q)
  have w1616 := Wc (s 4) (s 4 + q) (by ring)
  have w1617 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 j0 j1 j2 j3 j4 j7 k4 p1 p2 p3 p4 p7 p0 g1 g2 g3 g7 hs1606 w1610 hs1612 l1613 w1616 w1617 A1615; rcases A1615 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1618 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1619 := loc2t (s 0 + q)
  have w1620 := Wc (s 0) (s 0 + q) (by ring)
  have w1621 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1622 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k1 k4 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 g6 g7 w1620 w1621 A1619; rcases A1619 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1619
  have l1623 := L4 (0) (s 0 + q) (by clear * - hs1622; omega) (by clear * - m4 hs1622; omega)
  have l1624 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1622; omega) (by clear * - hs1622; omega)
  have A1625 := loc2t (s 1 + q)
  have w1626 := Wc (s 1) (s 1 + q) (by ring)
  have w1627 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1628 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j5 j6 j7 p1 p5 p6 p7 g1 g5 g6 g7 w1620 hs1622 l1623 w1626 A1625; rcases A1625 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1625
  have l1629 := L4 (0) (s 1 + q) (by clear * - hs1628; omega) (by clear * - hs1628; omega)
  have l1630 := L4 (0) (s 1 + q - 1) (by clear * - hs1628; omega) (by clear * - hs1628; omega)
  have A1631 := loc2t (s 4 + q)
  have w1632 := Wc (s 4) (s 4 + q) (by ring)
  have w1633 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 j5 j6 j7 p4 p5 p6 p7 p0 g5 g6 g7 w1621 hs1622 l1624 hs1628 w1632 w1633 A1631; rcases A1631 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1634 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1635 := loc2t (s 2 + q)
  have w1636 := Wc (s 2) (s 2 + q) (by ring)
  have w1637 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1638 : ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 j7 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g3 g5 g6 g7 w1636 w1637 A1635; rcases A1635 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1635
  have l1639 := L0 (1) (s 2 + q) (by clear * - hs1638; omega) (by clear * - hs1638; omega)
  have l1640 := L0 (1) (s 2 + q - 1) (by clear * - hs1638; omega) (by clear * - hs1638; omega)
  have A1641 := loc2t (s 3 + q)
  have w1642 := Wc (s 3) (s 3 + q) (by ring)
  have w1643 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 p2 p3 g2 g3 w1637 hs1638 l1640 w1642 A1641; rcases A1641 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1644 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1645 := loc2t (s 0 + q)
  have w1646 := Wc (s 0) (s 0 + q) (by ring)
  have w1647 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1648 : s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k1 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g7 w1646 w1647 A1645; rcases A1645 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1645
  rcases hs1648 with hs1648 | hs1648
  ·
    have l1649 := L5 (0) (s 0 + q) (by clear * - hs1648; omega) (by clear * - m5 hs1648; omega)
    have l1650 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1648; omega) (by clear * - hs1648; omega)
    have A1651 := loc2u (s 0 - q)
    have w1652 := Wc (s 0 - q) (s 0) (by ring)
    have w1653 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j6 k1 p1 p2 p3 p4 p6 g2 g3 g4 g6 w1646 w1647 hs1648 l1649 l1650 w1652 w1653 A1651; rcases A1651 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1654 := L6 (0) (s 0 + q) (by clear * - hs1648; omega) (by clear * - m6 hs1648; omega)
    have l1655 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1648; omega) (by clear * - hs1648; omega)
    have A1656 := loc2t (s 1 + q)
    have w1657 := Wc (s 1) (s 1 + q) (by ring)
    have w1658 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1659 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 k1 p1 p0 g1 hs1648 w1657 A1656; rcases A1656 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1656
    have l1660 := L6 (0) (s 1 + q) (by clear * - hs1659; omega) (by clear * - hs1659; omega)
    have l1661 := L6 (0) (s 1 + q - 1) (by clear * - hs1659; omega) (by clear * - hs1659; omega)
    have A1662 := loc2t (s 4 + q)
    have w1663 := Wc (s 4) (s 4 + q) (by ring)
    have w1664 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1665 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j2 j3 p2 p3 p4 g2 g3 hs1648 w1657 hs1659 l1660 w1664 A1662; rcases A1662 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1662
    have l1666 := L7 (0) (s 4 + q) (by clear * - hs1665; omega) (by clear * - hs1665; omega)
    have l1667 := L7 (0) (s 4 + q - 1) (by clear * - hs1665; omega) (by clear * - hs1665; omega)
    have A1668 := loc2t (s 2 + q)
    have w1669 := Wc (s 2) (s 2 + q) (by ring)
    have w1670 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1671 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j3 j4 p3 p4 g3 g4 hs1648 hs1659 w1663 l1666 w1669 A1668; rcases A1668 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1668
    have l1672 := L6 (0) (s 2 + q) (by clear * - hs1671; omega) (by clear * - hs1671; omega)
    have l1673 := L6 (0) (s 2 + q - 1) (by clear * - hs1671; omega) (by clear * - hs1671; omega)
    have A1674 := loc2t (s 3 + q)
    have w1675 := Wc (s 3) (s 3 + q) (by ring)
    have w1676 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1677 : s 3 + q = (s 7 + 0 * K) := by clear * - m2 m3 m4 m5 j2 j3 j4 p2 p3 p4 g2 g3 g4 hs1648 w1657 hs1659 l1660 w1663 hs1665 l1666 hs1671 w1675 w1676 A1674; rcases A1674 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1674
    have l1678 := L7 (0) (s 3 + q) (by clear * - hs1677; omega) (by clear * - m3 hs1665; omega)
    have l1679 := L6 (0) (s 3 + q - 1) (by clear * - m1 m2 hs1659; omega) (by clear * - hs1677; omega)
    have A1680 := loc2t (s 5 + q)
    have w1681 := Wc (s 5) (s 5 + q) (by ring)
    have w1682 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1683 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 m5 hs1648 hs1665; omega
    clear A1680
    have l1684 := L7 (0) (s 5 + q) (by clear * - hs1683; omega) (by clear * - hs1683; omega)
    have l1685 := L7 (0) (s 5 + q - 1) (by clear * - hs1683; omega) (by clear * - hs1683; omega)
    have A1686 := loc2t (s 6 + q)
    have w1687 := Wc (s 6) (s 6 + q) (by ring)
    have w1688 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 j2 j3 j4 p2 p3 p4 g2 g3 g4 hs1648 w1657 l1660 w1663 l1666 hs1671 hs1677 w1687 A1686; rcases A1686 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1689 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1690 := loc2t (s 0 + q)
  have w1691 := Wc (s 0) (s 0 + q) (by ring)
  have w1692 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1693 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k1 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g6 w1691 w1692 A1690; rcases A1690 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1690
  have l1694 := L5 (0) (s 0 + q) (by clear * - hs1693; omega) (by clear * - m5 hs1693; omega)
  have l1695 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1693; omega) (by clear * - hs1693; omega)
  have A1696 := loc2t (s 1 + q)
  have w1697 := Wc (s 1) (s 1 + q) (by ring)
  have w1698 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1699 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j7 k1 p1 p7 p0 g1 g7 hs1693 w1697 A1696; rcases A1696 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1696
  have l1700 := L5 (0) (s 1 + q) (by clear * - hs1699; omega) (by clear * - hs1699; omega)
  have l1701 := L5 (0) (s 1 + q - 1) (by clear * - hs1699; omega) (by clear * - hs1699; omega)
  have A1702 := loc2t (s 2 + q)
  have w1703 := Wc (s 2) (s 2 + q) (by ring)
  have w1704 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1705 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m6 j0 j3 j4 j5 j7 k5 p3 p4 p5 p7 p0 g3 g4 g7 w1691 hs1693 l1694 hs1699 w1703 A1702; rcases A1702 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1702
  have l1706 := L5 (0) (s 2 + q) (by clear * - hs1705; omega) (by clear * - hs1705; omega)
  have l1707 := L5 (0) (s 2 + q - 1) (by clear * - hs1705; omega) (by clear * - hs1705; omega)
  have A1708 := loc2t (s 3 + q)
  have w1709 := Wc (s 3) (s 3 + q) (by ring)
  have w1710 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - m1 m2 m3 m4 m6 m7 hlast j0 j2 j3 j4 j5 j7 k5 p2 p3 p4 p5 p7 p0 g2 g3 g4 g7 w1691 hs1693 l1694 w1697 hs1699 l1700 w1709 w1710 A1708; rcases A1708 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1711 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1712 := loc2t (s 0 + q)
  have w1713 := Wc (s 0) (s 0 + q) (by ring)
  have w1714 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1715 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k1 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g6 g7 w1713 w1714 A1712; rcases A1712 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1712
  have l1716 := L5 (0) (s 0 + q) (by clear * - hs1715; omega) (by clear * - m5 hs1715; omega)
  have l1717 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1715; omega) (by clear * - hs1715; omega)
  have A1718 := loc2t (s 1 + q)
  have w1719 := Wc (s 1) (s 1 + q) (by ring)
  have w1720 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1721 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j1 j5 j6 j7 k5 p1 p5 p6 p7 g1 g6 g7 w1714 hs1715 l1717 w1719 A1718; rcases A1718 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1718
  have l1722 := L5 (0) (s 1 + q) (by clear * - hs1721; omega) (by clear * - hs1721; omega)
  have l1723 := L5 (0) (s 1 + q - 1) (by clear * - hs1721; omega) (by clear * - hs1721; omega)
  have A1724 := loc2t (s 5 + q)
  have w1725 := Wc (s 5) (s 5 + q) (by ring)
  have w1726 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 j0 j2 j3 j4 j5 k5 p2 p3 p4 p5 p0 g2 g3 g4 w1713 hs1715 l1716 w1719 hs1721 l1722 w1725 w1726 A1724; rcases A1724 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1727 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1728 := loc2t (s 0 + q)
  have w1729 := Wc (s 0) (s 0 + q) (by ring)
  have w1730 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k1 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g7 w1729 w1730 A1728; rcases A1728 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1731 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1732 := loc2t (s 0 + q)
  have w1733 := Wc (s 0) (s 0 + q) (by ring)
  have w1734 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1735 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k1 k6 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g7 w1733 w1734 A1732; rcases A1732 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1732
  have l1736 := L6 (0) (s 0 + q) (by clear * - hs1735; omega) (by clear * - m6 hs1735; omega)
  have l1737 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1735; omega) (by clear * - hs1735; omega)
  have A1738 := loc2t (s 1 + q)
  have w1739 := Wc (s 1) (s 1 + q) (by ring)
  have w1740 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1741 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j2 j3 j4 j5 p2 p3 p4 p5 p0 g2 g3 g4 g5 w1734 hs1735 l1737 w1739 A1738; rcases A1738 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1738
  have l1742 := L6 (0) (s 1 + q) (by clear * - hs1741; omega) (by clear * - hs1741; omega)
  have l1743 := L6 (0) (s 1 + q - 1) (by clear * - hs1741; omega) (by clear * - hs1741; omega)
  have A1744 := loc2t (s 2 + q)
  have w1745 := Wc (s 2) (s 2 + q) (by ring)
  have w1746 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs1747 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j3 j4 j5 j6 k6 p3 p4 p5 p6 p0 g3 g4 g5 w1733 hs1735 l1736 hs1741 w1745 A1744; rcases A1744 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1744
  have l1748 := L6 (0) (s 2 + q) (by clear * - hs1747; omega) (by clear * - hs1747; omega)
  have l1749 := L6 (0) (s 2 + q - 1) (by clear * - hs1747; omega) (by clear * - hs1747; omega)
  have A1750 := loc2t (s 3 + q)
  have w1751 := Wc (s 3) (s 3 + q) (by ring)
  have w1752 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j0 j2 j3 j4 j5 j6 k6 p2 p3 p4 p5 p6 p0 g2 g3 g4 g5 w1733 hs1735 l1736 w1739 hs1741 l1742 w1751 A1750; rcases A1750 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1753 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1754 := loc2t (s 0 + q)
  have w1755 := Wc (s 0) (s 0 + q) (by ring)
  have w1756 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k1 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 w1755 w1756 A1754; rcases A1754 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1757 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1758 := loc2t (s 0 + q)
  have w1759 := Wc (s 0) (s 0 + q) (by ring)
  have w1760 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 j0 j1 j2 j3 j4 j5 j6 j7 k1 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 g7 w1759 w1760 A1758; rcases A1758 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1761 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1762 := loc2t (s 1 + q)
  have w1763 := Wc (s 1) (s 1 + q) (by ring)
  have w1764 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g2 g3 g4 g5 g6 g7 w1763 w1764 A1762; rcases A1762 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1765 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1766 := loc2t (s 1 + q)
  have w1767 := Wc (s 1) (s 1 + q) (by ring)
  have w1768 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1769 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 w1767 w1768 A1766; rcases A1766 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1766
  rcases hs1769 with hs1769 | hs1769 | hs1769
  ·
    have l1770 := L2 (0) (s 1 + q) (by clear * - hs1769; omega) (by clear * - hs1769; omega)
    have l1771 := L2 (0) (s 1 + q - 1) (by clear * - hs1769; omega) (by clear * - hs1769; omega)
    have A1772 := loc2t (s 6 + q)
    have w1773 := Wc (s 6) (s 6 + q) (by ring)
    have w1774 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1775 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j5 p1 p3 p4 p5 p6 p0 g0 g1 g3 g4 g5 w1768 hs1769 l1771 w1773 w1774 A1772; rcases A1772 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1772
    have l1776 := L6 (0) (s 6 + q) (by clear * - hs1775; omega) (by clear * - hs1775; omega)
    have l1777 := L6 (0) (s 6 + q - 1) (by clear * - hs1775; omega) (by clear * - hs1775; omega)
    have A1778 := loc2t (s 3 + q)
    have w1779 := Wc (s 3) (s 3 + q) (by ring)
    have w1780 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m7 hlast j4 j5 j6 p4 p5 p6 g4 g5 g6 hs1769 hs1775 w1779 A1778; rcases A1778 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1781 := L7 (0) (s 1 + q) (by clear * - hs1769; omega) (by clear * - m7 hlast hs1769; omega)
    have l1782 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1769; omega) (by clear * - hs1769; omega)
    have A1783 := loc2t (s 0 + q)
    have w1784 := Wc (s 0) (s 0 + q) (by ring)
    have w1785 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g2 g3 g4 g5 g6 w1767 w1768 l1781 l1782 w1784 w1785 A1783; rcases A1783 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1786 := L7 (0) (s 1 + q) (by clear * - hs1769; omega) (by clear * - hs1769; omega)
    have l1787 := L7 (0) (s 1 + q - 1) (by clear * - hs1769; omega) (by clear * - hs1769; omega)
    have A1788 := loc2t (s 4 + q)
    have w1789 := Wc (s 4) (s 4 + q) (by ring)
    have w1790 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w1767 w1768 hs1769 l1786 l1787 w1789 A1788; rcases A1788 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1791 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1792 := loc2t (s 1 + q)
  have w1793 := Wc (s 1) (s 1 + q) (by ring)
  have w1794 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1795 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w1793 w1794 A1792; rcases A1792 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1792
  rcases hs1795 with hs1795 | hs1795 | hs1795
  ·
    have l1796 := L2 (0) (s 1 + q) (by clear * - hs1795; omega) (by clear * - hs1795; omega)
    have l1797 := L2 (0) (s 1 + q - 1) (by clear * - hs1795; omega) (by clear * - hs1795; omega)
    have A1798 := loc2t (s 5 + q)
    have w1799 := Wc (s 5) (s 5 + q) (by ring)
    have w1800 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1801 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j7 p1 p3 p4 p5 p7 p0 g0 g1 g3 g4 g7 w1794 hs1795 l1797 w1799 w1800 A1798; rcases A1798 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1798
    have l1802 := L5 (0) (s 5 + q) (by clear * - hs1801; omega) (by clear * - hs1801; omega)
    have l1803 := L5 (0) (s 5 + q - 1) (by clear * - hs1801; omega) (by clear * - hs1801; omega)
    have A1804 := loc2t (s 3 + q)
    have w1805 := Wc (s 3) (s 3 + q) (by ring)
    have w1806 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m6 m7 hlast j4 j5 p4 p5 g4 g5 hs1795 hs1801 w1805 A1804; rcases A1804 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1807 := L6 (0) (s 1 + q) (by clear * - hs1795; omega) (by clear * - m6 hs1795; omega)
    have l1808 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs1795; omega) (by clear * - hs1795; omega)
    have A1809 := loc2t (s 6 + q)
    have w1810 := Wc (s 6) (s 6 + q) (by ring)
    have w1811 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m0 m6 m7 hlast j2 j3 j4 j5 p1 p2 p3 p4 p5 p6 g2 g3 g4 g5 w1793 w1794 hs1795 l1807 l1808 w1810 w1811 A1809; rcases A1809 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1812 := L7 (0) (s 1 + q) (by clear * - hs1795; omega) (by clear * - hs1795; omega)
    have l1813 := L7 (0) (s 1 + q - 1) (by clear * - hs1795; omega) (by clear * - hs1795; omega)
    have A1814 := loc2t (s 4 + q)
    have w1815 := Wc (s 4) (s 4 + q) (by ring)
    have w1816 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w1793 w1794 hs1795 l1812 l1813 w1815 A1814; rcases A1814 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1817 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1818 := loc2t (s 6 + q)
  have w1819 := Wc (s 6) (s 6 + q) (by ring)
  have w1820 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1821 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 g2 g3 g4 g5 g6 g7 w1819 w1820 A1818; rcases A1818 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1818
  rcases hs1821 with hs1821 | hs1821 | hs1821
  ·
    have l1822 := L0 (1) (s 6 + q) (by clear * - hs1821; omega) (by clear * - hs1821; omega)
    have l1823 := L0 (1) (s 6 + q - 1) (by clear * - hs1821; omega) (by clear * - hs1821; omega)
    have A1824 := loc2t (s 1 + q)
    have w1825 := Wc (s 1) (s 1 + q) (by ring)
    have w1826 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1827 : s 1 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 j4 j5 p1 p2 p3 p4 p5 p6 g2 g3 g4 g5 w1819 w1820 hs1821 l1822 l1823 w1825 w1826 A1824; rcases A1824 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1824
    have l1828 := L7 (0) (s 1 + q) (by clear * - hs1827; omega) (by clear * - m7 hlast hs1827; omega)
    have l1829 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1827; omega) (by clear * - hs1827; omega)
    have A1830 := loc2t (s 0 + q)
    have w1831 := Wc (s 0) (s 0 + q) (by ring)
    have w1832 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA j2 j3 j4 j5 p2 p3 p4 p5 p6 p0 g2 g3 g4 g5 w1820 l1823 w1825 l1828 w1831 w1832 A1830; rcases A1830 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1833 := L1 (1) (s 6 + q) (by clear * - hs1821; omega) (by clear * - m1 hs1821; omega)
    have l1834 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs1821; omega) (by clear * - hs1821; omega)
    have A1835 := loc2t (s 0 + q)
    have w1836 := Wc (s 0) (s 0 + q) (by ring)
    have w1837 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 j2 j3 j4 j5 j7 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g7 w1819 w1820 l1833 l1834 w1836 w1837 A1835; rcases A1835 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1838 := L4 (1) (s 6 + q) (by clear * - hs1821; omega) (by clear * - hs1821; omega)
    have l1839 := L4 (1) (s 6 + q - 1) (by clear * - hs1821; omega) (by clear * - hs1821; omega)
    have A1840 := loc2t (s 0 + q)
    have w1841 := Wc (s 0) (s 0 + q) (by ring)
    have w1842 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 hlast j6 j7 p6 p7 p0 g6 g7 w1820 hs1821 l1839 w1842 A1840; rcases A1840 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1843 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1844 := loc2t (s 1 + q)
  have w1845 := Wc (s 1) (s 1 + q) (by ring)
  have w1846 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1847 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g4 g6 g7 w1845 w1846 A1844; rcases A1844 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1844
  rcases hs1847 with hs1847 | hs1847 | hs1847
  ·
    have l1848 := L2 (0) (s 1 + q) (by clear * - hs1847; omega) (by clear * - hs1847; omega)
    have l1849 := L2 (0) (s 1 + q - 1) (by clear * - hs1847; omega) (by clear * - hs1847; omega)
    have A1850 := loc2t (s 4 + q)
    have w1851 := Wc (s 4) (s 4 + q) (by ring)
    have w1852 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1853 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j6 j7 p1 p3 p4 p6 p7 p0 g0 g1 g3 g4 g6 g7 w1846 hs1847 l1849 w1851 A1850; rcases A1850 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1850
    have l1854 := L4 (0) (s 4 + q) (by clear * - hs1853; omega) (by clear * - hs1853; omega)
    have l1855 := L4 (0) (s 4 + q - 1) (by clear * - hs1853; omega) (by clear * - hs1853; omega)
    have A1856 := loc2t (s 3 + q)
    have w1857 := Wc (s 3) (s 3 + q) (by ring)
    have w1858 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m5 m6 m7 hlast j3 j4 p4 g3 g4 hs1847 hs1853 w1858 A1856; rcases A1856 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1859 := L5 (0) (s 1 + q) (by clear * - hs1847; omega) (by clear * - m5 hs1847; omega)
    have l1860 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs1847; omega) (by clear * - hs1847; omega)
    have A1861 := loc2t (s 5 + q)
    have w1862 := Wc (s 5) (s 5 + q) (by ring)
    have w1863 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m0 m5 m6 m7 hlast j0 j2 j3 j6 j7 p1 p2 p3 p5 p6 p7 p0 g0 g2 g3 g6 g7 w1846 hs1847 l1860 w1862 w1863 A1861; rcases A1861 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1864 := L7 (0) (s 1 + q) (by clear * - hs1847; omega) (by clear * - hs1847; omega)
    have l1865 := L7 (0) (s 1 + q - 1) (by clear * - hs1847; omega) (by clear * - hs1847; omega)
    have A1866 := loc2t (s 4 + q)
    have w1867 := Wc (s 4) (s 4 + q) (by ring)
    have w1868 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w1845 w1846 hs1847 l1864 l1865 w1867 A1866; rcases A1866 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1869 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A1870 := loc2t (s 1 + q)
  have w1871 := Wc (s 1) (s 1 + q) (by ring)
  have w1872 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1873 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j3 j4 j6 p1 p2 p3 p4 p6 g1 g2 g3 g4 g6 w1871 w1872 A1870; rcases A1870 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1870
  rcases hs1873 with hs1873 | hs1873 | hs1873 | hs1873 | hs1873 | hs1873
  ·
    have l1874 := L2 (0) (s 1 + q) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have l1875 := L2 (0) (s 1 + q - 1) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have A1876 := loc2t (s 5 + q)
    have w1877 := Wc (s 5) (s 5 + q) (by ring)
    have w1878 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1879 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j5 j6 k6 p1 p3 p4 p5 p6 p0 g0 g1 g3 g4 g5 w1872 hs1873 l1875 w1877 w1878 A1876; rcases A1876 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1876
    have l1880 := L6 (0) (s 5 + q) (by clear * - hs1879; omega) (by clear * - hs1879; omega)
    have l1881 := L6 (0) (s 5 + q - 1) (by clear * - hs1879; omega) (by clear * - hs1879; omega)
    have A1882 := loc2t (s 6 + q)
    have w1883 := Wc (s 6) (s 6 + q) (by ring)
    have w1884 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1885 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m7 hlast j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w1872 hs1873 l1875 w1878 hs1879 l1881 w1883 A1882; rcases A1882 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1882
    have l1886 := L6 (0) (s 6 + q) (by clear * - hs1885; omega) (by clear * - hs1885; omega)
    have l1887 := L6 (0) (s 6 + q - 1) (by clear * - hs1885; omega) (by clear * - hs1885; omega)
    have A1888 := loc2t (s 3 + q)
    have w1889 := Wc (s 3) (s 3 + q) (by ring)
    have w1890 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m7 hlast j3 j4 p4 p5 g3 g4 hs1873 w1878 l1881 hs1885 w1890 A1888; rcases A1888 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1891 := L5 (0) (s 1 + q) (by clear * - hs1873; omega) (by clear * - m5 hs1873; omega)
    have l1892 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs1873; omega) (by clear * - hs1873; omega)
    have A1893 := loc2t (s 5 + q)
    have w1894 := Wc (s 5) (s 5 + q) (by ring)
    have w1895 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1896 : s 5 + q = (s 7 + 0 * K) := by clear * - hq1 hq2 m0 m5 m6 m7 hlast j0 j2 j3 j4 j6 j7 k6 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g7 w1871 hs1873 l1891 w1894 w1895 A1893; rcases A1893 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1893
    have l1897 := L7 (0) (s 5 + q) (by clear * - hs1896; omega) (by clear * - m7 hlast hs1896; omega)
    have l1898 := L6 (0) (s 5 + q - 1) (by clear * - m6 hs1896; omega) (by clear * - hs1896; omega)
    have A1899 := loc2t (s 2 + q)
    have w1900 := Wc (s 2) (s 2 + q) (by ring)
    have w1901 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1902 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m7 hlast j3 j4 p3 p4 p5 g3 g4 hs1873 w1895 hs1896 l1898 w1900 A1899; rcases A1899 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1899
    have l1903 := L5 (0) (s 2 + q) (by clear * - hs1902; omega) (by clear * - hs1902; omega)
    have l1904 := L5 (0) (s 2 + q - 1) (by clear * - hs1902; omega) (by clear * - hs1902; omega)
    have A1905 := loc2t (s 3 + q)
    have w1906 := Wc (s 3) (s 3 + q) (by ring)
    have w1907 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1908 : s 3 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m7 hlast j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 w1871 l1891 w1895 hs1896 l1898 hs1902 w1906 w1907 A1905; rcases A1905 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1905
    have l1909 := L6 (0) (s 3 + q) (by clear * - hs1908; omega) (by clear * - m3 m4 hs1896; omega)
    have l1910 := L5 (0) (s 3 + q - 1) (by clear * - m2 hs1902; omega) (by clear * - hs1908; omega)
    have A1911 := loc2t (s 4 + q)
    have w1912 := Wc (s 4) (s 4 + q) (by ring)
    have w1913 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1914 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m3 m4 hs1896 hs1908; omega
    clear A1911
    have l1915 := L6 (0) (s 4 + q) (by clear * - hs1914; omega) (by clear * - hs1914; omega)
    have l1916 := L6 (0) (s 4 + q - 1) (by clear * - hs1914; omega) (by clear * - hs1914; omega)
    have A1917 := loc2t (s 6 + q)
    have w1918 := Wc (s 6) (s 6 + q) (by ring)
    have w1919 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1920 : s 6 + q = (s 0 + 1 * K) := by clear * - hq1 m0 m1 m7 hlast j2 j3 j4 p2 p3 p4 p5 p6 g2 g3 g4 w1871 l1891 w1895 hs1896 l1898 hs1902 hs1908 hs1914 w1918 w1919 A1917; rcases A1917 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1917
    have l1921 := L0 (1) (s 6 + q) (by clear * - hs1920; omega) (by clear * - m0 hs1920; omega)
    have l1922 := L7 (0) (s 6 + q - 1) (by clear * - hs1896 hs1902; omega) (by clear * - hs1920; omega)
    have A1923 := loc2t (s 0 + q)
    have w1924 := Wc (s 0) (s 0 + q) (by ring)
    have w1925 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1926 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 j0 j2 j3 j4 j6 k6 p2 p3 p4 p5 p6 g2 g3 g4 w1871 l1891 w1895 l1898 hs1902 hs1908 hs1914 hs1920 w1924 w1925 A1923; rcases A1923 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1923
    have l1927 := L4 (0) (s 0 + q) (by clear * - hs1926; omega) (by clear * - m0 hs1873; omega)
    have l1928 := L3 (0) (s 0 + q - 1) (by clear * - hA m3 m4 hs1902 hs1908 hs1920; omega) (by clear * - hs1926; omega)
    have A1929 := loc2t (s 7 + q)
    have w1930 := Wc (s 7) (s 7 + q) (by ring)
    have w1931 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1932 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hA m1 m4 j3 j4 p3 p4 p5 p7 g3 g4 w1895 hs1896 l1898 hs1902 hs1920 hs1926 w1931 A1929; rcases A1929 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1929
    have l1933 := L3 (1) (s 7 + q) (by clear * - hs1932; omega) (by clear * - hs1932; omega)
    have l1934 := L3 (1) (s 7 + q - 1) (by clear * - hs1932; omega) (by clear * - hs1932; omega)
    have A1935 := loc2u (s 0 - q)
    have w1936 := Wc (s 0 - q) (s 0) (by ring)
    have w1937 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1938 : s 0 - q = (s 6 - 1 * K) := by clear * - hs1920; omega
    clear A1935
    have l1939 := L6 (-1) (s 0 - q) (by clear * - hs1938; omega) (by clear * - m0 m1 m2 hs1932; omega)
    have l1940 := L5 (-1) (s 0 - q - 1) (by clear * - hs1902 hs1920; omega) (by clear * - hs1920; omega)
    have A1941 := loc2u (s 1 - q)
    have w1942 := Wc (s 1 - q) (s 1) (by ring)
    have w1943 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 w1895 hs1896 l1898 hs1902 hs1932 hs1938 w1942 A1941; rcases A1941 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1944 := L5 (0) (s 1 + q) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have l1945 := L5 (0) (s 1 + q - 1) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have A1946 := loc2t (s 4 + q)
    have w1947 := Wc (s 4) (s 4 + q) (by ring)
    have w1948 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1949 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m6 m7 hlast j0 j2 j3 j4 p1 p2 p3 p4 p0 g0 g2 g3 g4 w1871 w1872 hs1873 l1944 l1945 w1947 w1948 A1946; rcases A1946 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1946
    have l1950 := L6 (0) (s 4 + q) (by clear * - hs1949; omega) (by clear * - hs1949; omega)
    have l1951 := L6 (0) (s 4 + q - 1) (by clear * - hs1949; omega) (by clear * - hs1949; omega)
    have A1952 := loc2t (s 0 + q)
    have w1953 := Wc (s 0) (s 0 + q) (by ring)
    have w1954 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1955 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 j0 j2 j3 j4 j6 k6 p1 p2 p3 p4 p6 g2 g3 g4 w1871 w1872 hs1873 l1944 l1945 w1947 l1950 w1953 w1954 A1952; rcases A1952 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1952
    have l1956 := L2 (0) (s 0 + q) (by clear * - hs1955; omega) (by clear * - m2 hs1955; omega)
    have l1957 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1955; omega) (by clear * - hs1955; omega)
    have A1958 := loc2t (s 2 + q)
    have w1959 := Wc (s 2) (s 2 + q) (by ring)
    have w1960 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1961 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m3 m4 m7 hlast j3 j4 p3 p4 g3 g4 hs1873 w1947 hs1949 l1950 hs1955 w1959 A1958; rcases A1958 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1958
    have l1962 := L5 (0) (s 2 + q) (by clear * - hs1961; omega) (by clear * - hs1961; omega)
    have l1963 := L5 (0) (s 2 + q - 1) (by clear * - hs1961; omega) (by clear * - hs1961; omega)
    have A1964 := loc2t (s 3 + q)
    have w1965 := Wc (s 3) (s 3 + q) (by ring)
    have w1966 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1967 : s 3 + q = (s 6 + 0 * K) := by clear * - m1 m2 m3 m4 m7 hlast j1 j3 j4 p1 p3 p4 g1 g3 g4 w1871 hs1873 l1944 w1947 hs1949 l1950 w1953 hs1955 l1956 w1965 w1966 A1964; rcases A1964 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1964
    have l1968 := L6 (0) (s 3 + q) (by clear * - hs1967; omega) (by clear * - m3 hs1949; omega)
    have l1969 := L5 (0) (s 3 + q - 1) (by clear * - m1 m2 hs1873; omega) (by clear * - hs1967; omega)
    have A1970 := loc2t (s 5 + q)
    have w1971 := Wc (s 5) (s 5 + q) (by ring)
    have w1972 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 j0 j2 j3 j4 j6 k6 p2 p3 p4 p5 p6 p0 g0 g2 g3 g4 w1871 l1944 hs1949 w1953 hs1955 l1956 hs1961 w1971 w1972 A1970; rcases A1970 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1973 := L6 (0) (s 1 + q) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have l1974 := L6 (0) (s 1 + q - 1) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have A1975 := loc2t (s 3 + q)
    have w1976 := Wc (s 3) (s 3 + q) (by ring)
    have w1977 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1978 : ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j2 j3 j7 p2 p3 p7 g2 g3 g7 w1871 hs1873 l1973 w1976 w1977 A1975; rcases A1975 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1975
    have l1979 := L0 (1) (s 3 + q) (by clear * - hs1978; omega) (by clear * - hs1978; omega)
    have l1980 := L0 (1) (s 3 + q - 1) (by clear * - hs1978; omega) (by clear * - hs1978; omega)
    have A1981 := loc2t (s 0 + q)
    have w1982 := Wc (s 0) (s 0 + q) (by ring)
    have w1983 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1984 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m3 m4 m5 m7 hlast j1 j7 p1 p7 p0 g1 g7 w1871 hs1873 l1973 hs1978 w1982 w1983 A1981; rcases A1981 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1981
    have l1985 := L2 (0) (s 0 + q) (by clear * - hs1984; omega) (by clear * - hq1 hs1978; omega)
    have l1986 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1984; omega) (by clear * - hs1984; omega)
    have A1987 := loc2t (s 2 + q)
    have w1988 := Wc (s 2) (s 2 + q) (by ring)
    have w1989 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1990 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m3 m4 m5 j1 j7 p1 p3 p7 g1 g7 w1871 hs1873 l1973 w1977 hs1978 l1980 hs1984 w1988 A1987; rcases A1987 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1987
    have l1991 := L6 (0) (s 2 + q) (by clear * - hs1990; omega) (by clear * - hs1990; omega)
    have l1992 := L6 (0) (s 2 + q - 1) (by clear * - hs1990; omega) (by clear * - hs1990; omega)
    have A1993 := loc2t (s 4 + q)
    have w1994 := Wc (s 4) (s 4 + q) (by ring)
    have w1995 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m7 hlast j3 j4 p4 g3 g4 hs1873 w1977 hs1978 l1980 hs1990 w1994 A1993; rcases A1993 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1996 := L7 (0) (s 1 + q) (by clear * - hs1873; omega) (by clear * - m7 hlast hs1873; omega)
    have l1997 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs1873; omega) (by clear * - hs1873; omega)
    have A1998 := loc2t (s 4 + q)
    have w1999 := Wc (s 4) (s 4 + q) (by ring)
    have w2000 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2001 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 p4 g2 g3 w1871 hs1873 l1996 w2000 A1998; rcases A1998 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1998
    have l2002 := L0 (1) (s 4 + q) (by clear * - hs2001; omega) (by clear * - hs2001; omega)
    have l2003 := L0 (1) (s 4 + q - 1) (by clear * - hs2001; omega) (by clear * - hs2001; omega)
    have A2004 := loc2t (s 0 + q)
    have w2005 := Wc (s 0) (s 0 + q) (by ring)
    have w2006 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2007 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m1 m4 m5 m6 m7 hlast j2 j3 j4 p2 p3 p4 p0 g2 g3 g4 w1871 l1996 w1999 hs2001 l2002 w2005 w2006 A2004; rcases A2004 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2004
    have l2008 := L3 (0) (s 0 + q) (by clear * - hs2007; omega) (by clear * - hq1 hs2001; omega)
    have l2009 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2007; omega) (by clear * - hs2007; omega)
    have A2010 := loc2t (s 2 + q)
    have w2011 := Wc (s 2) (s 2 + q) (by ring)
    have w2012 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2013 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 hs1873 hs2007; omega
    clear A2010
    have l2014 := L7 (0) (s 2 + q) (by clear * - hs2013; omega) (by clear * - hs2013; omega)
    have l2015 := L7 (0) (s 2 + q - 1) (by clear * - hs2013; omega) (by clear * - hs2013; omega)
    have A2016 := loc2t (s 3 + q)
    have w2017 := Wc (s 3) (s 3 + q) (by ring)
    have w2018 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 j2 j3 p2 p3 g2 g3 w1871 hs1873 l1996 hs2007 hs2013 w2017 A2016; rcases A2016 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2019 := L7 (0) (s 1 + q) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have l2020 := L7 (0) (s 1 + q - 1) (by clear * - hs1873; omega) (by clear * - hs1873; omega)
    have A2021 := loc2t (s 4 + q)
    have w2022 := Wc (s 4) (s 4 + q) (by ring)
    have w2023 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w1871 w1872 hs1873 l2019 l2020 w2022 A2021; rcases A2021 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2024 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2025 := loc2t (s 5 + q)
  have w2026 := Wc (s 5) (s 5 + q) (by ring)
  have w2027 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs2028 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j4 j5 j6 j7 k7 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 w2026 w2027 A2025; rcases A2025 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2025
  rcases hs2028 with hs2028 | hs2028 | hs2028 | hs2028
  ·
    have l2029 := L7 (0) (s 5 + q) (by clear * - hs2028; omega) (by clear * - hs2028; omega)
    have l2030 := L7 (0) (s 5 + q - 1) (by clear * - hs2028; omega) (by clear * - hs2028; omega)
    have A2031 := loc2t (s 0 + q)
    have w2032 := Wc (s 0) (s 0 + q) (by ring)
    have w2033 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k7 p3 p4 p5 p6 p7 p0 g3 g4 g5 g6 w2027 hs2028 l2030 w2032 w2033 A2031; rcases A2031 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2034 := L0 (1) (s 5 + q) (by clear * - hs2028; omega) (by clear * - hs2028; omega)
    have l2035 := L0 (1) (s 5 + q - 1) (by clear * - hs2028; omega) (by clear * - hs2028; omega)
    have A2036 := loc2t (s 1 + q)
    have w2037 := Wc (s 1) (s 1 + q) (by ring)
    have w2038 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2039 : s 1 + q = (s 6 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 j4 j7 p1 p2 p3 p4 p5 p7 g2 g3 g4 g7 w2026 w2027 hs2028 l2034 l2035 w2037 w2038 A2036; rcases A2036 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2036
    have l2040 := L6 (0) (s 1 + q) (by clear * - hs2039; omega) (by clear * - m6 hs2039; omega)
    have l2041 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2039; omega) (by clear * - hs2039; omega)
    have A2042 := loc2t (s 6 + q)
    have w2043 := Wc (s 6) (s 6 + q) (by ring)
    have w2044 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 w2027 hs2028 l2035 w2037 hs2039 l2040 w2043 A2042; rcases A2042 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2045 := L1 (1) (s 5 + q) (by clear * - hs2028; omega) (by clear * - m1 hs2028; omega)
    have l2046 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs2028; omega) (by clear * - hs2028; omega)
    have A2047 := loc2t (s 1 + q)
    have w2048 := Wc (s 1) (s 1 + q) (by ring)
    have w2049 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 hlast j2 j3 j4 p1 p2 p3 p4 p5 g2 g3 g4 w2027 hs2028 l2046 w2048 w2049 A2047; rcases A2047 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2050 := L3 (1) (s 5 + q) (by clear * - hs2028; omega) (by clear * - hs2028; omega)
    have l2051 := L3 (1) (s 5 + q - 1) (by clear * - hs2028; omega) (by clear * - hs2028; omega)
    have A2052 := loc2t (s 1 + q)
    have w2053 := Wc (s 1) (s 1 + q) (by ring)
    have w2054 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 hlast j2 j3 j4 p2 p3 p4 g2 g3 g4 hs2028 w2053 A2052; rcases A2052 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
