import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 9

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+--+--+-, -+--+--++, -+--+-+-- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub6003 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A6004 := loc2t (s 1 + q)
  have w6005 := Wc (s 1) (s 1 + q) (by ring)
  have w6006 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs6007 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j8 p1 p2 p3 p5 p6 p8 p0 g0 g1 g2 g3 g5 g6 g8 w6005 w6006 A6004; rcases A6004 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6004
  rcases hs6007 with hs6007 | hs6007 | hs6007 | hs6007 | hs6007 | hs6007 | hs6007
  ·
    have l6008 := L2 (0) (s 1 + q) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have l6009 := L2 (0) (s 1 + q - 1) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have A6010 := loc2u (s 4 - q)
    have w6011 := Wc (s 4 - q) (s 4) (by ring)
    have w6012 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs6013 : ((s 2 + 0 * K) < s 4 - q ∧ s 4 - q < (s 3 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 p3 p4 g1 g3 g4 w6006 hs6007 l6009 w6011 w6012 A6010; rcases A6010 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6010
    have l6014 := L2 (0) (s 4 - q) (by clear * - hs6013; omega) (by clear * - hs6013; omega)
    have l6015 := L2 (0) (s 4 - q - 1) (by clear * - hs6013; omega) (by clear * - hs6013; omega)
    have A6016 := loc2t (s 6 + q)
    have w6017 := Wc (s 6) (s 6 + q) (by ring)
    have w6018 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs6019 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - m0 m3 m4 m5 m6 m7 m8 hlast j0 j5 j6 j8 p1 p5 p6 p8 p0 g0 g5 g6 g8 w6005 w6006 hs6007 l6008 l6009 w6011 hs6013 l6014 w6017 A6016; rcases A6016 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6016
    have l6020 := L6 (0) (s 6 + q) (by clear * - hs6019; omega) (by clear * - hs6019; omega)
    have l6021 := L6 (0) (s 6 + q - 1) (by clear * - hs6019; omega) (by clear * - hs6019; omega)
    have A6022 := loc2t (s 0 + q)
    have w6023 := Wc (s 0) (s 0 + q) (by ring)
    have w6024 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs6025 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m4 m5 m7 m8 hlast hs6007 hs6013 hs6019; omega
    clear A6022
    have l6026 := L2 (0) (s 0 + q) (by clear * - hs6025; omega) (by clear * - hs6025; omega)
    have l6027 := L2 (0) (s 0 + q - 1) (by clear * - hs6025; omega) (by clear * - hs6025; omega)
    have A6028 := loc2t (s 3 + q)
    have w6029 := Wc (s 3) (s 3 + q) (by ring)
    have w6030 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m7 m8 hlast j5 j6 p3 p5 p6 g5 g6 hs6007 w6011 l6014 hs6019 w6030 A6028; rcases A6028 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6031 := L4 (0) (s 1 + q) (by clear * - hs6007; omega) (by clear * - m4 hs6007; omega)
    have l6032 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs6007; omega) (by clear * - hs6007; omega)
    have A6033 := loc2u (s 4 - q)
    have w6034 := Wc (s 4 - q) (s 4) (by ring)
    have w6035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs6036 : s 4 - q = (s 1 + 0 * K) := by clear * - hs6007; omega
    clear A6033
    have l6037 := L1 (0) (s 4 - q) (by clear * - hs6007; omega) (by clear * - m1 hs6007; omega)
    have l6038 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs6007; omega) (by clear * - hs6007; omega)
    have A6039 := loc2t (s 7 + q)
    have w6040 := Wc (s 7) (s 7 + q) (by ring)
    have w6041 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs6042 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j5 j6 j7 j8 p1 p5 p6 p7 p8 p0 g0 g5 g6 g7 g8 w6005 w6006 hs6007 l6031 l6032 w6040 w6041 A6039; rcases A6039 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6039
    rcases hs6042 with hs6042 | hs6042 | hs6042
    ·
      have l6043 := L8 (0) (s 7 + q) (by clear * - hs6042; omega) (by clear * - hs6042; omega)
      have l6044 := L8 (0) (s 7 + q - 1) (by clear * - hs6042; omega) (by clear * - hs6042; omega)
      have A6045 := loc2t (s 4 + q)
      have w6046 := Wc (s 4) (s 4 + q) (by ring)
      have w6047 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m4 m5 m6 j0 j2 j5 j6 p1 p2 p4 p5 p6 p7 p0 g0 g2 g5 g6 w6006 hs6007 l6032 w6041 hs6042 l6044 w6046 w6047 A6045; rcases A6045 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l6048 := L1 (1) (s 7 + q) (by clear * - hs6042; omega) (by clear * - m1 hs6042; omega)
      have l6049 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs6042; omega) (by clear * - hs6042; omega)
      have A6050 := loc2t (s 4 + q)
      have w6051 := Wc (s 4) (s 4 + q) (by ring)
      have w6052 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs6053 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j5 j6 j8 p1 p4 p5 p6 p7 p8 p0 g0 g5 g6 g8 w6006 hs6007 l6032 w6041 hs6042 l6049 w6051 w6052 A6050; rcases A6050 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6050
      have l6054 := L8 (0) (s 4 + q) (by clear * - hs6053; omega) (by clear * - hs6053; omega)
      have l6055 := L8 (0) (s 4 + q - 1) (by clear * - hs6053; omega) (by clear * - hs6053; omega)
      have A6056 := loc2u (s 1 - q)
      have w6057 := Wc (s 1 - q) (s 1) (by ring)
      have w6058 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs6059 : s 1 - q = (s 7 - 1 * K) := by clear * - hs6042; omega
      clear A6056
      have l6060 := L7 (-1) (s 1 - q) (by clear * - hs6042; omega) (by clear * - m7 hs6042; omega)
      have l6061 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs6042; omega) (by clear * - hs6042; omega)
      have A6062 := loc2u (s 7 - q)
      have w6063 := Wc (s 7 - q) (s 7) (by ring)
      have w6064 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
      exfalso; (clear * - hq1 m0 m7 j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w6040 hs6042 l6048 w6051 w6052 hs6053 l6054 l6055 w6063 w6064 A6062; rcases A6062 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l6065 := L2 (1) (s 7 + q) (by clear * - hs6042; omega) (by clear * - hs6042; omega)
      have l6066 := L2 (1) (s 7 + q - 1) (by clear * - hs6042; omega) (by clear * - hs6042; omega)
      have A6067 := loc2t (s 4 + q)
      have w6068 := Wc (s 4) (s 4 + q) (by ring)
      have w6069 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs6070 : s 4 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m7 m8 hlast j3 j5 j6 j8 p1 p3 p4 p5 p6 p7 p8 g3 g5 g6 g8 w6006 hs6007 l6032 w6041 hs6042 l6066 w6068 w6069 A6067; rcases A6067 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A6067
      have l6071 := L7 (0) (s 4 + q) (by clear * - hs6070; omega) (by clear * - m7 hs6070; omega)
      have l6072 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs6070; omega) (by clear * - hs6070; omega)
      have A6073 := loc2u (s 1 - q)
      have w6074 := Wc (s 1 - q) (s 1) (by ring)
      have w6075 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m4 m7 m8 hlast j0 j2 j3 j4 j8 p1 p2 p3 p4 p7 p8 p0 g0 g2 g3 g4 g8 w6040 w6041 hs6042 l6065 l6066 w6069 hs6070 l6072 w6074 w6075 A6073; rcases A6073 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6076 := L4 (0) (s 1 + q) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have l6077 := L4 (0) (s 1 + q - 1) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have A6078 := loc2t (s 7 + q)
    have w6079 := Wc (s 7) (s 7 + q) (by ring)
    have w6080 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j1 j4 j5 j6 j8 p1 p4 p5 p6 p7 p8 p0 g0 g1 g4 g5 g6 g8 w6006 hs6007 l6077 w6079 w6080 A6078; rcases A6078 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6081 := L5 (0) (s 1 + q) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have l6082 := L5 (0) (s 1 + q - 1) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have A6083 := loc2t (s 4 + q)
    have w6084 := Wc (s 4) (s 4 + q) (by ring)
    have w6085 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs6086 : s 4 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 j3 j5 j8 p1 p2 p3 p4 p5 p8 g1 g2 g3 g5 g8 w6005 hs6007 l6081 w6084 w6085 A6083; rcases A6083 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6083
    have l6087 := L7 (0) (s 4 + q) (by clear * - hs6086; omega) (by clear * - m7 hs6086; omega)
    have l6088 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs6086; omega) (by clear * - hs6086; omega)
    have A6089 := loc2t (s 7 + q)
    have w6090 := Wc (s 7) (s 7 + q) (by ring)
    have w6091 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs6092 : s 7 + q = (s 1 + 1 * K) := by clear * - hq1 m0 m3 m4 m6 m7 m8 hlast j0 j2 j6 j8 p1 p2 p4 p6 p7 p8 p0 g0 g2 g6 g8 w6006 hs6007 l6082 w6085 hs6086 l6088 w6090 w6091 A6089; rcases A6089 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6089
    have l6093 := L1 (1) (s 7 + q) (by clear * - hs6092; omega) (by clear * - m1 hs6092; omega)
    have l6094 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs6092; omega) (by clear * - hs6092; omega)
    have A6095 := loc2u (s 1 - q)
    have w6096 := Wc (s 1 - q) (s 1) (by ring)
    have w6097 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs6098 : s 1 - q = (s 7 - 1 * K) := by clear * - hs6092; omega
    clear A6095
    have l6099 := L7 (-1) (s 1 - q) (by clear * - hs6098; omega) (by clear * - m7 hs6092; omega)
    have l6100 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs6098; omega) (by clear * - hs6092; omega)
    have A6101 := loc2u (s 4 - q)
    have w6102 := Wc (s 4 - q) (s 4) (by ring)
    have w6103 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - m0 m4 m6 m7 m8 hlast j1 j2 j3 j5 j8 p1 p2 p3 p4 p5 p8 g1 g2 g3 g5 g8 w6005 hs6007 l6081 hs6086 hs6092 w6102 w6103 A6101; rcases A6101 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6104 := L6 (0) (s 1 + q) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have l6105 := L6 (0) (s 1 + q - 1) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have A6106 := loc2t (s 4 + q)
    have w6107 := Wc (s 4) (s 4 + q) (by ring)
    have w6108 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j2 j3 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 g7 w6005 w6006 hs6007 l6104 l6105 w6107 w6108 A6106; rcases A6106 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6109 := L7 (0) (s 1 + q) (by clear * - hs6007; omega) (by clear * - m7 hs6007; omega)
    have l6110 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs6007; omega) (by clear * - hs6007; omega)
    have A6111 := loc2t (s 4 + q)
    have w6112 := Wc (s 4) (s 4 + q) (by ring)
    have w6113 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs6114 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j5 j6 p1 p2 p3 p4 p5 p6 g2 g3 g5 g6 w6005 w6006 hs6007 l6109 l6110 w6112 w6113 A6111; rcases A6111 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6111
    have l6115 := L8 (0) (s 4 + q) (by clear * - hs6114; omega) (by clear * - hs6114; omega)
    have l6116 := L8 (0) (s 4 + q - 1) (by clear * - hs6114; omega) (by clear * - hs6114; omega)
    have A6117 := loc2t (s 7 + q)
    have w6118 := Wc (s 7) (s 7 + q) (by ring)
    have w6119 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j5 j6 j8 p5 p6 p7 p8 g5 g6 g8 hs6007 w6112 hs6114 l6115 w6118 w6119 A6117; rcases A6117 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6120 := L8 (0) (s 1 + q) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have l6121 := L8 (0) (s 1 + q - 1) (by clear * - hs6007; omega) (by clear * - hs6007; omega)
    have A6122 := loc2t (s 4 + q)
    have w6123 := Wc (s 4) (s 4 + q) (by ring)
    have w6124 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs6125 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 p4 g2 g3 w6005 hs6007 l6120 w6124 A6122; rcases A6122 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6122
    have l6126 := L0 (1) (s 4 + q) (by clear * - hs6125; omega) (by clear * - hs6125; omega)
    have l6127 := L0 (1) (s 4 + q - 1) (by clear * - hs6125; omega) (by clear * - hs6125; omega)
    have A6128 := loc2t (s 5 + q)
    have w6129 := Wc (s 5) (s 5 + q) (by ring)
    have w6130 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6131 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 m7 hs6007 hs6125; omega
    clear A6128
    have l6132 := L0 (1) (s 5 + q) (by clear * - hs6131; omega) (by clear * - hs6131; omega)
    have l6133 := L0 (1) (s 5 + q - 1) (by clear * - hs6131; omega) (by clear * - hs6131; omega)
    have A6134 := loc2t (s 6 + q)
    have w6135 := Wc (s 6) (s 6 + q) (by ring)
    have w6136 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 j5 j6 p5 p6 g5 g6 hs6007 w6123 hs6125 l6126 w6135 A6134; rcases A6134 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub6153 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs6141 : s 0 + q = (s 2 + 0 * K))
    (hs6150 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6139 := Wc (s 0) (s 0 + q) (by ring)
  have w6140 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6144 := L2 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - m2 hs6141; omega)
  have l6145 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6141; omega) (by clear * - hs6141; omega)
  have w6148 := Wc (s 2 - q) (s 2) (by ring)
  have w6149 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l6151 := L0 (0) (s 2 - q) (by clear * - hs6141; omega) (by clear * - m0 hs6141; omega)
  have l6152 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs6141; omega) (by clear * - hs6141; omega)
  have A6154 := loc2t (s 7 + q)
  have w6155 := Wc (s 7) (s 7 + q) (by ring)
  have w6156 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs6157 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j7 j8 p8 p0 g7 g8 w6140 hs6141 l6145 w6156 A6154; rcases A6154 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6154
  rcases hs6157 with hs6157 | hs6157
  ·
    have l6158 := L0 (1) (s 7 + q) (by clear * - hs6157; omega) (by clear * - hs6157; omega)
    have l6159 := L0 (1) (s 7 + q - 1) (by clear * - hs6157; omega) (by clear * - hs6157; omega)
    have A6160 := loc2t (s 4 + q)
    have w6161 := Wc (s 4) (s 4 + q) (by ring)
    have w6162 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs6163 : s 4 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 j3 j5 j6 j7 p3 p4 p5 p6 p7 g3 g5 g6 g7 w6139 hs6141 l6144 w6156 hs6157 l6159 w6161 w6162 A6160; rcases A6160 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6160
    have l6164 := L7 (0) (s 4 + q) (by clear * - hs6163; omega) (by clear * - m7 hs6163; omega)
    have l6165 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs6163; omega) (by clear * - hs6163; omega)
    have A6166 := loc2t (s 1 + q)
    have w6167 := Wc (s 1) (s 1 + q) (by ring)
    have w6168 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6169 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m7 m8 hlast j2 j3 j5 j6 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w6156 hs6157 l6159 w6162 hs6163 l6165 w6167 w6168 A6166; rcases A6166 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6166
    have l6170 := L5 (0) (s 1 + q) (by clear * - hs6169; omega) (by clear * - hs6169; omega)
    have l6171 := L5 (0) (s 1 + q - 1) (by clear * - hs6169; omega) (by clear * - hs6169; omega)
    have A6172 := loc2t (s 6 + q)
    have w6173 := Wc (s 6) (s 6 + q) (by ring)
    have w6174 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs6175 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hA m2 m3 m6 hs6141 hs6157 hs6163 hs6169; omega
    clear A6172
    have l6176 := L0 (1) (s 6 + q) (by clear * - hs6175; omega) (by clear * - hs6175; omega)
    have l6177 := L0 (1) (s 6 + q - 1) (by clear * - hs6175; omega) (by clear * - hs6175; omega)
    have A6178 := loc2u (s 0 - q)
    have w6179 := Wc (s 0 - q) (s 0) (by ring)
    have w6180 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs6181 : s 0 - q = (s 5 - 1 * K) := by clear * - m1 m2 m3 j1 j5 j8 p1 p5 p8 p0 g1 g5 g8 hs6141 hs6157 w6161 hs6163 l6164 w6167 l6170 w6179 w6180 A6178; rcases A6178 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6178
    have l6182 := L5 (-1) (s 0 - q) (by clear * - hs6181; omega) (by clear * - hs6175; omega)
    have l6183 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs6181; omega) (by clear * - hs6181; omega)
    have A6184 := loc2t (s 5 + q)
    have w6185 := Wc (s 5) (s 5 + q) (by ring)
    have w6186 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6187 : s 5 + q = (s 0 + 1 * K) := by clear * - hs6181; omega
    clear A6184
    have l6188 := L0 (1) (s 5 + q) (by clear * - hs6181; omega) (by clear * - m6 hs6157 hs6169; omega)
    have l6189 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs6181; omega) (by clear * - hs6181; omega)
    have A6190 := loc2u (s 3 - q)
    have w6191 := Wc (s 3 - q) (s 3) (by ring)
    have w6192 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs6193 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 hs6141 hs6169; omega
    clear A6190
    have l6194 := L0 (0) (s 3 - q) (by clear * - hs6193; omega) (by clear * - hs6193; omega)
    have l6195 := L0 (0) (s 3 - q - 1) (by clear * - hs6193; omega) (by clear * - hs6193; omega)
    have A6196 := loc2u (s 4 - q)
    have w6197 := Wc (s 4 - q) (s 4) (by ring)
    have w6198 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - hA m1 m6 m7 j1 j3 j5 p1 p3 p4 p5 g1 g3 g5 w6139 hs6141 l6144 hs6157 w6161 hs6163 l6164 w6167 hs6169 l6170 w6197 w6198 A6196; rcases A6196 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6199 := L1 (1) (s 7 + q) (by clear * - hs6157; omega) (by clear * - m1 hs6157; omega)
    have l6200 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs6157; omega) (by clear * - hs6157; omega)
    have A6201 := loc2t (s 4 + q)
    have w6202 := Wc (s 4) (s 4 + q) (by ring)
    have w6203 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs6204 : s 4 + q = (s 7 + 0 * K) := by clear * - hA m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w6139 hs6141 l6144 w6155 w6156 hs6157 l6199 l6200 w6202 w6203 A6201; rcases A6201 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6201
    have l6205 := L7 (0) (s 4 + q) (by clear * - hs6204; omega) (by clear * - m7 hs6204; omega)
    have l6206 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs6204; omega) (by clear * - hs6204; omega)
    have A6207 := loc2t (s 1 + q)
    have w6208 := Wc (s 1) (s 1 + q) (by ring)
    have w6209 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6210 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hA m2 m3 m4 m7 m8 hlast j5 j6 j7 j8 p1 p5 p6 p7 p8 p0 g5 g6 g7 g8 w6140 hs6141 l6145 w6156 hs6157 l6200 hs6204 w6208 w6209 A6207; rcases A6207 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6207
    have l6211 := L5 (0) (s 1 + q) (by clear * - hs6210; omega) (by clear * - hs6210; omega)
    have l6212 := L5 (0) (s 1 + q - 1) (by clear * - hs6210; omega) (by clear * - hs6210; omega)
    have A6213 := loc2t (s 6 + q)
    have w6214 := Wc (s 6) (s 6 + q) (by ring)
    have w6215 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs6216 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hA m2 m3 m6 hs6141 hs6157 hs6204 hs6210; omega
    clear A6213
    have l6217 := L0 (1) (s 6 + q) (by clear * - hs6216; omega) (by clear * - hs6216; omega)
    have l6218 := L0 (1) (s 6 + q - 1) (by clear * - hs6216; omega) (by clear * - hs6216; omega)
    have A6219 := loc2t (s 8 + q)
    have w6220 := Wc (s 8) (s 8 + q) (by ring)
    have w6221 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs6222 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m7 m8 hlast hs6141 hs6157; omega
    clear A6219
    have l6223 := L1 (1) (s 8 + q) (by clear * - hs6222; omega) (by clear * - hs6222; omega)
    have l6224 := L1 (1) (s 8 + q - 1) (by clear * - hs6222; omega) (by clear * - hs6222; omega)
    have A6225 := loc2u (s 0 - q)
    have w6226 := Wc (s 0 - q) (s 0) (by ring)
    have w6227 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs6228 : s 0 - q = (s 5 - 1 * K) := by clear * - m6 m7 m8 hlast j7 j8 p8 p0 g7 g8 w6139 hs6141 l6144 w6156 l6200 w6202 hs6204 l6205 hs6210 hs6216 w6226 w6227 A6225; rcases A6225 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6225
    have l6229 := L5 (-1) (s 0 - q) (by clear * - hs6228; omega) (by clear * - hs6216; omega)
    have l6230 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs6228; omega) (by clear * - hs6228; omega)
    have A6231 := loc2t (s 5 + q)
    have w6232 := Wc (s 5) (s 5 + q) (by ring)
    have w6233 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6234 : s 5 + q = (s 0 + 1 * K) := by clear * - hs6228; omega
    clear A6231
    have l6235 := L0 (1) (s 5 + q) (by clear * - hs6234; omega) (by clear * - m6 hs6157 hs6210; omega)
    have l6236 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs6228; omega) (by clear * - hs6228; omega)
    have A6237 := loc2u (s 1 - q)
    have w6238 := Wc (s 1 - q) (s 1) (by ring)
    have w6239 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs6240 : s 1 - q = (s 7 - 1 * K) := by clear * - hs6157; omega
    clear A6237
    have l6241 := L7 (-1) (s 1 - q) (by clear * - hs6157; omega) (by clear * - hs6222; omega)
    have l6242 := L6 (-1) (s 1 - q - 1) (by clear * - hs6216; omega) (by clear * - hs6240; omega)
    have A6243 := loc2u (s 3 - q)
    have w6244 := Wc (s 3 - q) (s 3) (by ring)
    have w6245 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs6246 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 hs6141 hs6210; omega
    clear A6243
    have l6247 := L0 (0) (s 3 - q) (by clear * - hs6246; omega) (by clear * - hs6246; omega)
    have l6248 := L0 (0) (s 3 - q - 1) (by clear * - hs6246; omega) (by clear * - hs6246; omega)
    have A6249 := loc2u (s 4 - q)
    have w6250 := Wc (s 4 - q) (s 4) (by ring)
    have w6251 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m6 j5 j6 p5 p6 p7 g5 g6 w6156 hs6157 l6200 hs6210 hs6222 hs6228 hs6246 w6250 A6249; rcases A6249 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub6146 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs6141 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w6139 := Wc (s 0) (s 0 + q) (by ring)
  have w6140 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l6144 := L2 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - m2 hs6141; omega)
  have l6145 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6141; omega) (by clear * - hs6141; omega)
  have A6147 := loc2u (s 2 - q)
  have w6148 := Wc (s 2 - q) (s 2) (by ring)
  have w6149 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs6150 : s 2 - q = (s 0 + 0 * K) := by clear * - hs6141; omega
  clear A6147
  have l6151 := L0 (0) (s 2 - q) (by clear * - hs6141; omega) (by clear * - m0 hs6141; omega)
  have l6152 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs6141; omega) (by clear * - hs6141; omega)
  exact sub6153 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6141 hs6150

theorem sub6137 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A6138 := loc2t (s 0 + q)
  have w6139 := Wc (s 0) (s 0 + q) (by ring)
  have w6140 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs6141 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j4 j5 j6 j7 j8 k5 k6 p1 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6139 w6140 A6138; rcases A6138 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6138
  rcases hs6141 with hs6141 | hs6141 | hs6141 | hs6141 | hs6141 | hs6141 | hs6141 | hs6141
  ·
    have l6142 := L0 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have l6143 := L0 (0) (s 0 + q - 1) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6140 l6143; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6140 l6143; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6140 l6143; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6140 l6143; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6140 l6143; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6140 l6143; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w6140 l6143; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6140 l6143; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6140 l6143; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T22
  ·
    have l6144 := L2 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - m2 hs6141; omega)
    have l6145 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs6141; omega) (by clear * - hs6141; omega)
    exact sub6146 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs6141
  ·
    have l6252 := L2 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have l6253 := L2 (0) (s 0 + q - 1) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6139 w6140 l6252 l6253; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w6139 w6140 l6252 l6253; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6139 w6140 l6252 l6253; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6139 w6140 l6252 l6253; omega
    have e4 : v 4 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w6139 w6140 l6252 l6253; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6139 w6140 l6252 l6253; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w6139 w6140 l6252 l6253; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w6139 w6140 l6252 l6253; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k3 k5 k6 p3 p4 p5 p6 p7 p8 p0 g4 g7 g8 w6139 w6140 l6252 l6253; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T22
  ·
    have l6254 := L3 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - m3 hs6141; omega)
    have l6255 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs6141; omega) (by clear * - hs6141; omega)
    have A6256 := loc2t (s 7 + q)
    have w6257 := Wc (s 7) (s 7 + q) (by ring)
    have w6258 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs6259 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j7 j8 p2 p8 p0 g2 g7 g8 w6140 hs6141 l6255 w6257 w6258 A6256; rcases A6256 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6256
    have l6260 := L0 (1) (s 7 + q) (by clear * - hs6259; omega) (by clear * - hs6259; omega)
    have l6261 := L0 (1) (s 7 + q - 1) (by clear * - hs6259; omega) (by clear * - hs6259; omega)
    have A6262 := loc2u (s 1 - q)
    have w6263 := Wc (s 1 - q) (s 1) (by ring)
    have w6264 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs6265 : s 1 - q = (s 8 - 1 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j7 j8 p1 p2 p8 p0 g2 g7 g8 w6140 l6255 w6258 hs6259 l6261 w6263 w6264 A6262; rcases A6262 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6262
    have l6266 := L8 (-1) (s 1 - q) (by clear * - hs6265; omega) (by clear * - m1 m2 hs6141; omega)
    have l6267 := L7 (-1) (s 1 - q - 1) (by clear * - hs6259; omega) (by clear * - hs6265; omega)
    have A6268 := loc2t (s 1 + q)
    have w6269 := Wc (s 1) (s 1 + q) (by ring)
    have w6270 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs6271 : s 1 + q = (s 4 + 0 * K) := by clear * - hq1 m1 m2 m3 m8 hlast j2 j5 j7 j8 p1 p2 p5 p7 p8 p0 g2 g5 g7 g8 w6140 l6255 w6258 hs6259 l6261 hs6265 w6269 w6270 A6268; rcases A6268 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6268
    have l6272 := L4 (0) (s 1 + q) (by clear * - hs6271; omega) (by clear * - m4 hs6271; omega)
    have l6273 := L3 (0) (s 1 + q - 1) (by clear * - hs6141 hs6259; omega) (by clear * - hs6271; omega)
    have A6274 := loc2t (s 4 + q)
    have w6275 := Wc (s 4) (s 4 + q) (by ring)
    have w6276 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m4 m5 m6 m8 hlast j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w6258 hs6259 l6261 w6263 hs6265 l6266 hs6271 w6275 w6276 A6274; rcases A6274 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6277 := L4 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have l6278 := L4 (0) (s 0 + q - 1) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w6139 w6140 l6277 l6278; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6139 w6140 l6277 l6278; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w6139 w6140 l6277 l6278; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w6139 w6140 l6277 l6278; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k3 p1 p2 p3 p4 g1 g4 w6139 w6140 l6277 l6278; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w6139 w6140 l6277 l6278; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w6139 w6140 l6277 l6278; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w6139 w6140 l6277 l6278; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w6139 w6140 l6277 l6278; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T22
  ·
    have l6279 := L5 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - m5 hs6141; omega)
    have l6280 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs6141; omega) (by clear * - hs6141; omega)
    have A6281 := loc2u (s 0 - q)
    have w6282 := Wc (s 0 - q) (s 0) (by ring)
    have w6283 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs6284 : ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w6139 hs6141 l6279 w6283 A6281; rcases A6281 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6281
    have l6285 := L8 (-1) (s 0 - q) (by clear * - hs6284; omega) (by clear * - hs6284; omega)
    have l6286 := L8 (-1) (s 0 - q - 1) (by clear * - hs6284; omega) (by clear * - hs6284; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6282 l6285; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6282 l6285; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6282 l6285; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6282 l6285; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6282 l6285; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6282 l6285; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w6282 l6285; omega
    have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w6139 l6279 w6282 l6285; omega
    have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w6139 l6279 w6282 l6285; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T22
  ·
    have l6287 := L6 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - m6 hs6141; omega)
    have l6288 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs6141; omega) (by clear * - hs6141; omega)
    have A6289 := loc2t (s 5 + q)
    have w6290 := Wc (s 5) (s 5 + q) (by ring)
    have w6291 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6292 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j5 j7 j8 p7 p8 p0 g5 g7 g8 w6140 hs6141 l6288 w6291 A6289; rcases A6289 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6289
    have l6293 := L8 (0) (s 5 + q) (by clear * - hs6292; omega) (by clear * - hs6292; omega)
    have l6294 := L8 (0) (s 5 + q - 1) (by clear * - hs6292; omega) (by clear * - hs6292; omega)
    have A6295 := loc2t (s 6 + q)
    have w6296 := Wc (s 6) (s 6 + q) (by ring)
    have w6297 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p7 p8 g7 g8 hs6141 hs6292 w6296 A6295; rcases A6295 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6298 := L8 (0) (s 0 + q) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have l6299 := L8 (0) (s 0 + q - 1) (by clear * - hs6141; omega) (by clear * - hs6141; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w6139 l6298; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6139 l6298; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w6139 l6298; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w6139 l6298; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6139 l6298; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w6139 l6298; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w6139 l6298; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6139 l6298; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g4 g7 g8 w6139 l6298; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T22
theorem sub6300 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A6301 := loc2t (s 1 + q)
  have w6302 := Wc (s 1) (s 1 + q) (by ring)
  have w6303 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs6304 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j7 j8 p1 p2 p3 p5 p7 p8 p0 g0 g1 g2 g3 g5 g7 g8 w6302 w6303 A6301; rcases A6301 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A6301
  rcases hs6304 with hs6304 | hs6304 | hs6304 | hs6304 | hs6304 | hs6304
  ·
    have l6305 := L2 (0) (s 1 + q) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have l6306 := L2 (0) (s 1 + q - 1) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have A6307 := loc2t (s 6 + q)
    have w6308 := Wc (s 6) (s 6 + q) (by ring)
    have w6309 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs6310 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j2 j6 j7 j8 k2 p1 p2 p7 p8 p0 g0 g6 g7 g8 w6303 hs6304 l6306 w6308 w6309 A6307; rcases A6307 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6307
    have l6311 := L7 (0) (s 6 + q) (by clear * - hs6310; omega) (by clear * - hs6310; omega)
    have l6312 := L7 (0) (s 6 + q - 1) (by clear * - hs6310; omega) (by clear * - hs6310; omega)
    have A6313 := loc2t (s 3 + q)
    have w6314 := Wc (s 3) (s 3 + q) (by ring)
    have w6315 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m6 m8 hlast j0 j8 p1 p3 p8 p0 g0 g8 w6303 hs6304 l6306 w6308 hs6310 l6311 w6315 A6313; rcases A6313 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6316 := L4 (0) (s 1 + q) (by clear * - hs6304; omega) (by clear * - m4 hs6304; omega)
    have l6317 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs6304; omega) (by clear * - hs6304; omega)
    have A6318 := loc2u (s 4 - q)
    have w6319 := Wc (s 4 - q) (s 4) (by ring)
    have w6320 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs6321 : s 4 - q = (s 1 + 0 * K) := by clear * - hs6304; omega
    clear A6318
    have l6322 := L1 (0) (s 4 - q) (by clear * - hs6304; omega) (by clear * - m1 hs6304; omega)
    have l6323 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs6304; omega) (by clear * - hs6304; omega)
    have A6324 := loc2u (s 6 - q)
    have w6325 := Wc (s 6 - q) (s 6) (by ring)
    have w6326 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    have hs6327 : ((s 1 + 0 * K) < s 6 - q ∧ s 6 - q < (s 2 + 0 * K)) ∨ ((s 4 + 0 * K) < s 6 - q ∧ s 6 - q < (s 5 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j3 j5 j6 j7 j8 k3 k5 p1 p3 p5 p6 p7 p8 p0 g0 g6 g7 g8 w6303 hs6304 l6317 w6325 w6326 A6324; rcases A6324 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6324
    rcases hs6327 with hs6327 | hs6327
    ·
      have l6328 := L1 (0) (s 6 - q) (by clear * - hs6327; omega) (by clear * - hs6327; omega)
      have l6329 := L1 (0) (s 6 - q - 1) (by clear * - hs6327; omega) (by clear * - hs6327; omega)
      have A6330 := loc2t (s 4 + q)
      have w6331 := Wc (s 4) (s 4 + q) (by ring)
      have w6332 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - hq1 m0 m2 m3 m6 m7 m8 hlast j2 j3 j5 j7 j8 p1 p2 p3 p4 p5 p6 p7 p8 g2 g3 g5 g7 g8 w6303 hs6304 l6317 w6326 hs6327 l6329 w6331 w6332 A6330; rcases A6330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l6333 := L4 (0) (s 6 - q) (by clear * - hs6327; omega) (by clear * - hs6327; omega)
      have l6334 := L4 (0) (s 6 - q - 1) (by clear * - hs6327; omega) (by clear * - hs6327; omega)
      have A6335 := loc2t (s 3 + q)
      have w6336 := Wc (s 3) (s 3 + q) (by ring)
      have w6337 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m6 m7 m8 hlast j0 j4 j5 j7 j8 k5 p1 p4 p5 p7 p8 p0 g4 g7 g8 w6303 hs6304 l6317 w6325 hs6327 l6333 w6336 A6335; rcases A6335 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6338 := L4 (0) (s 1 + q) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have l6339 := L4 (0) (s 1 + q - 1) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have A6340 := loc2t (s 6 + q)
    have w6341 := Wc (s 6) (s 6 + q) (by ring)
    have w6342 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j2 j3 j5 j7 j8 p1 p2 p3 p5 p6 p7 p8 p0 g0 g2 g3 g5 g7 g8 w6302 w6303 hs6304 l6338 l6339 w6341 w6342 A6340; rcases A6340 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6343 := L5 (0) (s 1 + q) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have l6344 := L5 (0) (s 1 + q - 1) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have A6345 := loc2t (s 4 + q)
    have w6346 := Wc (s 4) (s 4 + q) (by ring)
    have w6347 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m6 m7 m8 hlast j1 j2 j3 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 g1 g2 g3 g5 g7 g8 w6302 hs6304 l6343 w6346 w6347 A6345; rcases A6345 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6348 := L6 (0) (s 1 + q) (by clear * - hs6304; omega) (by clear * - m6 hs6304; omega)
    have l6349 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs6304; omega) (by clear * - hs6304; omega)
    have A6350 := loc2t (s 6 + q)
    have w6351 := Wc (s 6) (s 6 + q) (by ring)
    have w6352 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j7 j8 p1 p6 p7 p8 p0 g0 g7 g8 w6303 hs6304 l6349 w6351 w6352 A6350; rcases A6350 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l6353 := L8 (0) (s 1 + q) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have l6354 := L8 (0) (s 1 + q - 1) (by clear * - hs6304; omega) (by clear * - hs6304; omega)
    have A6355 := loc2t (s 4 + q)
    have w6356 := Wc (s 4) (s 4 + q) (by ring)
    have w6357 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs6358 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 p4 g2 g3 w6302 hs6304 l6353 w6357 A6355; rcases A6355 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A6355
    have l6359 := L0 (1) (s 4 + q) (by clear * - hs6358; omega) (by clear * - hs6358; omega)
    have l6360 := L0 (1) (s 4 + q - 1) (by clear * - hs6358; omega) (by clear * - hs6358; omega)
    have A6361 := loc2t (s 5 + q)
    have w6362 := Wc (s 5) (s 5 + q) (by ring)
    have w6363 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs6364 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 m7 hs6304 hs6358; omega
    clear A6361
    have l6365 := L0 (1) (s 5 + q) (by clear * - hs6364; omega) (by clear * - hs6364; omega)
    have l6366 := L0 (1) (s 5 + q - 1) (by clear * - hs6364; omega) (by clear * - hs6364; omega)
    have A6367 := loc2t (s 6 + q)
    have w6368 := Wc (s 6) (s 6 + q) (by ring)
    have w6369 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j7 j8 p7 p8 p0 g0 g7 g8 hs6304 w6368 A6367; rcases A6367 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
