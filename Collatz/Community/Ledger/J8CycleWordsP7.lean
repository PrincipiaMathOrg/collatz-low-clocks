import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 7

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+++-+, -+-++++-, -+-+++++, -++-----, -++----+, -++---+-, -++---++, -++--+--, -++--+-+, -++--++-, -++--+++, -++-+---, -++-+--+, -++-+-+-, -++-+-++, -++-++--, -++-++-+, -++-+++- of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

set_option maxHeartbeats 4000000

theorem sub4083 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4084 := loc2t (s 0 + q)
  have w4085 := Wc (s 0) (s 0 + q) (by ring)
  have w4086 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4087 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g7 w4085 w4086 A4084; rcases A4084 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4084
  rcases hs4087 with hs4087 | hs4087
  ·
    have l4088 := L2 (0) (s 0 + q) (by clear * - hs4087; omega) (by clear * - m2 hs4087; omega)
    have l4089 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs4087; omega) (by clear * - hs4087; omega)
    have A4090 := loc2t (s 2 + q)
    have w4091 := Wc (s 2) (s 2 + q) (by ring)
    have w4092 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4093 : s 2 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m2 m3 m4 m5 j0 j3 j4 j5 j6 j7 k6 p2 p3 p4 p5 p6 p7 p0 g3 g4 g5 g7 w4085 w4086 hs4087 l4088 l4089 w4091 w4092 A4090; rcases A4090 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4090
    have l4094 := L6 (0) (s 2 + q) (by clear * - hs4093; omega) (by clear * - m6 hs4093; omega)
    have l4095 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs4093; omega) (by clear * - hs4093; omega)
    have A4096 := loc2t (s 1 + q)
    have w4097 := Wc (s 1) (s 1 + q) (by ring)
    have w4098 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4099 : s 1 + q = (s 4 + 0 * K) := by clear * - hq2 m0 m1 m2 m3 m4 m6 m7 hlast j3 j4 j5 p1 p2 p3 p4 p5 g3 g4 g5 w4085 l4088 w4092 hs4093 l4095 w4097 w4098 A4096; rcases A4096 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4096
    have l4100 := L4 (0) (s 1 + q) (by clear * - hs4099; omega) (by clear * - m4 hs4099; omega)
    have l4101 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs4099; omega) (by clear * - hs4099; omega)
    have A4102 := loc2t (s 4 + q)
    have w4103 := Wc (s 4) (s 4 + q) (by ring)
    have w4104 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j4 j5 k2 p1 p2 p3 p4 p5 p0 g3 g4 g5 w4086 hs4087 l4089 w4091 w4092 hs4093 l4094 l4095 w4098 hs4099 l4101 w4103 A4102; rcases A4102 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4105 := L6 (0) (s 0 + q) (by clear * - hs4087; omega) (by clear * - m6 hs4087; omega)
    have l4106 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4087; omega) (by clear * - hs4087; omega)
    have A4107 := loc2t (s 2 + q)
    have w4108 := Wc (s 2) (s 2 + q) (by ring)
    have w4109 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4110 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j3 j4 j5 p3 p4 p5 p0 g3 g4 g5 w4086 hs4087 l4106 w4108 A4107; rcases A4107 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4107
    have l4111 := L6 (0) (s 2 + q) (by clear * - hs4110; omega) (by clear * - hs4110; omega)
    have l4112 := L6 (0) (s 2 + q - 1) (by clear * - hs4110; omega) (by clear * - hs4110; omega)
    have A4113 := loc2t (s 1 + q)
    have w4114 := Wc (s 1) (s 1 + q) (by ring)
    have w4115 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4116 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs4087 hs4110; omega
    clear A4113
    have l4117 := L6 (0) (s 1 + q) (by clear * - hs4116; omega) (by clear * - hs4116; omega)
    have l4118 := L6 (0) (s 1 + q - 1) (by clear * - hs4116; omega) (by clear * - hs4116; omega)
    have A4119 := loc2t (s 3 + q)
    have w4120 := Wc (s 3) (s 3 + q) (by ring)
    have w4121 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4122 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m2 m3 m4 m5 j4 j5 p4 p5 p0 g4 g5 w4086 hs4087 l4106 hs4110 hs4116 w4120 A4119; rcases A4119 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4119
    have l4123 := L6 (0) (s 3 + q) (by clear * - hs4122; omega) (by clear * - hs4122; omega)
    have l4124 := L6 (0) (s 3 + q - 1) (by clear * - hs4122; omega) (by clear * - hs4122; omega)
    have A4125 := loc2t (s 4 + q)
    have w4126 := Wc (s 4) (s 4 + q) (by ring)
    have w4127 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4128 : s 4 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m7 hlast j1 j3 j4 j5 p1 p2 p3 p4 p5 p0 g1 g3 g4 g5 w4086 hs4087 l4106 w4108 w4109 l4111 l4112 hs4116 w4126 w4127 A4125; rcases A4125 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4125
    have l4129 := L7 (0) (s 4 + q) (by clear * - hs4128; omega) (by clear * - hq1 m4 m5 hs4087; omega)
    have l4130 := L6 (0) (s 4 + q - 1) (by clear * - m1 m2 m3 hs4116; omega) (by clear * - hs4128; omega)
    have A4131 := loc2t (s 5 + q)
    have w4132 := Wc (s 5) (s 5 + q) (by ring)
    have w4133 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4134 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 m5 hs4087 hs4128; omega
    clear A4131
    have l4135 := L7 (0) (s 5 + q) (by clear * - hs4134; omega) (by clear * - hs4134; omega)
    have l4136 := L7 (0) (s 5 + q - 1) (by clear * - hs4134; omega) (by clear * - hs4134; omega)
    have A4137 := loc2t (s 6 + q)
    have w4138 := Wc (s 6) (s 6 + q) (by ring)
    have w4139 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m5 j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 hs4087 w4108 w4109 l4111 l4112 hs4116 hs4134 w4138 w4139 A4137; rcases A4137 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4140 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4141 := loc2t (s 0 + q)
  have w4142 := Wc (s 0) (s 0 + q) (by ring)
  have w4143 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4144 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 w4142 w4143 A4141; rcases A4141 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4141
  have l4145 := L2 (0) (s 0 + q) (by clear * - hs4144; omega) (by clear * - m2 hs4144; omega)
  have l4146 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs4144; omega) (by clear * - hs4144; omega)
  have A4147 := loc2t (s 2 + q)
  have w4148 := Wc (s 2) (s 2 + q) (by ring)
  have w4149 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 j0 j3 j4 j5 j6 j7 k7 p2 p3 p4 p5 p6 p7 p0 g3 g4 g5 g6 w4142 w4143 hs4144 l4145 l4146 w4148 w4149 A4147; rcases A4147 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4150 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4151 := loc2t (s 0 + q)
  have w4152 := Wc (s 0) (s 0 + q) (by ring)
  have w4153 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4154 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 hq2 m0 m1 j0 j1 j2 j3 j4 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 g7 w4152 w4153 A4151; rcases A4151 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4151
  have l4155 := L2 (0) (s 0 + q) (by clear * - hs4154; omega) (by clear * - m2 hs4154; omega)
  have l4156 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs4154; omega) (by clear * - hs4154; omega)
  have A4157 := loc2t (s 1 + q)
  have w4158 := Wc (s 1) (s 1 + q) (by ring)
  have w4159 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j3 j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 p0 g3 g4 g5 g6 g7 w4152 w4153 hs4154 l4155 l4156 w4158 w4159 A4157; rcases A4157 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4160 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4161 := loc2t (s 1 + q)
  have w4162 := Wc (s 1) (s 1 + q) (by ring)
  have w4163 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4164 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 p0 g0 g1 g3 g4 g5 g6 g7 w4162 w4163 A4161; rcases A4161 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4161
  have l4165 := L7 (0) (s 1 + q) (by clear * - hs4164; omega) (by clear * - hs4164; omega)
  have l4166 := L7 (0) (s 1 + q - 1) (by clear * - hs4164; omega) (by clear * - hs4164; omega)
  have A4167 := loc2t (s 2 + q)
  have w4168 := Wc (s 2) (s 2 + q) (by ring)
  have w4169 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g1 g3 g4 g5 g6 g7 hs4164 w4168 w4169 A4167; rcases A4167 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4170 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4171 := loc2t (s 2 + q)
  have w4172 := Wc (s 2) (s 2 + q) (by ring)
  have w4173 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4174 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 g6 w4172 w4173 A4171; rcases A4171 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4171
  rcases hs4174 with hs4174 | hs4174 | hs4174
  ·
    have l4175 := L3 (0) (s 2 + q) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
    have l4176 := L3 (0) (s 2 + q - 1) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
    have A4177 := loc2t (s 0 + q)
    have w4178 := Wc (s 0) (s 0 + q) (by ring)
    have w4179 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4180 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - m0 m1 m2 m4 m5 m6 m7 hlast j1 j2 p1 p2 g1 g2 w4172 hs4174 l4175 w4178 A4177; rcases A4177 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4177
    have l4181 := L0 (0) (s 0 + q) (by clear * - hs4180; omega) (by clear * - hs4180; omega)
    have l4182 := L0 (0) (s 0 + q - 1) (by clear * - hs4180; omega) (by clear * - hs4180; omega)
    have A4183 := loc2t (s 1 + q)
    have w4184 := Wc (s 1) (s 1 + q) (by ring)
    have w4185 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m4 m5 m6 m7 hlast j1 j2 p2 g1 g2 w4172 hs4174 l4175 hs4180 w4185 A4183; rcases A4183 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4186 := L7 (0) (s 2 + q) (by clear * - hs4174; omega) (by clear * - m7 hlast hs4174; omega)
    have l4187 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs4174; omega) (by clear * - hs4174; omega)
    have A4188 := loc2t (s 0 + q)
    have w4189 := Wc (s 0) (s 0 + q) (by ring)
    have w4190 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 j1 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g1 g3 g4 g5 g6 w4172 w4173 l4186 l4187 w4189 w4190 A4188; rcases A4188 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4191 := L7 (0) (s 2 + q) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
    have l4192 := L7 (0) (s 2 + q - 1) (by clear * - hs4174; omega) (by clear * - hs4174; omega)
    have A4193 := loc2t (s 5 + q)
    have w4194 := Wc (s 5) (s 5 + q) (by ring)
    have w4195 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4196 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w4172 w4173 hs4174 l4191 l4192 w4194 w4195 A4193; rcases A4193 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4193
    have l4197 := L0 (1) (s 5 + q) (by clear * - hs4196; omega) (by clear * - hs4196; omega)
    have l4198 := L0 (1) (s 5 + q - 1) (by clear * - hs4196; omega) (by clear * - hs4196; omega)
    have A4199 := loc2t (s 0 + q)
    have w4200 := Wc (s 0) (s 0 + q) (by ring)
    have w4201 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4202 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w4172 hs4174 l4191 w4194 hs4196 l4197 w4200 w4201 A4199; rcases A4199 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4199
    have l4203 := L4 (0) (s 0 + q) (by clear * - hs4202; omega) (by clear * - hq1 hs4196; omega)
    have l4204 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4202; omega) (by clear * - hs4202; omega)
    have A4205 := loc2t (s 1 + q)
    have w4206 := Wc (s 1) (s 1 + q) (by ring)
    have w4207 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4208 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m5 m6 j1 j2 j5 j6 p1 p2 p6 g1 g2 g5 g6 w4172 hs4174 l4191 w4195 hs4196 l4198 hs4202 w4206 w4207 A4205; rcases A4205 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4205
    have l4209 := L4 (0) (s 1 + q) (by clear * - hs4208; omega) (by clear * - hs4208; omega)
    have l4210 := L4 (0) (s 1 + q - 1) (by clear * - hs4208; omega) (by clear * - hs4208; omega)
    have A4211 := loc2t (s 3 + q)
    have w4212 := Wc (s 3) (s 3 + q) (by ring)
    have w4213 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4214 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m2 m3 hs4174 hs4196 hs4202 hs4208; omega
    clear A4211
    have l4215 := L7 (0) (s 3 + q) (by clear * - hs4214; omega) (by clear * - hs4214; omega)
    have l4216 := L7 (0) (s 3 + q - 1) (by clear * - hs4214; omega) (by clear * - hs4214; omega)
    have A4217 := loc2t (s 4 + q)
    have w4218 := Wc (s 4) (s 4 + q) (by ring)
    have w4219 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m5 m6 j1 j2 p1 p2 p5 g1 g2 w4172 hs4174 l4191 w4195 hs4196 l4198 hs4202 hs4208 w4218 A4217; rcases A4217 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4220 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4221 := loc2t (s 2 + q)
  have w4222 := Wc (s 2) (s 2 + q) (by ring)
  have w4223 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs4224 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 g1 g2 g3 g4 g5 g7 w4222 w4223 A4221; rcases A4221 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4221
  rcases hs4224 with hs4224 | hs4224 | hs4224 | hs4224
  ·
    have l4225 := L3 (0) (s 2 + q) (by clear * - hs4224; omega) (by clear * - hs4224; omega)
    have l4226 := L3 (0) (s 2 + q - 1) (by clear * - hs4224; omega) (by clear * - hs4224; omega)
    have A4227 := loc2t (s 0 + q)
    have w4228 := Wc (s 0) (s 0 + q) (by ring)
    have w4229 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4230 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) := by clear * - m0 m1 m2 m4 m5 m6 m7 hlast j1 j2 p1 p2 g1 g2 w4222 hs4224 l4225 w4228 A4227; rcases A4227 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4227
    have l4231 := L0 (0) (s 0 + q) (by clear * - hs4230; omega) (by clear * - hs4230; omega)
    have l4232 := L0 (0) (s 0 + q - 1) (by clear * - hs4230; omega) (by clear * - hs4230; omega)
    have A4233 := loc2t (s 1 + q)
    have w4234 := Wc (s 1) (s 1 + q) (by ring)
    have w4235 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m4 m5 m6 m7 hlast j1 j2 p2 g1 g2 w4222 hs4224 l4225 hs4230 w4235 A4233; rcases A4233 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4236 := L6 (0) (s 2 + q) (by clear * - hs4224; omega) (by clear * - m6 hs4224; omega)
    have l4237 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs4224; omega) (by clear * - hs4224; omega)
    have A4238 := loc2t (s 0 + q)
    have w4239 := Wc (s 0) (s 0 + q) (by ring)
    have w4240 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4241 : s 0 + q = (s 5 + 0 * K) := by clear * - hq2 m0 m1 m2 m3 m4 m6 m7 hlast j0 j1 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p7 p0 g1 g3 g4 g5 w4222 w4223 hs4224 l4236 l4237 w4239 w4240 A4238; rcases A4238 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4238
    have l4242 := L5 (0) (s 0 + q) (by clear * - hs4241; omega) (by clear * - m0 m1 hs4224; omega)
    have l4243 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4241; omega) (by clear * - hs4241; omega)
    have A4244 := loc2t (s 1 + q)
    have w4245 := Wc (s 1) (s 1 + q) (by ring)
    have w4246 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4247 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 hs4224 hs4241; omega
    clear A4244
    have l4248 := L5 (0) (s 1 + q) (by clear * - hs4247; omega) (by clear * - hs4247; omega)
    have l4249 := L5 (0) (s 1 + q - 1) (by clear * - hs4247; omega) (by clear * - hs4247; omega)
    have A4250 := loc2t (s 5 + q)
    have w4251 := Wc (s 5) (s 5 + q) (by ring)
    have w4252 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m6 j0 j3 j4 j5 j7 k7 p3 p4 p5 p7 p0 g3 g4 g5 w4222 hs4224 l4236 w4239 hs4241 l4242 hs4247 w4251 A4250; rcases A4250 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4253 := L6 (0) (s 2 + q) (by clear * - hs4224; omega) (by clear * - hs4224; omega)
    have l4254 := L6 (0) (s 2 + q - 1) (by clear * - hs4224; omega) (by clear * - hs4224; omega)
    have A4255 := loc2t (s 6 + q)
    have w4256 := Wc (s 6) (s 6 + q) (by ring)
    have w4257 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4258 : s 6 + q = (s 1 + 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m7 hlast j1 j2 j3 j4 j5 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 w4222 hs4224 l4253 w4256 w4257 A4255; rcases A4255 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4255
    have l4259 := L1 (1) (s 6 + q) (by clear * - hs4258; omega) (by clear * - hq1 hs4224; omega)
    have l4260 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs4258; omega) (by clear * - hs4258; omega)
    have A4261 := loc2t (s 1 + q)
    have w4262 := Wc (s 1) (s 1 + q) (by ring)
    have w4263 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4264 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m2 m7 hlast j0 j2 j3 j4 j5 j7 k3 p1 p2 p3 p4 p5 p7 p0 g2 g3 g4 g5 g7 w4222 w4223 hs4224 l4253 l4254 hs4258 w4262 w4263 A4261; rcases A4261 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4261
    have l4265 := L4 (0) (s 1 + q) (by clear * - hs4264; omega) (by clear * - hs4264; omega)
    have l4266 := L4 (0) (s 1 + q - 1) (by clear * - hs4264; omega) (by clear * - hs4264; omega)
    have A4267 := loc2u (s 1 - q)
    have w4268 := Wc (s 1 - q) (s 1) (by ring)
    have w4269 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs4270 : s 1 - q = (s 6 - 1 * K) := by clear * - hs4258; omega
    clear A4267
    have l4271 := L6 (-1) (s 1 - q) (by clear * - hs4258; omega) (by clear * - hs4224 hs4258; omega)
    have l4272 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs4258; omega) (by clear * - hs4258; omega)
    have A4273 := loc2u (s 2 - q)
    have w4274 := Wc (s 2 - q) (s 2) (by ring)
    have w4275 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs4276 : ((s 6 - 1 * K) < s 2 - q ∧ s 2 - q < (s 7 - 1 * K)) := by clear * - hq1 m0 m2 m3 m5 m7 hlast j1 j2 j7 p1 p2 p7 g1 g2 g7 w4223 hs4224 l4254 hs4264 w4274 A4273; rcases A4273 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4273
    have l4277 := L6 (-1) (s 2 - q) (by clear * - hs4276; omega) (by clear * - hs4276; omega)
    have l4278 := L6 (-1) (s 2 - q - 1) (by clear * - hs4276; omega) (by clear * - hs4276; omega)
    have A4279 := loc2u (s 5 - q)
    have w4280 := Wc (s 5 - q) (s 5) (by ring)
    have w4281 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m5 m7 hlast j1 j5 p5 g1 g5 hs4224 w4263 hs4264 l4266 w4280 A4279; rcases A4279 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4282 := L7 (0) (s 2 + q) (by clear * - hs4224; omega) (by clear * - hs4224; omega)
    have l4283 := L7 (0) (s 2 + q - 1) (by clear * - hs4224; omega) (by clear * - hs4224; omega)
    have A4284 := loc2t (s 5 + q)
    have w4285 := Wc (s 5) (s 5 + q) (by ring)
    have w4286 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4287 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w4222 w4223 hs4224 l4282 l4283 w4285 w4286 A4284; rcases A4284 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4284
    have l4288 := L0 (1) (s 5 + q) (by clear * - hs4287; omega) (by clear * - hs4287; omega)
    have l4289 := L0 (1) (s 5 + q - 1) (by clear * - hs4287; omega) (by clear * - hs4287; omega)
    have A4290 := loc2t (s 0 + q)
    have w4291 := Wc (s 0) (s 0 + q) (by ring)
    have w4292 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4293 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m2 m3 m5 m6 j1 j2 j4 j5 p1 p2 p4 p5 p0 g1 g2 g4 g5 w4222 hs4224 l4282 w4285 hs4287 l4288 w4291 w4292 A4290; rcases A4290 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4290
    have l4294 := L4 (0) (s 0 + q) (by clear * - hs4293; omega) (by clear * - hq1 hs4287; omega)
    have l4295 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4293; omega) (by clear * - hs4293; omega)
    have A4296 := loc2t (s 1 + q)
    have w4297 := Wc (s 1) (s 1 + q) (by ring)
    have w4298 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4299 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m5 m6 j1 j2 j5 j7 p1 p2 p7 g1 g2 g5 g7 w4222 hs4224 l4282 w4286 hs4287 l4289 hs4293 w4297 w4298 A4296; rcases A4296 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4296
    have l4300 := L4 (0) (s 1 + q) (by clear * - hs4299; omega) (by clear * - hs4299; omega)
    have l4301 := L4 (0) (s 1 + q - 1) (by clear * - hs4299; omega) (by clear * - hs4299; omega)
    have A4302 := loc2t (s 3 + q)
    have w4303 := Wc (s 3) (s 3 + q) (by ring)
    have w4304 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4305 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m2 m3 hs4224 hs4287 hs4293 hs4299; omega
    clear A4302
    have l4306 := L7 (0) (s 3 + q) (by clear * - hs4305; omega) (by clear * - hs4305; omega)
    have l4307 := L7 (0) (s 3 + q - 1) (by clear * - hs4305; omega) (by clear * - hs4305; omega)
    have A4308 := loc2t (s 4 + q)
    have w4309 := Wc (s 4) (s 4 + q) (by ring)
    have w4310 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m2 m3 m5 m6 j1 j2 p1 p2 p5 g1 g2 w4222 hs4224 l4282 w4286 hs4287 l4289 hs4293 hs4299 w4309 A4308; rcases A4308 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4311 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4312 := loc2t (s 0 + q)
  have w4313 := Wc (s 0) (s 0 + q) (by ring)
  have w4314 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4315 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g6 g7 w4313 w4314 A4312; rcases A4312 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4312
  rcases hs4315 with hs4315 | hs4315 | hs4315
  ·
    have l4316 := L3 (0) (s 0 + q) (by clear * - hs4315; omega) (by clear * - m3 hs4315; omega)
    have l4317 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4315; omega) (by clear * - hs4315; omega)
    have A4318 := loc2t (s 3 + q)
    have w4319 := Wc (s 3) (s 3 + q) (by ring)
    have w4320 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m3 m4 m5 m6 j1 j2 j4 j5 p1 p2 p3 p4 p5 p0 g1 g2 g4 g5 w4313 w4314 hs4315 l4316 l4317 w4319 w4320 A4318; rcases A4318 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4321 := L4 (0) (s 0 + q) (by clear * - hs4315; omega) (by clear * - m4 hs4315; omega)
    have l4322 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4315; omega) (by clear * - hs4315; omega)
    have A4323 := loc2t (s 3 + q)
    have w4324 := Wc (s 3) (s 3 + q) (by ring)
    have w4325 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4326 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 j3 j4 j5 j7 p4 p5 p7 p0 g3 g4 g5 g7 w4314 hs4315 l4322 w4325 A4323; rcases A4323 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4323
    have l4327 := L7 (0) (s 3 + q) (by clear * - hs4326; omega) (by clear * - hs4326; omega)
    have l4328 := L7 (0) (s 3 + q - 1) (by clear * - hs4326; omega) (by clear * - hs4326; omega)
    have A4329 := loc2t (s 4 + q)
    have w4330 := Wc (s 4) (s 4 + q) (by ring)
    have w4331 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w4313 hs4315 l4321 w4325 hs4326 l4328 w4330 A4329; rcases A4329 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4332 := L5 (0) (s 0 + q) (by clear * - hs4315; omega) (by clear * - m5 hs4315; omega)
    have l4333 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4315; omega) (by clear * - hs4315; omega)
    have A4334 := loc2t (s 2 + q)
    have w4335 := Wc (s 2) (s 2 + q) (by ring)
    have w4336 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j3 j4 j5 j7 p3 p4 p5 p7 p0 g3 g4 g5 g7 w4314 hs4315 l4333 w4335 A4334; rcases A4334 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4337 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4338 := loc2t (s 1 + q)
  have w4339 := Wc (s 1) (s 1 + q) (by ring)
  have w4340 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4341 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j6 j7 p1 p2 p4 p6 p7 p0 g0 g1 g2 g4 g6 g7 w4339 w4340 A4338; rcases A4338 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4338
  rcases hs4341 with hs4341 | hs4341 | hs4341 | hs4341
  ·
    have l4342 := L3 (0) (s 1 + q) (by clear * - hs4341; omega) (by clear * - hs4341; omega)
    have l4343 := L3 (0) (s 1 + q - 1) (by clear * - hs4341; omega) (by clear * - hs4341; omega)
    have A4344 := loc2t (s 0 + q)
    have w4345 := Wc (s 0) (s 0 + q) (by ring)
    have w4346 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4347 : s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m2 m4 m5 m6 m7 hlast j0 j1 j2 j3 k3 p2 p3 g1 g2 w4340 hs4341 l4343 w4345 w4346 A4344; rcases A4344 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4344
    have l4348 := L3 (0) (s 0 + q) (by clear * - hs4347; omega) (by clear * - m0 hs4341; omega)
    have l4349 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4347; omega) (by clear * - hs4347; omega)
    have A4350 := loc2t (s 2 + q)
    have w4351 := Wc (s 2) (s 2 + q) (by ring)
    have w4352 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4353 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m4 m5 j1 j2 j4 j6 j7 p2 p4 p6 p7 p0 g1 g2 g4 g6 g7 w4340 hs4341 l4343 w4346 hs4347 l4349 w4351 w4352 A4350; rcases A4350 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4350
    have l4354 := L7 (0) (s 2 + q) (by clear * - hs4353; omega) (by clear * - hs4353; omega)
    have l4355 := L7 (0) (s 2 + q - 1) (by clear * - hs4353; omega) (by clear * - hs4353; omega)
    have A4356 := loc2t (s 3 + q)
    have w4357 := Wc (s 3) (s 3 + q) (by ring)
    have w4358 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 j1 j2 p2 p3 g1 g2 w4340 hs4341 l4343 hs4347 hs4353 w4357 w4358 A4356; rcases A4356 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4359 := L4 (0) (s 1 + q) (by clear * - hs4341; omega) (by clear * - hs4341; omega)
    have l4360 := L4 (0) (s 1 + q - 1) (by clear * - hs4341; omega) (by clear * - hs4341; omega)
    have A4361 := loc2t (s 5 + q)
    have w4362 := Wc (s 5) (s 5 + q) (by ring)
    have w4363 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4364 : s 5 + q = (s 2 + 1 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 hlast j0 j4 j6 j7 k4 p1 p4 p5 p6 p7 p0 g0 g6 g7 w4339 w4340 hs4341 l4359 l4360 w4362 w4363 A4361; rcases A4361 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4361
    have l4365 := L2 (1) (s 5 + q) (by clear * - hs4364; omega) (by clear * - m2 hs4364; omega)
    have l4366 := L1 (1) (s 5 + q - 1) (by clear * - m1 hs4364; omega) (by clear * - hs4364; omega)
    have A4367 := loc2t (s 2 + q)
    have w4368 := Wc (s 2) (s 2 + q) (by ring)
    have w4369 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m5 m6 m7 hlast j3 j4 p3 p4 g3 g4 hs4341 hs4364 w4368 A4367; rcases A4367 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4370 := L5 (0) (s 1 + q) (by clear * - hs4341; omega) (by clear * - m5 hs4341; omega)
    have l4371 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs4341; omega) (by clear * - hs4341; omega)
    have A4372 := loc2t (s 0 + q)
    have w4373 := Wc (s 0) (s 0 + q) (by ring)
    have w4374 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4375 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m5 m6 j0 j2 j3 j4 j6 j7 k3 k4 p1 p2 p3 p4 p6 p7 p0 g2 g6 g7 w4339 w4340 hs4341 l4370 l4371 w4373 w4374 A4372; rcases A4372 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4372
    have l4376 := L4 (0) (s 0 + q) (by clear * - hs4375; omega) (by clear * - m0 hs4341; omega)
    have l4377 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4375; omega) (by clear * - hs4375; omega)
    have A4378 := loc2t (s 2 + q)
    have w4379 := Wc (s 2) (s 2 + q) (by ring)
    have w4380 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4381 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j6 j7 k3 p1 p2 p3 p6 p7 p0 g2 g6 g7 w4339 w4340 l4370 l4371 w4374 l4377 w4379 w4380 A4378; rcases A4378 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4378
    have l4382 := L5 (0) (s 2 + q) (by clear * - hs4381; omega) (by clear * - hs4381; omega)
    have l4383 := L5 (0) (s 2 + q - 1) (by clear * - hs4381; omega) (by clear * - hs4381; omega)
    have A4384 := loc2t (s 3 + q)
    have w4385 := Wc (s 3) (s 3 + q) (by ring)
    have w4386 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4387 : s 3 + q = (s 6 + 0 * K) := by clear * - m2 m3 m4 m6 m7 hlast j0 j2 j3 j6 j7 k3 p2 p3 p6 p7 p0 g2 g6 g7 w4339 l4370 w4374 hs4375 l4377 hs4381 w4385 w4386 A4384; rcases A4384 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4384
    have l4388 := L6 (0) (s 3 + q) (by clear * - hs4387; omega) (by clear * - m6 hs4387; omega)
    have l4389 := L5 (0) (s 3 + q - 1) (by clear * - m2 hs4381; omega) (by clear * - hs4387; omega)
    have A4390 := loc2t (s 4 + q)
    have w4391 := Wc (s 4) (s 4 + q) (by ring)
    have w4392 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 j0 j2 j3 j6 j7 k3 p1 p2 p3 p6 p7 p0 g2 g6 g7 w4339 w4340 l4370 l4371 w4374 hs4375 l4377 hs4381 w4391 A4390; rcases A4390 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4393 := L7 (0) (s 1 + q) (by clear * - hs4341; omega) (by clear * - hs4341; omega)
    have l4394 := L7 (0) (s 1 + q - 1) (by clear * - hs4341; omega) (by clear * - hs4341; omega)
    have A4395 := loc2t (s 2 + q)
    have w4396 := Wc (s 2) (s 2 + q) (by ring)
    have w4397 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 g1 g2 w4340 hs4341 l4394 w4396 A4395; rcases A4395 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4398 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4399 := loc2t (s 0 + q)
  have w4400 := Wc (s 0) (s 0 + q) (by ring)
  have w4401 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4402 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 w4400 w4401 A4399; rcases A4399 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4399
  rcases hs4402 with hs4402 | hs4402 | hs4402
  ·
    have l4403 := L3 (0) (s 0 + q) (by clear * - hs4402; omega) (by clear * - m3 hs4402; omega)
    have l4404 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4402; omega) (by clear * - hs4402; omega)
    have A4405 := loc2t (s 3 + q)
    have w4406 := Wc (s 3) (s 3 + q) (by ring)
    have w4407 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4408 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m3 m4 m5 m6 j1 j2 j4 p1 p2 p3 p4 p0 g1 g2 g4 w4400 w4401 hs4402 l4403 l4404 w4406 w4407 A4405; rcases A4405 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4405
    have l4409 := L6 (0) (s 3 + q) (by clear * - hs4408; omega) (by clear * - m6 hs4408; omega)
    have l4410 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs4408; omega) (by clear * - hs4408; omega)
    have A4411 := loc2t (s 2 + q)
    have w4412 := Wc (s 2) (s 2 + q) (by ring)
    have w4413 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4414 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m6 m7 hlast j1 j2 j4 p1 p2 p4 g1 g2 g4 w4400 hs4402 l4403 hs4408 w4412 w4413 A4411; rcases A4411 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4411
    have l4415 := L5 (0) (s 2 + q) (by clear * - hs4414; omega) (by clear * - hs4414; omega)
    have l4416 := L5 (0) (s 2 + q - 1) (by clear * - hs4414; omega) (by clear * - hs4414; omega)
    have A4417 := loc2t (s 6 + q)
    have w4418 := Wc (s 6) (s 6 + q) (by ring)
    have w4419 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4420 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m1 m3 m4 m6 m7 hlast j1 j2 p1 p2 p3 p6 g1 g2 w4400 hs4402 l4403 w4406 w4407 hs4408 l4409 l4410 hs4414 w4418 w4419 A4417; rcases A4417 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4417
    have l4421 := L1 (1) (s 6 + q) (by clear * - hs4420; omega) (by clear * - hs4420; omega)
    have l4422 := L1 (1) (s 6 + q - 1) (by clear * - hs4420; omega) (by clear * - hs4420; omega)
    have A4423 := loc2t (s 4 + q)
    have w4424 := Wc (s 4) (s 4 + q) (by ring)
    have w4425 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4426 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - m2 m3 m4 m6 m7 hlast j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w4400 w4401 hs4402 l4403 l4404 w4413 hs4414 l4416 w4418 l4421 w4424 w4425 A4423; rcases A4423 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4423
    have l4427 := L0 (1) (s 4 + q) (by clear * - hs4426; omega) (by clear * - hs4426; omega)
    have l4428 := L0 (1) (s 4 + q - 1) (by clear * - hs4426; omega) (by clear * - hs4426; omega)
    have A4429 := loc2t (s 5 + q)
    have w4430 := Wc (s 5) (s 5 + q) (by ring)
    have w4431 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4432 : s 5 + q = (s 1 + 1 * K) := by clear * - m4 m6 m7 hlast j1 j2 j4 p1 p2 p3 p4 p5 g1 g2 g4 w4400 l4403 w4407 l4410 hs4414 hs4420 hs4426 w4430 w4431 A4429; rcases A4429 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4429
    have l4433 := L1 (1) (s 5 + q) (by clear * - hs4432; omega) (by clear * - hs4414 hs4420; omega)
    have l4434 := L0 (1) (s 5 + q - 1) (by clear * - m4 hs4426; omega) (by clear * - hs4432; omega)
    have A4435 := loc2t (s 1 + q)
    have w4436 := Wc (s 1) (s 1 + q) (by ring)
    have w4437 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4438 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m2 m6 j1 j4 p1 p4 g1 g4 w4400 hs4402 l4403 hs4414 hs4420 hs4426 hs4432 w4436 A4435; rcases A4435 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4435
    have l4439 := L3 (0) (s 1 + q) (by clear * - hs4438; omega) (by clear * - hs4438; omega)
    have l4440 := L3 (0) (s 1 + q - 1) (by clear * - hs4438; omega) (by clear * - hs4438; omega)
    have A4441 := loc2u (s 0 - q)
    have w4442 := Wc (s 0 - q) (s 0) (by ring)
    have w4443 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m4 m6 m7 hlast j1 j2 p1 p2 g1 g2 w4401 hs4402 l4404 hs4414 hs4420 hs4426 w4442 w4443 A4441; rcases A4441 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4444 := L4 (0) (s 0 + q) (by clear * - hs4402; omega) (by clear * - m4 hs4402; omega)
    have l4445 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4402; omega) (by clear * - hs4402; omega)
    have A4446 := loc2u (s 0 - q)
    have w4447 := Wc (s 0 - q) (s 0) (by ring)
    have w4448 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs4449 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 hs4402 w4447 w4448 A4446; rcases A4446 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4446
    have l4450 := L6 (-1) (s 0 - q) (by clear * - hs4449; omega) (by clear * - m6 hs4449; omega)
    have l4451 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs4449; omega) (by clear * - hs4449; omega)
    have A4452 := loc2t (s 4 + q)
    have w4453 := Wc (s 4) (s 4 + q) (by ring)
    have w4454 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4455 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hq2 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 k6 p5 p6 p7 p0 g5 g7 w4400 hs4402 l4444 hs4449 w4453 A4452; rcases A4452 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4452
    have l4456 := L6 (0) (s 4 + q) (by clear * - hs4455; omega) (by clear * - hs4455; omega)
    have l4457 := L6 (0) (s 4 + q - 1) (by clear * - hs4455; omega) (by clear * - hs4455; omega)
    have A4458 := loc2t (s 6 + q)
    have w4459 := Wc (s 6) (s 6 + q) (by ring)
    have w4460 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4461 : s 6 + q = (s 0 + 1 * K) := by clear * - hs4449; omega
    clear A4458
    have l4462 := L0 (1) (s 6 + q) (by clear * - hs4449; omega) (by clear * - m0 hs4449; omega)
    have l4463 := L7 (0) (s 6 + q - 1) (by clear * - m7 hlast hs4449; omega) (by clear * - hs4449; omega)
    have A4464 := loc2u (s 3 - q)
    have w4465 := Wc (s 3 - q) (s 3) (by ring)
    have w4466 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs4467 : ((s 7 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 j3 j7 p7 p0 g3 g7 w4401 hs4402 l4445 hs4449 w4466 A4464; rcases A4464 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4464
    have l4468 := L7 (-1) (s 3 - q) (by clear * - hs4467; omega) (by clear * - hs4467; omega)
    have l4469 := L7 (-1) (s 3 - q - 1) (by clear * - hs4467; omega) (by clear * - hs4467; omega)
    have A4470 := loc2t (s 3 + q)
    have w4471 := Wc (s 3) (s 3 + q) (by ring)
    have w4472 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 j1 j2 p1 p2 p3 g1 g2 hs4402 w4447 hs4449 l4450 hs4455 hs4467 w4472 A4470; rcases A4470 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4473 := L6 (0) (s 0 + q) (by clear * - hs4402; omega) (by clear * - m6 hs4402; omega)
    have l4474 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4402; omega) (by clear * - hs4402; omega)
    have A4475 := loc2t (s 3 + q)
    have w4476 := Wc (s 3) (s 3 + q) (by ring)
    have w4477 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4478 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 p1 p2 p3 g1 g2 w4400 hs4402 l4473 w4477 A4475; rcases A4475 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4475
    have l4479 := L7 (0) (s 3 + q) (by clear * - hs4478; omega) (by clear * - hs4478; omega)
    have l4480 := L7 (0) (s 3 + q - 1) (by clear * - hs4478; omega) (by clear * - hs4478; omega)
    have A4481 := loc2t (s 4 + q)
    have w4482 := Wc (s 4) (s 4 + q) (by ring)
    have w4483 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j3 j4 p4 g3 g4 hs4402 w4477 hs4478 l4480 w4482 A4481; rcases A4481 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4484 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4485 := loc2t (s 0 + q)
  have w4486 := Wc (s 0) (s 0 + q) (by ring)
  have w4487 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4488 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g6 w4486 w4487 A4485; rcases A4485 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4485
  rcases hs4488 with hs4488 | hs4488
  ·
    have l4489 := L3 (0) (s 0 + q) (by clear * - hs4488; omega) (by clear * - m3 hs4488; omega)
    have l4490 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4488; omega) (by clear * - hs4488; omega)
    have A4491 := loc2t (s 3 + q)
    have w4492 := Wc (s 3) (s 3 + q) (by ring)
    have w4493 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m3 m4 m5 m6 j1 j2 j4 j7 p1 p2 p3 p4 p7 p0 g1 g2 g4 g7 w4486 w4487 hs4488 l4489 l4490 w4492 w4493 A4491; rcases A4491 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4494 := L4 (0) (s 0 + q) (by clear * - hs4488; omega) (by clear * - m4 hs4488; omega)
    have l4495 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4488; omega) (by clear * - hs4488; omega)
    have A4496 := loc2t (s 4 + q)
    have w4497 := Wc (s 4) (s 4 + q) (by ring)
    have w4498 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4499 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 k7 p5 p6 p7 p0 g5 g6 w4486 hs4488 l4494 w4497 A4496; rcases A4496 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4496
    have l4500 := L4 (0) (s 4 + q) (by clear * - hs4499; omega) (by clear * - hs4499; omega)
    have l4501 := L4 (0) (s 4 + q - 1) (by clear * - hs4499; omega) (by clear * - hs4499; omega)
    have A4502 := loc2t (s 1 + q)
    have w4503 := Wc (s 1) (s 1 + q) (by ring)
    have w4504 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4505 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs4488 hs4499; omega
    clear A4502
    have l4506 := L4 (0) (s 1 + q) (by clear * - hs4505; omega) (by clear * - hs4505; omega)
    have l4507 := L4 (0) (s 1 + q - 1) (by clear * - hs4505; omega) (by clear * - hs4505; omega)
    have A4508 := loc2t (s 2 + q)
    have w4509 := Wc (s 2) (s 2 + q) (by ring)
    have w4510 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 hlast j3 j4 p3 p4 g3 g4 hs4488 hs4499 w4509 A4508; rcases A4508 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4511 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4512 := loc2t (s 0 + q)
  have w4513 := Wc (s 0) (s 0 + q) (by ring)
  have w4514 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4515 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g6 g7 w4513 w4514 A4512; rcases A4512 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4512
  rcases hs4515 with hs4515 | hs4515
  ·
    have l4516 := L3 (0) (s 0 + q) (by clear * - hs4515; omega) (by clear * - m3 hs4515; omega)
    have l4517 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4515; omega) (by clear * - hs4515; omega)
    have A4518 := loc2t (s 3 + q)
    have w4519 := Wc (s 3) (s 3 + q) (by ring)
    have w4520 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j5 j6 p1 p2 p3 p5 p6 p0 g1 g2 g5 g6 w4513 w4514 hs4515 l4516 l4517 w4519 w4520 A4518; rcases A4518 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4521 := L4 (0) (s 0 + q) (by clear * - hs4515; omega) (by clear * - m4 hs4515; omega)
    have l4522 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs4515; omega) (by clear * - hs4515; omega)
    have A4523 := loc2t (s 3 + q)
    have w4524 := Wc (s 3) (s 3 + q) (by ring)
    have w4525 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4526 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 j3 j5 j6 j7 p5 p6 p7 p0 g3 g5 g6 g7 w4514 hs4515 l4522 w4525 A4523; rcases A4523 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4523
    have l4527 := L7 (0) (s 3 + q) (by clear * - hs4526; omega) (by clear * - hs4526; omega)
    have l4528 := L7 (0) (s 3 + q - 1) (by clear * - hs4526; omega) (by clear * - hs4526; omega)
    have A4529 := loc2t (s 4 + q)
    have w4530 := Wc (s 4) (s 4 + q) (by ring)
    have w4531 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j5 j6 j7 p5 p6 p7 g5 g6 g7 hs4515 hs4526 w4530 A4529; rcases A4529 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4532 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4533 := loc2t (s 1 + q)
  have w4534 := Wc (s 1) (s 1 + q) (by ring)
  have w4535 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs4536 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 j7 k3 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g5 g6 g7 w4534 w4535 A4533; rcases A4533 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4533
  rcases hs4536 with hs4536 | hs4536
  ·
    have l4537 := L3 (0) (s 1 + q) (by clear * - hs4536; omega) (by clear * - hs4536; omega)
    have l4538 := L3 (0) (s 1 + q - 1) (by clear * - hs4536; omega) (by clear * - hs4536; omega)
    have A4539 := loc2t (s 0 + q)
    have w4540 := Wc (s 0) (s 0 + q) (by ring)
    have w4541 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs4542 : s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m2 m4 m5 m6 m7 hlast j0 j1 j2 j3 k3 p2 p3 g1 g2 w4535 hs4536 l4538 w4540 w4541 A4539; rcases A4539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4539
    have l4543 := L3 (0) (s 0 + q) (by clear * - hs4542; omega) (by clear * - m0 hs4536; omega)
    have l4544 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4542; omega) (by clear * - hs4542; omega)
    have A4545 := loc2t (s 2 + q)
    have w4546 := Wc (s 2) (s 2 + q) (by ring)
    have w4547 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4548 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m4 m5 j0 j1 j2 j3 j5 j6 j7 k3 p1 p2 p3 p5 p6 p7 p0 g1 g2 g5 g6 g7 w4535 hs4536 l4538 hs4542 w4546 w4547 A4545; rcases A4545 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4545
    have l4549 := L7 (0) (s 2 + q) (by clear * - hs4548; omega) (by clear * - hs4548; omega)
    have l4550 := L7 (0) (s 2 + q - 1) (by clear * - hs4548; omega) (by clear * - hs4548; omega)
    have A4551 := loc2t (s 3 + q)
    have w4552 := Wc (s 3) (s 3 + q) (by ring)
    have w4553 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 j1 j2 p2 p3 g1 g2 w4535 hs4536 l4538 hs4542 hs4548 w4552 w4553 A4551; rcases A4551 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4554 := L7 (0) (s 1 + q) (by clear * - hs4536; omega) (by clear * - hs4536; omega)
    have l4555 := L7 (0) (s 1 + q - 1) (by clear * - hs4536; omega) (by clear * - hs4536; omega)
    have A4556 := loc2t (s 2 + q)
    have w4557 := Wc (s 2) (s 2 + q) (by ring)
    have w4558 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 g1 g2 w4535 hs4536 l4555 w4557 A4556; rcases A4556 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4559 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4560 := loc2t (s 0 + q)
  have w4561 := Wc (s 0) (s 0 + q) (by ring)
  have w4562 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4563 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g7 w4561 w4562 A4560; rcases A4560 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4560
  rcases hs4563 with hs4563 | hs4563 | hs4563
  ·
    have l4564 := L3 (0) (s 0 + q) (by clear * - hs4563; omega) (by clear * - m3 hs4563; omega)
    have l4565 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4563; omega) (by clear * - hs4563; omega)
    have A4566 := loc2u (s 3 - q)
    have w4567 := Wc (s 3 - q) (s 3) (by ring)
    have w4568 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs4569 : s 3 - q = (s 0 + 0 * K) := by clear * - hs4563; omega
    clear A4566
    have l4570 := L0 (0) (s 3 - q) (by clear * - hs4563; omega) (by clear * - m0 hs4563; omega)
    have l4571 := L7 (-1) (s 3 - q - 1) (by clear * - m7 hlast hs4563; omega) (by clear * - hs4563; omega)
    have A4572 := loc2t (s 3 + q)
    have w4573 := Wc (s 3) (s 3 + q) (by ring)
    have w4574 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4575 : s 3 + q = (s 5 + 0 * K) ∨ s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m3 m4 m5 j1 j2 j7 p1 p2 p3 p7 g1 g2 g7 w4561 hs4563 l4564 w4573 w4574 A4572; rcases A4572 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4572
    rcases hs4575 with hs4575 | hs4575
    ·
      have l4576 := L5 (0) (s 3 + q) (by clear * - hs4575; omega) (by clear * - m5 hs4575; omega)
      have l4577 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs4575; omega) (by clear * - hs4575; omega)
      have A4578 := loc2t (s 5 + q)
      have w4579 := Wc (s 5) (s 5 + q) (by ring)
      have w4580 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs4581 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hq2 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 p1 p2 p3 p5 g1 g2 w4561 hs4563 l4564 w4573 w4574 hs4575 l4576 l4577 w4579 w4580 A4578; rcases A4578 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4578
      have l4582 := L1 (1) (s 5 + q) (by clear * - hs4581; omega) (by clear * - hs4581; omega)
      have l4583 := L1 (1) (s 5 + q - 1) (by clear * - hs4581; omega) (by clear * - hs4581; omega)
      have A4584 := loc2t (s 6 + q)
      have w4585 := Wc (s 6) (s 6 + q) (by ring)
      have w4586 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      exfalso; (clear * - hq1 m0 m5 m6 m7 hlast j1 j2 j6 p1 p2 p3 p6 g1 g2 g6 w4561 hs4563 l4564 w4573 w4574 l4576 l4577 hs4581 w4585 A4584; rcases A4584 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l4587 := L6 (0) (s 3 + q) (by clear * - hs4575; omega) (by clear * - m6 hs4575; omega)
      have l4588 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs4575; omega) (by clear * - hs4575; omega)
      have A4589 := loc2t (s 1 + q)
      have w4590 := Wc (s 1) (s 1 + q) (by ring)
      have w4591 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs4592 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m6 m7 hlast j1 j2 j5 p2 p3 p5 g1 g2 g5 hs4563 w4574 hs4575 l4588 w4590 w4591 A4589; rcases A4589 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4589
      have l4593 := L3 (0) (s 1 + q) (by clear * - hs4592; omega) (by clear * - hs4592; omega)
      have l4594 := L3 (0) (s 1 + q - 1) (by clear * - hs4592; omega) (by clear * - hs4592; omega)
      have A4595 := loc2t (s 6 + q)
      have w4596 := Wc (s 6) (s 6 + q) (by ring)
      have w4597 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs4598 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m4 m5 m6 m7 hlast j1 j2 p1 p2 p3 p6 g1 g2 w4561 hs4563 l4564 w4573 w4574 hs4575 l4587 l4588 hs4592 w4596 w4597 A4595; rcases A4595 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4595
      have l4599 := L1 (1) (s 6 + q) (by clear * - hs4598; omega) (by clear * - hs4598; omega)
      have l4600 := L1 (1) (s 6 + q - 1) (by clear * - hs4598; omega) (by clear * - hs4598; omega)
      have A4601 := loc2t (s 4 + q)
      have w4602 := Wc (s 4) (s 4 + q) (by ring)
      have w4603 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs4604 : s 4 + q = (s 7 + 0 * K) := by clear * - m0 m4 m5 m6 m7 hlast j1 j2 j5 p1 p2 p3 p4 p5 g1 g2 g5 w4561 l4564 w4574 l4588 hs4592 hs4598 w4602 w4603 A4601; rcases A4601 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4601
      have l4605 := L7 (0) (s 4 + q) (by clear * - hs4604; omega) (by clear * - m7 hlast hs4604; omega)
      have l4606 := L6 (0) (s 4 + q - 1) (by clear * - hs4575 hs4592; omega) (by clear * - hs4604; omega)
      have A4607 := loc2t (s 2 + q)
      have w4608 := Wc (s 2) (s 2 + q) (by ring)
      have w4609 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs4610 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m2 m7 hlast j2 j5 p3 p5 g2 g5 hs4563 w4574 hs4575 l4588 hs4592 hs4598 hs4604 w4609 A4607; rcases A4607 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4607
      have l4611 := L5 (0) (s 2 + q) (by clear * - hs4610; omega) (by clear * - hs4610; omega)
      have l4612 := L5 (0) (s 2 + q - 1) (by clear * - hs4610; omega) (by clear * - hs4610; omega)
      have A4613 := loc2t (s 5 + q)
      have w4614 := Wc (s 5) (s 5 + q) (by ring)
      have w4615 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs4616 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m7 hlast j1 j2 j5 p1 p2 p3 g1 g2 g5 hs4563 w4574 hs4575 l4588 hs4592 hs4604 hs4610 w4614 w4615 A4613; rcases A4613 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A4613
      have l4617 := L7 (0) (s 5 + q) (by clear * - hs4616; omega) (by clear * - hs4616; omega)
      have l4618 := L7 (0) (s 5 + q - 1) (by clear * - hs4616; omega) (by clear * - hs4616; omega)
      have A4619 := loc2u (s 0 - q)
      have w4620 := Wc (s 0 - q) (s 0) (by ring)
      have w4621 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (clear * - hA m4 j1 j2 p1 p2 p4 g1 g2 w4562 hs4563 l4565 w4591 hs4592 l4594 hs4598 w4603 l4606 hs4616 w4620 w4621 A4619; rcases A4619 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4622 := L5 (0) (s 0 + q) (by clear * - hs4563; omega) (by clear * - m5 hs4563; omega)
    have l4623 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4563; omega) (by clear * - hs4563; omega)
    have A4624 := loc2t (s 2 + q)
    have w4625 := Wc (s 2) (s 2 + q) (by ring)
    have w4626 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs4627 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j2 j6 p1 p2 p6 g1 g2 g6 w4561 hs4563 l4622 w4625 w4626 A4624; rcases A4624 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4624
    have l4628 := L7 (0) (s 2 + q) (by clear * - hs4627; omega) (by clear * - hs4627; omega)
    have l4629 := L7 (0) (s 2 + q - 1) (by clear * - hs4627; omega) (by clear * - hs4627; omega)
    have A4630 := loc2t (s 3 + q)
    have w4631 := Wc (s 3) (s 3 + q) (by ring)
    have w4632 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4633 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 hs4563 hs4627; omega
    clear A4630
    have l4634 := L7 (0) (s 3 + q) (by clear * - hs4633; omega) (by clear * - hs4633; omega)
    have l4635 := L7 (0) (s 3 + q - 1) (by clear * - hs4633; omega) (by clear * - hs4633; omega)
    have A4636 := loc2t (s 4 + q)
    have w4637 := Wc (s 4) (s 4 + q) (by ring)
    have w4638 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4639 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 hs4563 hs4627; omega
    clear A4636
    have l4640 := L7 (0) (s 4 + q) (by clear * - hs4639; omega) (by clear * - hs4639; omega)
    have l4641 := L7 (0) (s 4 + q - 1) (by clear * - hs4639; omega) (by clear * - hs4639; omega)
    have A4642 := loc2t (s 5 + q)
    have w4643 := Wc (s 5) (s 5 + q) (by ring)
    have w4644 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 g1 g2 w4561 hs4563 l4622 w4625 hs4627 l4628 w4643 A4642; rcases A4642 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4645 := L6 (0) (s 0 + q) (by clear * - hs4563; omega) (by clear * - m6 hs4563; omega)
    have l4646 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4563; omega) (by clear * - hs4563; omega)
    have A4647 := loc2t (s 3 + q)
    have w4648 := Wc (s 3) (s 3 + q) (by ring)
    have w4649 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4650 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 p1 p2 p3 g1 g2 w4561 hs4563 l4645 w4649 A4647; rcases A4647 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4647
    have l4651 := L7 (0) (s 3 + q) (by clear * - hs4650; omega) (by clear * - hs4650; omega)
    have l4652 := L7 (0) (s 3 + q - 1) (by clear * - hs4650; omega) (by clear * - hs4650; omega)
    have A4653 := loc2t (s 4 + q)
    have w4654 := Wc (s 4) (s 4 + q) (by ring)
    have w4655 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs4656 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 hs4563 hs4650; omega
    clear A4653
    have l4657 := L7 (0) (s 4 + q) (by clear * - hs4656; omega) (by clear * - hs4656; omega)
    have l4658 := L7 (0) (s 4 + q - 1) (by clear * - hs4656; omega) (by clear * - hs4656; omega)
    have A4659 := loc2t (s 5 + q)
    have w4660 := Wc (s 5) (s 5 + q) (by ring)
    have w4661 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4662 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 m5 hs4563 hs4650; omega
    clear A4659
    have l4663 := L7 (0) (s 5 + q) (by clear * - hs4662; omega) (by clear * - hs4662; omega)
    have l4664 := L7 (0) (s 5 + q - 1) (by clear * - hs4662; omega) (by clear * - hs4662; omega)
    have A4665 := loc2t (s 6 + q)
    have w4666 := Wc (s 6) (s 6 + q) (by ring)
    have w4667 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w4561 hs4563 l4645 w4649 hs4650 l4652 w4666 A4665; rcases A4665 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4668 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4669 := loc2t (s 0 + q)
  have w4670 := Wc (s 0) (s 0 + q) (by ring)
  have w4671 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4672 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g6 w4670 w4671 A4669; rcases A4669 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4669
  rcases hs4672 with hs4672 | hs4672
  ·
    have l4673 := L3 (0) (s 0 + q) (by clear * - hs4672; omega) (by clear * - m3 hs4672; omega)
    have l4674 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4672; omega) (by clear * - hs4672; omega)
    have A4675 := loc2t (s 3 + q)
    have w4676 := Wc (s 3) (s 3 + q) (by ring)
    have w4677 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4678 : s 3 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m3 m4 m5 m6 j0 j1 j2 j3 j7 k3 p1 p2 p3 p7 p0 g1 g2 g7 w4670 hs4672 l4673 w4676 w4677 A4675; rcases A4675 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4675
    have l4679 := L5 (0) (s 3 + q) (by clear * - hs4678; omega) (by clear * - m5 hs4678; omega)
    have l4680 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs4678; omega) (by clear * - hs4678; omega)
    have A4681 := loc2t (s 5 + q)
    have w4682 := Wc (s 5) (s 5 + q) (by ring)
    have w4683 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4684 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hq2 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 p1 p2 p3 p5 g1 g2 w4670 hs4672 l4673 w4676 w4677 hs4678 l4679 l4680 w4682 w4683 A4681; rcases A4681 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4681
    have l4685 := L1 (1) (s 5 + q) (by clear * - hs4684; omega) (by clear * - hs4684; omega)
    have l4686 := L1 (1) (s 5 + q - 1) (by clear * - hs4684; omega) (by clear * - hs4684; omega)
    have A4687 := loc2t (s 6 + q)
    have w4688 := Wc (s 6) (s 6 + q) (by ring)
    have w4689 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs4690 : s 6 + q = (s 2 + 1 * K) := by clear * - m0 m3 m4 m5 m6 m7 hlast j1 j2 j7 p1 p2 p6 p7 p0 g1 g2 g7 w4670 w4671 hs4672 l4673 l4674 w4676 l4679 hs4684 w4688 w4689 A4687; rcases A4687 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4687
    have l4691 := L2 (1) (s 6 + q) (by clear * - hs4690; omega) (by clear * - m2 hs4690; omega)
    have l4692 := L1 (1) (s 6 + q - 1) (by clear * - m5 hs4684; omega) (by clear * - hs4690; omega)
    have A4693 := loc2t (s 7 + q)
    have w4694 := Wc (s 7) (s 7 + q) (by ring)
    have w4695 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs4696 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - m6 m7 hlast hs4672 hs4690; omega
    clear A4693
    have l4697 := L2 (1) (s 7 + q) (by clear * - hs4696; omega) (by clear * - hs4696; omega)
    have l4698 := L2 (1) (s 7 + q - 1) (by clear * - hs4696; omega) (by clear * - hs4696; omega)
    have A4699 := loc2u (s 0 - q)
    have w4700 := Wc (s 0 - q) (s 0) (by ring)
    have w4701 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m0 m5 m7 hlast j1 j2 p1 p2 g1 g2 w4670 w4671 l4673 l4674 hs4678 hs4684 hs4696 w4700 w4701 A4699; rcases A4699 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4702 := L5 (0) (s 0 + q) (by clear * - hs4672; omega) (by clear * - m5 hs4672; omega)
    have l4703 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4672; omega) (by clear * - hs4672; omega)
    have A4704 := loc2t (s 5 + q)
    have w4705 := Wc (s 5) (s 5 + q) (by ring)
    have w4706 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4707 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j6 k3 p1 p2 p3 p4 p6 p0 g1 g2 g4 g6 w4670 w4671 hs4672 l4702 l4703 w4705 A4704; rcases A4704 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4704
    have l4708 := L5 (0) (s 5 + q) (by clear * - hs4707; omega) (by clear * - hs4707; omega)
    have l4709 := L5 (0) (s 5 + q - 1) (by clear * - hs4707; omega) (by clear * - hs4707; omega)
    have A4710 := loc2t (s 1 + q)
    have w4711 := Wc (s 1) (s 1 + q) (by ring)
    have w4712 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs4713 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs4672 hs4707; omega
    clear A4710
    have l4714 := L5 (0) (s 1 + q) (by clear * - hs4713; omega) (by clear * - hs4713; omega)
    have l4715 := L5 (0) (s 1 + q - 1) (by clear * - hs4713; omega) (by clear * - hs4713; omega)
    have A4716 := loc2t (s 2 + q)
    have w4717 := Wc (s 2) (s 2 + q) (by ring)
    have w4718 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 hlast j1 j2 p1 p2 g1 g2 w4670 hs4672 l4702 hs4707 w4717 A4716; rcases A4716 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4719 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4720 := loc2t (s 0 + q)
  have w4721 := Wc (s 0) (s 0 + q) (by ring)
  have w4722 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4723 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g6 g7 w4721 w4722 A4720; rcases A4720 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4720
  rcases hs4723 with hs4723 | hs4723
  ·
    have l4724 := L3 (0) (s 0 + q) (by clear * - hs4723; omega) (by clear * - m3 hs4723; omega)
    have l4725 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4723; omega) (by clear * - hs4723; omega)
    have A4726 := loc2t (s 3 + q)
    have w4727 := Wc (s 3) (s 3 + q) (by ring)
    have w4728 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4729 : s 3 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j6 p1 p2 p3 p6 p0 g1 g2 g6 w4721 w4722 hs4723 l4724 l4725 w4727 w4728 A4726; rcases A4726 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4726
    have l4730 := L5 (0) (s 3 + q) (by clear * - hs4729; omega) (by clear * - m5 hs4729; omega)
    have l4731 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs4729; omega) (by clear * - hs4729; omega)
    have A4732 := loc2t (s 5 + q)
    have w4733 := Wc (s 5) (s 5 + q) (by ring)
    have w4734 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs4735 : ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j6 j7 p1 p2 p3 p5 p6 p7 p0 g1 g2 g6 g7 w4722 hs4723 l4725 w4728 hs4729 l4731 w4733 w4734 A4732; rcases A4732 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4732
    have l4736 := L1 (1) (s 5 + q) (by clear * - hs4735; omega) (by clear * - hs4735; omega)
    have l4737 := L1 (1) (s 5 + q - 1) (by clear * - hs4735; omega) (by clear * - hs4735; omega)
    have A4738 := loc2u (s 0 - q)
    have w4739 := Wc (s 0 - q) (s 0) (by ring)
    have w4740 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m0 m2 m5 m6 m7 hlast j1 j6 j7 p1 p5 p6 p7 p0 g1 g6 g7 w4721 l4724 hs4729 w4733 w4734 hs4735 l4736 l4737 w4740 A4738; rcases A4738 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4741 := L5 (0) (s 0 + q) (by clear * - hs4723; omega) (by clear * - m5 hs4723; omega)
    have l4742 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs4723; omega) (by clear * - hs4723; omega)
    have A4743 := loc2t (s 5 + q)
    have w4744 := Wc (s 5) (s 5 + q) (by ring)
    have w4745 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j6 j7 p5 p6 p7 p0 g6 g7 w4722 hs4723 l4742 w4744 w4745 A4743; rcases A4743 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4746 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4747 := loc2t (s 0 + q)
  have w4748 := Wc (s 0) (s 0 + q) (by ring)
  have w4749 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4750 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k3 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g7 w4748 w4749 A4747; rcases A4747 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4747
  have l4751 := L3 (0) (s 0 + q) (by clear * - hs4750; omega) (by clear * - m3 hs4750; omega)
  have l4752 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4750; omega) (by clear * - hs4750; omega)
  have A4753 := loc2t (s 3 + q)
  have w4754 := Wc (s 3) (s 3 + q) (by ring)
  have w4755 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m3 m4 m5 m6 j1 j2 j6 j7 p1 p2 p3 p6 p7 p0 g1 g2 g6 g7 w4748 w4749 hs4750 l4751 l4752 w4754 w4755 A4753; rcases A4753 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4756 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4757 := loc2t (s 0 + q)
  have w4758 := Wc (s 0) (s 0 + q) (by ring)
  have w4759 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4760 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g7 w4758 w4759 A4757; rcases A4757 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4757
  rcases hs4760 with hs4760 | hs4760
  ·
    have l4761 := L3 (0) (s 0 + q) (by clear * - hs4760; omega) (by clear * - m3 hs4760; omega)
    have l4762 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4760; omega) (by clear * - hs4760; omega)
    have A4763 := loc2t (s 3 + q)
    have w4764 := Wc (s 3) (s 3 + q) (by ring)
    have w4765 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs4766 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m3 m4 m5 m6 j1 j2 j5 p1 p2 p3 p5 p0 g1 g2 g5 w4758 w4759 hs4760 l4761 l4762 w4764 w4765 A4763; rcases A4763 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A4763
    have l4767 := L6 (0) (s 3 + q) (by clear * - hs4766; omega) (by clear * - m6 hs4766; omega)
    have l4768 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs4766; omega) (by clear * - hs4766; omega)
    have A4769 := loc2t (s 6 + q)
    have w4770 := Wc (s 6) (s 6 + q) (by ring)
    have w4771 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq2 m6 m7 hlast j1 j2 j4 j5 p1 p2 p4 p5 p6 g1 g2 g4 g5 hs4760 w4764 hs4766 l4767 w4770 w4771 A4769; rcases A4769 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l4772 := L6 (0) (s 0 + q) (by clear * - hs4760; omega) (by clear * - m6 hs4760; omega)
    have l4773 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs4760; omega) (by clear * - hs4760; omega)
    have A4774 := loc2t (s 3 + q)
    have w4775 := Wc (s 3) (s 3 + q) (by ring)
    have w4776 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j4 j5 p1 p2 p3 p4 p5 p0 g1 g2 g4 g5 w4758 w4759 hs4760 l4772 l4773 w4775 w4776 A4774; rcases A4774 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub4777 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A4778 := loc2t (s 0 + q)
  have w4779 := Wc (s 0) (s 0 + q) (by ring)
  have w4780 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs4781 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k3 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 g6 w4779 w4780 A4778; rcases A4778 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A4778
  have l4782 := L3 (0) (s 0 + q) (by clear * - hs4781; omega) (by clear * - m3 hs4781; omega)
  have l4783 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs4781; omega) (by clear * - hs4781; omega)
  have A4784 := loc2t (s 3 + q)
  have w4785 := Wc (s 3) (s 3 + q) (by ring)
  have w4786 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 j5 j7 p1 p2 p3 p5 p7 p0 g1 g2 g5 g7 w4779 w4780 hs4781 l4782 l4783 w4785 w4786 A4784; rcases A4784 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
