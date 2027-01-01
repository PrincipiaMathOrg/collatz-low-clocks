import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 8

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+----++-, -+----+++, -+---+---, -+---+--+, -+---+-+-, -+---+-++, -+---++--, -+---++-+, -+---+++-, -+---++++, -+--+----, -+--+---+ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub5192 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5193 := loc2t (s 6 + q)
  have w5194 := Wc (s 6) (s 6 + q) (by ring)
  have w5195 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs5196 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 k8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g7 w5194 w5195 A5193; rcases A5193 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5193
  rcases hs5196 with hs5196 | hs5196 | hs5196 | hs5196
  ·
    have l5197 := L8 (0) (s 6 + q) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
    have l5198 := L8 (0) (s 6 + q - 1) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
    have A5199 := loc2t (s 0 + q)
    have w5200 := Wc (s 0) (s 0 + q) (by ring)
    have w5201 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k8 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g7 w5195 hs5196 l5198 w5200 w5201 A5199; rcases A5199 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5202 := L0 (1) (s 6 + q) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
    have l5203 := L0 (1) (s 6 + q - 1) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
    have A5204 := loc2t (s 1 + q)
    have w5205 := Wc (s 1) (s 1 + q) (by ring)
    have w5206 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5207 : s 1 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g4 g5 g6 g7 w5194 w5195 hs5196 l5202 l5203 w5205 w5206 A5204; rcases A5204 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5204
    have l5208 := L7 (0) (s 1 + q) (by clear * - hs5207; omega) (by clear * - m7 hs5207; omega)
    have l5209 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs5207; omega) (by clear * - hs5207; omega)
    have A5210 := loc2t (s 7 + q)
    have w5211 := Wc (s 7) (s 7 + q) (by ring)
    have w5212 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 p2 p3 p4 p5 p6 g2 g3 g4 g5 w5195 hs5196 l5203 w5205 hs5207 l5208 w5211 A5210; rcases A5210 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5213 := L1 (1) (s 6 + q) (by clear * - hs5196; omega) (by clear * - m1 hs5196; omega)
    have l5214 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs5196; omega) (by clear * - hs5196; omega)
    have A5215 := loc2t (s 1 + q)
    have w5216 := Wc (s 1) (s 1 + q) (by ring)
    have w5217 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m6 m7 m8 hlast j2 j3 j4 j5 p1 p2 p3 p4 p5 p6 g2 g3 g4 g5 w5195 hs5196 l5214 w5216 w5217 A5215; rcases A5215 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5218 := L4 (1) (s 6 + q) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
    have l5219 := L4 (1) (s 6 + q - 1) (by clear * - hs5196; omega) (by clear * - hs5196; omega)
    have A5220 := loc2t (s 1 + q)
    have w5221 := Wc (s 1) (s 1 + q) (by ring)
    have w5222 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j2 j3 j4 j5 p2 p3 p4 p5 g2 g3 g4 g5 hs5196 w5221 A5220; rcases A5220 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5223 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5224 := loc2t (s 6 + q)
  have w5225 := Wc (s 6) (s 6 + q) (by ring)
  have w5226 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs5227 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 j6 j7 j8 p2 p3 p4 p5 p6 p7 p8 g2 g3 g4 g5 g6 g7 g8 w5225 w5226 A5224; rcases A5224 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5224
  rcases hs5227 with hs5227 | hs5227 | hs5227
  ·
    have l5228 := L0 (1) (s 6 + q) (by clear * - hs5227; omega) (by clear * - hs5227; omega)
    have l5229 := L0 (1) (s 6 + q - 1) (by clear * - hs5227; omega) (by clear * - hs5227; omega)
    have A5230 := loc2t (s 1 + q)
    have w5231 := Wc (s 1) (s 1 + q) (by ring)
    have w5232 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5233 : s 1 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g4 g5 g6 g7 w5225 w5226 hs5227 l5228 l5229 w5231 w5232 A5230; rcases A5230 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5230
    have l5234 := L7 (0) (s 1 + q) (by clear * - hs5233; omega) (by clear * - m7 hs5233; omega)
    have l5235 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs5233; omega) (by clear * - hs5233; omega)
    have A5236 := loc2t (s 0 + q)
    have w5237 := Wc (s 0) (s 0 + q) (by ring)
    have w5238 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m6 m7 m8 hlast j2 j3 j4 j5 j8 p2 p3 p4 p5 p6 p8 p0 g2 g3 g4 g5 g8 w5226 hs5227 l5229 w5231 l5234 w5237 w5238 A5236; rcases A5236 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5239 := L1 (1) (s 6 + q) (by clear * - hs5227; omega) (by clear * - m1 hs5227; omega)
    have l5240 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs5227; omega) (by clear * - hs5227; omega)
    have A5241 := loc2t (s 0 + q)
    have w5242 := Wc (s 0) (s 0 + q) (by ring)
    have w5243 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 j7 j8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g7 g8 w5225 w5226 hs5227 l5239 l5240 w5242 w5243 A5241; rcases A5241 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5244 := L4 (1) (s 6 + q) (by clear * - hs5227; omega) (by clear * - hs5227; omega)
    have l5245 := L4 (1) (s 6 + q - 1) (by clear * - hs5227; omega) (by clear * - hs5227; omega)
    have A5246 := loc2t (s 0 + q)
    have w5247 := Wc (s 0) (s 0 + q) (by ring)
    have w5248 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j6 j7 j8 p6 p7 p8 p0 g6 g7 g8 w5226 hs5227 l5245 w5248 A5246; rcases A5246 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5249 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5250 := loc2t (s 1 + q)
  have w5251 := Wc (s 1) (s 1 + q) (by ring)
  have w5252 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5253 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g4 g6 g7 g8 w5251 w5252 A5250; rcases A5250 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5250
  rcases hs5253 with hs5253 | hs5253 | hs5253
  ·
    have l5254 := L2 (0) (s 1 + q) (by clear * - hs5253; omega) (by clear * - hs5253; omega)
    have l5255 := L2 (0) (s 1 + q - 1) (by clear * - hs5253; omega) (by clear * - hs5253; omega)
    have A5256 := loc2t (s 4 + q)
    have w5257 := Wc (s 4) (s 4 + q) (by ring)
    have w5258 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5259 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j6 j7 j8 p1 p3 p4 p6 p7 p8 p0 g0 g1 g3 g4 g6 g7 g8 w5252 hs5253 l5255 w5257 A5256; rcases A5256 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5256
    have l5260 := L4 (0) (s 4 + q) (by clear * - hs5259; omega) (by clear * - hs5259; omega)
    have l5261 := L4 (0) (s 4 + q - 1) (by clear * - hs5259; omega) (by clear * - hs5259; omega)
    have A5262 := loc2t (s 3 + q)
    have w5263 := Wc (s 3) (s 3 + q) (by ring)
    have w5264 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m5 m6 m7 m8 hlast j3 j4 p4 g3 g4 hs5253 hs5259 w5264 A5262; rcases A5262 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5265 := L5 (0) (s 1 + q) (by clear * - hs5253; omega) (by clear * - m5 hs5253; omega)
    have l5266 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs5253; omega) (by clear * - hs5253; omega)
    have A5267 := loc2t (s 5 + q)
    have w5268 := Wc (s 5) (s 5 + q) (by ring)
    have w5269 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j6 j7 j8 p1 p5 p6 p7 p8 p0 g0 g6 g7 g8 w5252 hs5253 l5266 w5268 w5269 A5267; rcases A5267 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5270 := L8 (0) (s 1 + q) (by clear * - hs5253; omega) (by clear * - hs5253; omega)
    have l5271 := L8 (0) (s 1 + q - 1) (by clear * - hs5253; omega) (by clear * - hs5253; omega)
    have A5272 := loc2t (s 4 + q)
    have w5273 := Wc (s 4) (s 4 + q) (by ring)
    have w5274 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w5251 w5252 hs5253 l5270 l5271 w5273 A5272; rcases A5272 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5293 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs5279 : s 5 + q = (s 8 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w5277 := Wc (s 5) (s 5 + q) (by ring)
  have w5278 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have l5291 := L8 (0) (s 5 + q) (by clear * - hs5279; omega) (by clear * - m8 hlast hs5279; omega)
  have l5292 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs5279; omega) (by clear * - hs5279; omega)
  have A5294 := loc2u (s 8 - q)
  have w5295 := Wc (s 8 - q) (s 8) (by ring)
  have w5296 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
  have hs5297 : s 8 - q = (s 5 + 0 * K) := by clear * - hs5279; omega
  clear A5294
  have l5298 := L5 (0) (s 8 - q) (by clear * - hs5279; omega) (by clear * - m5 hs5279; omega)
  have l5299 := L4 (0) (s 8 - q - 1) (by clear * - m4 hs5279; omega) (by clear * - hs5279; omega)
  have A5300 := loc2t (s 1 + q)
  have w5301 := Wc (s 1) (s 1 + q) (by ring)
  have w5302 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5303 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j1 j2 j3 j4 j6 p2 p3 p4 p5 p6 g1 g2 g3 g4 g6 w5278 hs5279 l5292 w5301 w5302 A5300; rcases A5300 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5300
  rcases hs5303 with hs5303 | hs5303 | hs5303 | hs5303
  ·
    have l5304 := L2 (0) (s 1 + q) (by clear * - hs5303; omega) (by clear * - hs5303; omega)
    have l5305 := L2 (0) (s 1 + q - 1) (by clear * - hs5303; omega) (by clear * - hs5303; omega)
    have A5306 := loc2t (s 7 + q)
    have w5307 := Wc (s 7) (s 7 + q) (by ring)
    have w5308 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 p1 p3 p4 p5 p0 g0 g1 g3 g4 w5278 hs5279 l5292 w5302 hs5303 l5305 w5307 A5306; rcases A5306 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5309 := L5 (0) (s 1 + q) (by clear * - hs5303; omega) (by clear * - m5 hs5303; omega)
    have l5310 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs5303; omega) (by clear * - hs5303; omega)
    have A5311 := loc2t (s 8 + q)
    have w5312 := Wc (s 8) (s 8 + q) (by ring)
    have w5313 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs5314 : ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by clear * - hA m0 m5 m7 m8 hlast j2 j3 j4 p2 p3 p4 p5 p8 g2 g3 g4 w5277 w5278 hs5279 l5291 l5292 w5301 hs5303 l5309 w5312 w5313 A5311; rcases A5311 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5311
    have l5315 := L3 (1) (s 8 + q) (by clear * - hs5314; omega) (by clear * - hs5314; omega)
    have l5316 := L3 (1) (s 8 + q - 1) (by clear * - hs5314; omega) (by clear * - hs5314; omega)
    have A5317 := loc2u (s 1 - q)
    have w5318 := Wc (s 1 - q) (s 1) (by ring)
    have w5319 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m4 m8 hlast j0 j2 j3 j6 j7 p1 p2 p3 p6 p7 p0 g0 g2 g3 g6 g7 hs5279 w5312 hs5314 l5315 w5318 w5319 A5317; rcases A5317 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5320 := L5 (0) (s 1 + q) (by clear * - hs5303; omega) (by clear * - hs5303; omega)
    have l5321 := L5 (0) (s 1 + q - 1) (by clear * - hs5303; omega) (by clear * - hs5303; omega)
    have A5322 := loc2t (s 8 + q)
    have w5323 := Wc (s 8) (s 8 + q) (by ring)
    have w5324 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m6 m7 m8 hlast j0 j2 j3 j4 p1 p2 p3 p4 p5 p8 p0 g0 g2 g3 g4 w5278 hs5279 l5292 w5301 w5302 hs5303 l5320 l5321 w5323 w5324 A5322; rcases A5322 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5325 := L6 (0) (s 1 + q) (by clear * - hs5303; omega) (by clear * - hs5303; omega)
    have l5326 := L6 (0) (s 1 + q - 1) (by clear * - hs5303; omega) (by clear * - hs5303; omega)
    have A5327 := loc2t (s 2 + q)
    have w5328 := Wc (s 2) (s 2 + q) (by ring)
    have w5329 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5330 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j3 j4 p3 p4 p5 g3 g4 w5278 hs5279 l5292 hs5303 w5328 A5327; rcases A5327 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5327
    have l5331 := L6 (0) (s 2 + q) (by clear * - hs5330; omega) (by clear * - hs5330; omega)
    have l5332 := L6 (0) (s 2 + q - 1) (by clear * - hs5330; omega) (by clear * - hs5330; omega)
    have A5333 := loc2t (s 3 + q)
    have w5334 := Wc (s 3) (s 3 + q) (by ring)
    have w5335 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5336 : s 3 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j2 j3 j4 p3 p4 p5 g2 g3 g4 w5278 hs5279 l5292 hs5303 w5329 l5332 w5334 w5335 A5333; rcases A5333 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5333
    have l5337 := L7 (0) (s 3 + q) (by clear * - hs5336; omega) (by clear * - m3 m4 hs5279; omega)
    have l5338 := L6 (0) (s 3 + q - 1) (by clear * - m1 m2 hs5303; omega) (by clear * - hs5336; omega)
    have A5339 := loc2t (s 4 + q)
    have w5340 := Wc (s 4) (s 4 + q) (by ring)
    have w5341 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5342 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m3 m4 hs5279 hs5336; omega
    clear A5339
    have l5343 := L7 (0) (s 4 + q) (by clear * - hs5342; omega) (by clear * - hs5342; omega)
    have l5344 := L7 (0) (s 4 + q - 1) (by clear * - hs5342; omega) (by clear * - hs5342; omega)
    have A5345 := loc2t (s 6 + q)
    have w5346 := Wc (s 6) (s 6 + q) (by ring)
    have w5347 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5348 : s 6 + q = (s 0 + 1 * K) := by clear * - hq1 m0 m1 m2 m5 m8 hlast j0 j1 j2 j3 j4 j6 j7 k7 p1 p2 p3 p4 p5 p7 p0 g1 g2 g3 g4 g6 w5278 hs5279 l5292 w5301 w5302 hs5303 l5325 l5326 hs5336 hs5342 w5346 w5347 A5345; rcases A5345 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5345
    have l5349 := L0 (1) (s 6 + q) (by clear * - hs5348; omega) (by clear * - hq1 hs5303; omega)
    have l5350 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs5279; omega) (by clear * - hs5348; omega)
    have A5351 := loc2t (s 0 + q)
    have w5352 := Wc (s 0) (s 0 + q) (by ring)
    have w5353 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5354 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m5 j0 j2 j3 j4 j7 k7 p1 p2 p3 p4 p5 p7 g2 g3 g4 w5278 l5292 w5301 w5302 hs5303 l5325 l5326 hs5348 w5352 w5353 A5351; rcases A5351 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5351
    have l5355 := L2 (0) (s 0 + q) (by clear * - hs5354; omega) (by clear * - m2 hs5354; omega)
    have l5356 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs5354; omega) (by clear * - hs5354; omega)
    have A5357 := loc2t (s 7 + q)
    have w5358 := Wc (s 7) (s 7 + q) (by ring)
    have w5359 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m2 m5 m8 hlast j1 j3 j4 p1 p3 p4 p5 g1 g3 g4 w5278 hs5279 l5292 hs5303 hs5336 hs5342 w5352 hs5354 l5355 w5358 A5357; rcases A5357 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub5275 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5276 := loc2t (s 5 + q)
  have w5277 := Wc (s 5) (s 5 + q) (by ring)
  have w5278 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs5279 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 k3 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g5 g6 g7 w5277 w5278 A5276; rcases A5276 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5276
  rcases hs5279 with hs5279 | hs5279 | hs5279 | hs5279 | hs5279 | hs5279
  ·
    have l5280 := L6 (0) (s 5 + q) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have l5281 := L6 (0) (s 5 + q - 1) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have A5282 := loc2t (s 1 + q)
    have w5283 := Wc (s 1) (s 1 + q) (by ring)
    have w5284 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5285 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m7 m8 hlast j1 j2 j3 j4 p2 p3 p4 p5 g1 g2 g3 g4 w5277 w5278 hs5279 l5280 l5281 w5283 w5284 A5282; rcases A5282 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5282
    have l5286 := L2 (0) (s 1 + q) (by clear * - hs5285; omega) (by clear * - hs5285; omega)
    have l5287 := L2 (0) (s 1 + q - 1) (by clear * - hs5285; omega) (by clear * - hs5285; omega)
    have A5288 := loc2t (s 7 + q)
    have w5289 := Wc (s 7) (s 7 + q) (by ring)
    have w5290 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m3 m4 m5 m7 m8 hlast j1 j3 j4 p3 p4 p5 p7 g1 g3 g4 w5278 hs5279 l5281 w5284 hs5285 l5287 w5290 A5288; rcases A5288 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5291 := L8 (0) (s 5 + q) (by clear * - hs5279; omega) (by clear * - m8 hlast hs5279; omega)
    have l5292 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs5279; omega) (by clear * - hs5279; omega)
    exact sub5293 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs5279
  ·
    have l5360 := L8 (0) (s 5 + q) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have l5361 := L8 (0) (s 5 + q - 1) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have A5362 := loc2t (s 1 + q)
    have w5363 := Wc (s 1) (s 1 + q) (by ring)
    have w5364 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j0 j2 j3 j4 j5 j8 p1 p2 p3 p4 p5 p8 p0 g0 g2 g3 g4 g5 g8 w5277 w5278 hs5279 l5360 l5361 w5363 w5364 A5362; rcases A5362 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5365 := L0 (1) (s 5 + q) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have l5366 := L0 (1) (s 5 + q - 1) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have A5367 := loc2t (s 1 + q)
    have w5368 := Wc (s 1) (s 1 + q) (by ring)
    have w5369 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g4 g6 g7 w5277 w5278 hs5279 l5365 l5366 w5368 w5369 A5367; rcases A5367 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5370 := L1 (1) (s 5 + q) (by clear * - hs5279; omega) (by clear * - m1 hs5279; omega)
    have l5371 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs5279; omega) (by clear * - hs5279; omega)
    have A5372 := loc2t (s 1 + q)
    have w5373 := Wc (s 1) (s 1 + q) (by ring)
    have w5374 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 m8 hlast j2 j3 j4 p1 p2 p3 p4 p5 g2 g3 g4 w5278 hs5279 l5371 w5373 w5374 A5372; rcases A5372 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5375 := L3 (1) (s 5 + q) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have l5376 := L3 (1) (s 5 + q - 1) (by clear * - hs5279; omega) (by clear * - hs5279; omega)
    have A5377 := loc2t (s 1 + q)
    have w5378 := Wc (s 1) (s 1 + q) (by ring)
    have w5379 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j2 j3 p2 p3 p5 g2 g3 w5278 hs5279 l5376 w5378 A5377; rcases A5377 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5380 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5381 := loc2t (s 1 + q)
  have w5382 := Wc (s 1) (s 1 + q) (by ring)
  have w5383 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5384 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) ∨ s 1 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g0 g1 g2 g3 g4 g6 g8 w5382 w5383 A5381; rcases A5381 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5381
  rcases hs5384 with hs5384 | hs5384 | hs5384 | hs5384 | hs5384 | hs5384
  ·
    have l5385 := L2 (0) (s 1 + q) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have l5386 := L2 (0) (s 1 + q - 1) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have A5387 := loc2t (s 5 + q)
    have w5388 := Wc (s 5) (s 5 + q) (by ring)
    have w5389 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs5390 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j6 j8 k6 p1 p3 p4 p5 p6 p8 p0 g0 g1 g3 g4 g5 g8 w5383 hs5384 l5386 w5388 w5389 A5387; rcases A5387 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5387
    have l5391 := L6 (0) (s 5 + q) (by clear * - hs5390; omega) (by clear * - hs5390; omega)
    have l5392 := L6 (0) (s 5 + q - 1) (by clear * - hs5390; omega) (by clear * - hs5390; omega)
    have A5393 := loc2t (s 6 + q)
    have w5394 := Wc (s 6) (s 6 + q) (by ring)
    have w5395 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5396 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m7 m8 hlast j0 j1 j3 j4 j7 p1 p3 p4 p5 p7 p0 g0 g1 g3 g4 g7 w5383 hs5384 l5386 w5389 hs5390 l5392 w5394 A5393; rcases A5393 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5393
    have l5397 := L6 (0) (s 6 + q) (by clear * - hs5396; omega) (by clear * - hs5396; omega)
    have l5398 := L6 (0) (s 6 + q - 1) (by clear * - hs5396; omega) (by clear * - hs5396; omega)
    have A5399 := loc2t (s 3 + q)
    have w5400 := Wc (s 3) (s 3 + q) (by ring)
    have w5401 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m7 m8 hlast j3 j4 p4 p5 g3 g4 hs5384 w5389 l5392 hs5396 w5401 A5399; rcases A5399 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5402 := L5 (0) (s 1 + q) (by clear * - hs5384; omega) (by clear * - m5 hs5384; omega)
    have l5403 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs5384; omega) (by clear * - hs5384; omega)
    have A5404 := loc2t (s 5 + q)
    have w5405 := Wc (s 5) (s 5 + q) (by ring)
    have w5406 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs5407 : s 5 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m5 m6 m7 m8 hlast j2 j3 j4 j8 p1 p2 p3 p4 p5 p8 g2 g3 g4 g8 w5382 w5383 hs5384 l5402 l5403 w5405 w5406 A5404; rcases A5404 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5404
    have l5408 := L7 (0) (s 5 + q) (by clear * - hs5407; omega) (by clear * - m7 hs5407; omega)
    have l5409 := L6 (0) (s 5 + q - 1) (by clear * - m6 hs5407; omega) (by clear * - hs5407; omega)
    have A5410 := loc2t (s 0 + q)
    have w5411 := Wc (s 0) (s 0 + q) (by ring)
    have w5412 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5413 : s 0 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j2 j3 j4 j6 j8 k6 p2 p3 p4 p5 p6 p8 p0 g2 g3 g4 g8 w5382 hs5384 l5402 w5405 w5406 hs5407 l5408 l5409 w5411 w5412 A5410; rcases A5410 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5410
    have l5414 := L4 (0) (s 0 + q) (by clear * - hs5413; omega) (by clear * - m0 hs5384; omega)
    have l5415 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs5413; omega) (by clear * - hs5413; omega)
    have A5416 := loc2t (s 2 + q)
    have w5417 := Wc (s 2) (s 2 + q) (by ring)
    have w5418 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5419 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j3 j4 p3 p4 p5 g3 g4 hs5384 w5406 hs5407 l5409 w5417 A5416; rcases A5416 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5416
    have l5420 := L5 (0) (s 2 + q) (by clear * - hs5419; omega) (by clear * - hs5419; omega)
    have l5421 := L5 (0) (s 2 + q - 1) (by clear * - hs5419; omega) (by clear * - hs5419; omega)
    have A5422 := loc2t (s 3 + q)
    have w5423 := Wc (s 3) (s 3 + q) (by ring)
    have w5424 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5425 : s 3 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m7 m8 hlast j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 w5382 hs5384 l5402 w5406 hs5407 l5409 hs5413 w5423 w5424 A5422; rcases A5422 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5422
    have l5426 := L6 (0) (s 3 + q) (by clear * - hs5425; omega) (by clear * - m3 m4 hs5407; omega)
    have l5427 := L5 (0) (s 3 + q - 1) (by clear * - m2 hs5419; omega) (by clear * - hs5425; omega)
    have A5428 := loc2t (s 4 + q)
    have w5429 := Wc (s 4) (s 4 + q) (by ring)
    have w5430 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5431 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m3 m4 hs5407 hs5425; omega
    clear A5428
    have l5432 := L6 (0) (s 4 + q) (by clear * - hs5431; omega) (by clear * - hs5431; omega)
    have l5433 := L6 (0) (s 4 + q - 1) (by clear * - hs5431; omega) (by clear * - hs5431; omega)
    have A5434 := loc2t (s 6 + q)
    have w5435 := Wc (s 6) (s 6 + q) (by ring)
    have w5436 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5437 : s 6 + q = (s 0 + 1 * K) := by clear * - m0 m7 m8 hlast j0 j2 j3 j4 j6 k6 p1 p2 p3 p4 p5 p6 p0 g2 g3 g4 w5382 w5383 hs5384 l5402 l5403 w5406 hs5407 l5409 hs5419 hs5425 hs5431 w5435 w5436 A5434; rcases A5434 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5434
    have l5438 := L0 (1) (s 6 + q) (by clear * - hs5437; omega) (by clear * - m0 hs5437; omega)
    have l5439 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs5437; omega) (by clear * - hs5437; omega)
    have A5440 := loc2t (s 7 + q)
    have w5441 := Wc (s 7) (s 7 + q) (by ring)
    have w5442 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m0 j0 j2 j3 j4 j6 j8 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g8 w5382 w5383 hs5384 l5402 l5403 w5406 hs5407 l5409 hs5419 hs5437 w5441 w5442 A5440; rcases A5440 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5443 := L5 (0) (s 1 + q) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have l5444 := L5 (0) (s 1 + q - 1) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have A5445 := loc2t (s 4 + q)
    have w5446 := Wc (s 4) (s 4 + q) (by ring)
    have w5447 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5448 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j2 j3 j4 j8 p1 p2 p3 p4 p8 p0 g0 g2 g3 g4 g8 w5382 w5383 hs5384 l5443 l5444 w5446 w5447 A5445; rcases A5445 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5445
    have l5449 := L6 (0) (s 4 + q) (by clear * - hs5448; omega) (by clear * - hs5448; omega)
    have l5450 := L6 (0) (s 4 + q - 1) (by clear * - hs5448; omega) (by clear * - hs5448; omega)
    have A5451 := loc2t (s 0 + q)
    have w5452 := Wc (s 0) (s 0 + q) (by ring)
    have w5453 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5454 : s 0 + q = (s 2 + 0 * K) := by clear * - hq2 m0 m7 m8 hlast j0 j2 j3 j4 j6 k6 p1 p2 p3 p4 p6 g2 g3 g4 w5382 w5383 hs5384 l5443 l5444 w5446 hs5448 l5449 w5452 w5453 A5451; rcases A5451 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5451
    have l5455 := L2 (0) (s 0 + q) (by clear * - hs5454; omega) (by clear * - m2 hs5454; omega)
    have l5456 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs5454; omega) (by clear * - hs5454; omega)
    have A5457 := loc2t (s 2 + q)
    have w5458 := Wc (s 2) (s 2 + q) (by ring)
    have w5459 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5460 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j3 j4 p3 p4 g3 g4 hs5384 w5446 hs5448 l5449 w5458 A5457; rcases A5457 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5457
    have l5461 := L5 (0) (s 2 + q) (by clear * - hs5460; omega) (by clear * - hs5460; omega)
    have l5462 := L5 (0) (s 2 + q - 1) (by clear * - hs5460; omega) (by clear * - hs5460; omega)
    have A5463 := loc2t (s 3 + q)
    have w5464 := Wc (s 3) (s 3 + q) (by ring)
    have w5465 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5466 : s 3 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j1 j3 j4 p1 p3 p4 g1 g3 g4 w5382 hs5384 l5443 w5446 hs5448 l5449 w5452 l5455 w5464 w5465 A5463; rcases A5463 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5463
    have l5467 := L6 (0) (s 3 + q) (by clear * - hs5466; omega) (by clear * - m3 hs5448; omega)
    have l5468 := L5 (0) (s 3 + q - 1) (by clear * - m1 m2 hs5384; omega) (by clear * - hs5466; omega)
    have A5469 := loc2t (s 5 + q)
    have w5470 := Wc (s 5) (s 5 + q) (by ring)
    have w5471 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m0 m4 m7 m8 hlast j0 j1 j3 j4 j6 j8 k6 p1 p3 p4 p5 p6 p8 p0 g1 g3 g4 g8 w5382 hs5384 l5443 w5446 hs5448 l5449 w5452 l5455 w5470 w5471 A5469; rcases A5469 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5472 := L6 (0) (s 1 + q) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have l5473 := L6 (0) (s 1 + q - 1) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have A5474 := loc2t (s 4 + q)
    have w5475 := Wc (s 4) (s 4 + q) (by ring)
    have w5476 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j2 j3 j4 j7 p1 p2 p3 p4 p7 p0 g0 g2 g3 g4 g7 w5382 w5383 hs5384 l5472 l5473 w5475 A5474; rcases A5474 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5477 := L7 (0) (s 1 + q) (by clear * - hs5384; omega) (by clear * - m7 hs5384; omega)
    have l5478 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs5384; omega) (by clear * - hs5384; omega)
    have A5479 := loc2t (s 7 + q)
    have w5480 := Wc (s 7) (s 7 + q) (by ring)
    have w5481 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs5482 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j7 j8 p8 p0 g0 g7 g8 hs5384 w5480 w5481 A5479; rcases A5479 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5479
    have l5483 := L8 (0) (s 7 + q) (by clear * - hs5482; omega) (by clear * - hs5482; omega)
    have l5484 := L8 (0) (s 7 + q - 1) (by clear * - hs5482; omega) (by clear * - hs5482; omega)
    have A5485 := loc2t (s 4 + q)
    have w5486 := Wc (s 4) (s 4 + q) (by ring)
    have w5487 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p2 p3 p4 g2 g3 g4 w5382 hs5384 l5477 w5480 hs5482 l5483 w5486 A5485; rcases A5485 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5488 := L8 (0) (s 1 + q) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have l5489 := L8 (0) (s 1 + q - 1) (by clear * - hs5384; omega) (by clear * - hs5384; omega)
    have A5490 := loc2t (s 4 + q)
    have w5491 := Wc (s 4) (s 4 + q) (by ring)
    have w5492 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w5382 w5383 hs5384 l5488 l5489 w5491 A5490; rcases A5490 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5493 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5494 := loc2t (s 0 + q)
  have w5495 := Wc (s 0) (s 0 + q) (by ring)
  have w5496 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5497 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j4 j5 j6 j7 j8 k4 k6 p1 p4 p5 p6 p7 p8 p0 g1 g5 g7 g8 w5495 w5496 A5494; rcases A5494 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5494
  rcases hs5497 with hs5497 | hs5497 | hs5497 | hs5497 | hs5497 | hs5497 | hs5497
  ·
    have l5498 := L0 (0) (s 0 + q) (by clear * - hs5497; omega) (by clear * - hs5497; omega)
    have l5499 := L0 (0) (s 0 + q - 1) (by clear * - hs5497; omega) (by clear * - hs5497; omega)
    have A5500 := loc2t (s 6 + q)
    have w5501 := Wc (s 6) (s 6 + q) (by ring)
    have w5502 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5503 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j7 j8 p7 p8 p0 g7 g8 w5496 hs5497 l5499 w5501 A5500; rcases A5500 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5500
    have l5504 := L6 (0) (s 6 + q) (by clear * - hs5497; omega) (by clear * - hs5503; omega)
    have l5505 := L6 (0) (s 6 + q - 1) (by clear * - hs5497; omega) (by clear * - hs5503; omega)
    have A5506 := loc2t (s 1 + q)
    have w5507 := Wc (s 1) (s 1 + q) (by ring)
    have w5508 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m5 m7 m8 hlast j7 j8 p1 p7 p8 p0 g7 g8 w5496 hs5497 l5499 hs5503 w5508 A5506; rcases A5506 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5509 := L2 (0) (s 0 + q) (by clear * - hs5497; omega) (by clear * - m2 hs5497; omega)
    have l5510 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs5497; omega) (by clear * - hs5497; omega)
    have A5511 := loc2u (s 2 - q)
    have w5512 := Wc (s 2 - q) (s 2) (by ring)
    have w5513 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs5514 : s 2 - q = (s 0 + 0 * K) := by clear * - hs5497; omega
    clear A5511
    have l5515 := L0 (0) (s 2 - q) (by clear * - hs5497; omega) (by clear * - m0 hs5497; omega)
    have l5516 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs5497; omega) (by clear * - hs5497; omega)
    have A5517 := loc2u (s 5 - q)
    have w5518 := Wc (s 5 - q) (s 5) (by ring)
    have w5519 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs5520 : ((s 3 + 0 * K) < s 5 - q ∧ s 5 - q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 j5 p1 p3 p4 p5 g1 g3 g4 g5 w5495 hs5497 l5509 w5518 w5519 A5517; rcases A5517 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5517
    have l5521 := L3 (0) (s 5 - q) (by clear * - hs5520; omega) (by clear * - hs5520; omega)
    have l5522 := L3 (0) (s 5 - q - 1) (by clear * - hs5520; omega) (by clear * - hs5520; omega)
    have A5523 := loc2t (s 1 + q)
    have w5524 := Wc (s 1) (s 1 + q) (by ring)
    have w5525 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5526 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j1 j3 j4 p1 p3 p4 g1 g3 g4 w5495 l5509 hs5520 w5524 w5525 A5523; rcases A5523 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5523
    have l5527 := L2 (0) (s 1 + q) (by clear * - hs5526; omega) (by clear * - hs5526; omega)
    have l5528 := L2 (0) (s 1 + q - 1) (by clear * - hs5526; omega) (by clear * - hs5526; omega)
    have A5529 := loc2t (s 2 + q)
    have w5530 := Wc (s 2) (s 2 + q) (by ring)
    have w5531 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hA m5 m6 m7 m8 hlast j1 j3 j4 p1 p2 p3 p4 g1 g3 g4 w5495 hs5497 l5509 hs5520 hs5526 w5531 A5529; rcases A5529 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5532 := L2 (0) (s 0 + q) (by clear * - hs5497; omega) (by clear * - hs5497; omega)
    have l5533 := L2 (0) (s 0 + q - 1) (by clear * - hs5497; omega) (by clear * - hs5497; omega)
    have A5534 := loc2t (s 6 + q)
    have w5535 := Wc (s 6) (s 6 + q) (by ring)
    have w5536 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5537 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m3 m4 m5 m6 m7 m8 hlast j2 j7 j8 p2 p7 p8 p0 g2 g7 g8 w5495 w5496 hs5497 l5532 l5533 w5535 A5534; rcases A5534 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5534
    have l5538 := L6 (0) (s 6 + q) (by clear * - hs5537; omega) (by clear * - hs5537; omega)
    have l5539 := L6 (0) (s 6 + q - 1) (by clear * - hs5537; omega) (by clear * - hs5537; omega)
    have A5540 := loc2t (s 1 + q)
    have w5541 := Wc (s 1) (s 1 + q) (by ring)
    have w5542 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5543 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m3 m4 m5 m7 m8 hlast j0 j1 j3 j4 j6 j7 j8 k6 p1 p3 p4 p6 p7 p8 p0 g1 g3 g4 g7 g8 w5495 w5496 hs5497 l5532 l5533 hs5537 w5541 A5540; rcases A5540 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5540
    have l5544 := L2 (0) (s 1 + q) (by clear * - hs5543; omega) (by clear * - hs5543; omega)
    have l5545 := L2 (0) (s 1 + q - 1) (by clear * - hs5543; omega) (by clear * - hs5543; omega)
    have A5546 := loc2t (s 3 + q)
    have w5547 := Wc (s 3) (s 3 + q) (by ring)
    have w5548 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m4 m5 m7 m8 hlast j7 j8 p3 p7 p8 p0 g7 g8 w5496 hs5497 l5533 hs5537 w5548 A5546; rcases A5546 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5549 := L3 (0) (s 0 + q) (by clear * - hs5497; omega) (by clear * - m3 hs5497; omega)
    have l5550 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5497; omega) (by clear * - hs5497; omega)
    have A5551 := loc2t (s 7 + q)
    have w5552 := Wc (s 7) (s 7 + q) (by ring)
    have w5553 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs5554 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j7 j8 p2 p8 p0 g2 g7 g8 w5496 hs5497 l5550 w5552 w5553 A5551; rcases A5551 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5551
    have l5555 := L0 (1) (s 7 + q) (by clear * - hs5554; omega) (by clear * - hs5554; omega)
    have l5556 := L0 (1) (s 7 + q - 1) (by clear * - hs5554; omega) (by clear * - hs5554; omega)
    have A5557 := loc2u (s 0 - q)
    have w5558 := Wc (s 0 - q) (s 0) (by ring)
    have w5559 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs5560 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m1 m2 m3 m4 m5 j4 j7 j8 p4 p8 p0 g4 g7 g8 w5495 hs5497 l5549 w5553 hs5554 l5556 w5558 w5559 A5557; rcases A5557 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5557
    have l5561 := L6 (-1) (s 0 - q) (by clear * - hs5560; omega) (by clear * - hs5554; omega)
    have l5562 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs5560; omega) (by clear * - hs5560; omega)
    have A5563 := loc2t (s 3 + q)
    have w5564 := Wc (s 3) (s 3 + q) (by ring)
    have w5565 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5566 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m7 j7 j8 p3 p7 p8 p0 g7 g8 w5495 w5496 hs5497 l5549 l5550 w5553 hs5554 l5556 hs5560 w5564 w5565 A5563; rcases A5563 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5563
    have l5567 := L7 (0) (s 3 + q) (by clear * - hs5566; omega) (by clear * - hs5566; omega)
    have l5568 := L7 (0) (s 3 + q - 1) (by clear * - hs5566; omega) (by clear * - hs5566; omega)
    have A5569 := loc2t (s 1 + q)
    have w5570 := Wc (s 1) (s 1 + q) (by ring)
    have w5571 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5572 : s 1 + q = (s 5 + 0 * K) := by clear * - m1 m2 m3 m4 m5 j2 j4 j7 j8 p1 p2 p4 p7 p8 p0 g2 g4 g7 g8 w5496 l5550 w5553 hs5554 l5556 hs5560 hs5566 w5570 w5571 A5569; rcases A5569 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5569
    have l5573 := L5 (0) (s 1 + q) (by clear * - hs5572; omega) (by clear * - m5 hs5572; omega)
    have l5574 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs5572; omega) (by clear * - hs5572; omega)
    have A5575 := loc2t (s 2 + q)
    have w5576 := Wc (s 2) (s 2 + q) (by ring)
    have w5577 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5578 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m5 j2 j3 j4 j7 p3 p4 p7 g2 g3 g4 g7 hs5497 hs5554 hs5560 w5564 hs5566 l5567 hs5572 w5576 w5577 A5575; rcases A5575 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5575
    have l5579 := L5 (0) (s 2 + q) (by clear * - hs5578; omega) (by clear * - hs5578; omega)
    have l5580 := L5 (0) (s 2 + q - 1) (by clear * - hs5578; omega) (by clear * - hs5578; omega)
    have A5581 := loc2t (s 4 + q)
    have w5582 := Wc (s 4) (s 4 + q) (by ring)
    have w5583 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m3 m4 j0 j2 j3 j4 j6 j7 k6 p2 p3 p4 p6 p7 p0 g2 g3 g4 g7 w5495 w5496 hs5497 l5549 l5550 w5552 hs5554 l5555 hs5560 w5570 l5573 hs5578 w5582 A5581; rcases A5581 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5584 := L4 (0) (s 0 + q) (by clear * - hs5497; omega) (by clear * - m4 hs5497; omega)
    have l5585 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs5497; omega) (by clear * - hs5497; omega)
    have A5586 := loc2t (s 1 + q)
    have w5587 := Wc (s 1) (s 1 + q) (by ring)
    have w5588 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5589 : s 1 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j2 j3 j7 j8 k4 p1 p2 p3 p7 p8 p0 g2 g3 g4 g7 g8 w5496 hs5497 l5585 w5587 w5588 A5586; rcases A5586 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5586
    have l5590 := L5 (0) (s 1 + q) (by clear * - hs5589; omega) (by clear * - m5 hs5589; omega)
    have l5591 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs5497; omega) (by clear * - hs5589; omega)
    have A5592 := loc2t (s 2 + q)
    have w5593 := Wc (s 2) (s 2 + q) (by ring)
    have w5594 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5595 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j2 j3 j6 j7 j8 k6 p2 p3 p6 p7 p8 p0 g2 g3 g7 g8 w5495 w5496 hs5497 l5584 l5585 w5587 l5590 w5593 w5594 A5592; rcases A5592 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5592
    have l5596 := L5 (0) (s 2 + q) (by clear * - hs5595; omega) (by clear * - hs5595; omega)
    have l5597 := L5 (0) (s 2 + q - 1) (by clear * - hs5595; omega) (by clear * - hs5595; omega)
    have A5598 := loc2t (s 3 + q)
    have w5599 := Wc (s 3) (s 3 + q) (by ring)
    have w5600 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs5601 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 j2 j3 j7 j8 p2 p3 p7 p8 p0 g2 g3 g7 g8 w5496 hs5497 l5585 w5587 l5590 hs5595 w5599 w5600 A5598; rcases A5598 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5598
    have l5602 := L8 (0) (s 3 + q) (by clear * - hs5601; omega) (by clear * - hs5601; omega)
    have l5603 := L8 (0) (s 3 + q - 1) (by clear * - hs5601; omega) (by clear * - hs5601; omega)
    have A5604 := loc2t (s 4 + q)
    have w5605 := Wc (s 4) (s 4 + q) (by ring)
    have w5606 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m6 m7 j0 j2 j3 j6 j7 j8 k6 p2 p3 p4 p6 p7 p8 p0 g2 g3 g7 g8 w5495 w5496 hs5497 l5584 l5585 w5587 l5590 hs5595 hs5601 w5605 w5606 A5604; rcases A5604 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5607 := L6 (0) (s 0 + q) (by clear * - hs5497; omega) (by clear * - m6 hs5497; omega)
    have l5608 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs5497; omega) (by clear * - hs5497; omega)
    have A5609 := loc2t (s 6 + q)
    have w5610 := Wc (s 6) (s 6 + q) (by ring)
    have w5611 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w5496 hs5497 l5608 w5610 w5611 A5609; rcases A5609 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5612 := L8 (0) (s 0 + q) (by clear * - hs5497; omega) (by clear * - hs5497; omega)
    have l5613 := L8 (0) (s 0 + q - 1) (by clear * - hs5497; omega) (by clear * - hs5497; omega)
    have A5614 := loc2t (s 1 + q)
    have w5615 := Wc (s 1) (s 1 + q) (by ring)
    have w5616 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5617 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs5497; omega
    clear A5614
    have l5618 := L8 (0) (s 1 + q) (by clear * - hs5617; omega) (by clear * - hs5617; omega)
    have l5619 := L8 (0) (s 1 + q - 1) (by clear * - hs5617; omega) (by clear * - hs5617; omega)
    have A5620 := loc2t (s 2 + q)
    have w5621 := Wc (s 2) (s 2 + q) (by ring)
    have w5622 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5623 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hs5497; omega
    clear A5620
    have l5624 := L8 (0) (s 2 + q) (by clear * - hs5623; omega) (by clear * - hs5623; omega)
    have l5625 := L8 (0) (s 2 + q - 1) (by clear * - hs5623; omega) (by clear * - hs5623; omega)
    have A5626 := loc2t (s 3 + q)
    have w5627 := Wc (s 3) (s 3 + q) (by ring)
    have w5628 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 p2 p3 g2 g3 hs5497 w5615 l5618 w5627 A5626; rcases A5626 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5629 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5630 := loc2t (s 1 + q)
  have w5631 := Wc (s 1) (s 1 + q) (by ring)
  have w5632 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5633 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j7 j8 p1 p2 p3 p4 p7 p8 p0 g0 g1 g2 g3 g4 g7 g8 w5631 w5632 A5630; rcases A5630 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5630
  rcases hs5633 with hs5633 | hs5633 | hs5633 | hs5633 | hs5633
  ·
    have l5634 := L2 (0) (s 1 + q) (by clear * - hs5633; omega) (by clear * - hs5633; omega)
    have l5635 := L2 (0) (s 1 + q - 1) (by clear * - hs5633; omega) (by clear * - hs5633; omega)
    have A5636 := loc2t (s 4 + q)
    have w5637 := Wc (s 4) (s 4 + q) (by ring)
    have w5638 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5639 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j3 j4 j5 j7 j8 p1 p3 p4 p5 p7 p8 p0 g0 g1 g3 g4 g5 g7 g8 w5632 hs5633 l5635 w5637 A5636; rcases A5636 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5636
    have l5640 := L4 (0) (s 4 + q) (by clear * - hs5639; omega) (by clear * - hs5639; omega)
    have l5641 := L4 (0) (s 4 + q - 1) (by clear * - hs5639; omega) (by clear * - hs5639; omega)
    have A5642 := loc2t (s 3 + q)
    have w5643 := Wc (s 3) (s 3 + q) (by ring)
    have w5644 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m3 m5 m6 m7 m8 hlast j3 j4 p4 g3 g4 hs5633 hs5639 w5644 A5642; rcases A5642 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5645 := L5 (0) (s 1 + q) (by clear * - hs5633; omega) (by clear * - m5 hs5633; omega)
    have l5646 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs5633; omega) (by clear * - hs5633; omega)
    have A5647 := loc2t (s 5 + q)
    have w5648 := Wc (s 5) (s 5 + q) (by ring)
    have w5649 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m0 m5 m6 m7 m8 hlast j2 j3 j4 j6 j8 p1 p2 p3 p4 p5 p6 p8 g2 g3 g4 g6 g8 w5631 w5632 hs5633 l5645 l5646 w5648 w5649 A5647; rcases A5647 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5650 := L5 (0) (s 1 + q) (by clear * - hs5633; omega) (by clear * - hs5633; omega)
    have l5651 := L5 (0) (s 1 + q - 1) (by clear * - hs5633; omega) (by clear * - hs5633; omega)
    have A5652 := loc2t (s 4 + q)
    have w5653 := Wc (s 4) (s 4 + q) (by ring)
    have w5654 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m6 m7 m8 hlast j0 j2 j3 j4 j7 j8 p1 p2 p3 p4 p7 p8 p0 g0 g2 g3 g4 g7 g8 w5631 w5632 hs5633 l5650 l5651 w5653 A5652; rcases A5652 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5655 := L6 (0) (s 1 + q) (by clear * - hs5633; omega) (by clear * - m6 hs5633; omega)
    have l5656 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs5633; omega) (by clear * - hs5633; omega)
    have A5657 := loc2t (s 5 + q)
    have w5658 := Wc (s 5) (s 5 + q) (by ring)
    have w5659 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs5660 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j5 j7 j8 p1 p7 p8 p0 g0 g5 g7 g8 w5632 hs5633 l5656 w5659 A5657; rcases A5657 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5657
    have l5661 := L0 (1) (s 5 + q) (by clear * - hs5660; omega) (by clear * - hs5660; omega)
    have l5662 := L0 (1) (s 5 + q - 1) (by clear * - hs5660; omega) (by clear * - hs5660; omega)
    have A5663 := loc2t (s 6 + q)
    have w5664 := Wc (s 6) (s 6 + q) (by ring)
    have w5665 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j7 j8 p7 p8 p0 g0 g7 g8 hs5633 hs5660 w5664 A5663; rcases A5663 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5666 := L8 (0) (s 1 + q) (by clear * - hs5633; omega) (by clear * - hs5633; omega)
    have l5667 := L8 (0) (s 1 + q - 1) (by clear * - hs5633; omega) (by clear * - hs5633; omega)
    have A5668 := loc2t (s 4 + q)
    have w5669 := Wc (s 4) (s 4 + q) (by ring)
    have w5670 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j2 j3 j4 p1 p2 p3 p4 g2 g3 g4 w5631 w5632 hs5633 l5666 l5667 w5669 A5668; rcases A5668 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5671 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5672 := loc2t (s 5 + q)
  have w5673 := Wc (s 5) (s 5 + q) (by ring)
  have w5674 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs5675 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) ∨ s 5 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 k7 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g8 w5673 w5674 A5672; rcases A5672 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5672
  rcases hs5675 with hs5675 | hs5675 | hs5675 | hs5675 | hs5675 | hs5675
  ·
    have l5676 := L7 (0) (s 5 + q) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have l5677 := L7 (0) (s 5 + q - 1) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have A5678 := loc2u (s 0 - q)
    have w5679 := Wc (s 0 - q) (s 0) (by ring)
    have w5680 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs5681 : s 0 - q = (s 7 - 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j5 j6 j7 k7 p6 p7 p0 g5 g6 w5674 hs5675 l5677 w5679 w5680 A5678; rcases A5678 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5678
    have l5682 := L7 (-1) (s 0 - q) (by clear * - hs5681; omega) (by clear * - hs5675 hs5681; omega)
    have l5683 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs5681; omega) (by clear * - hs5681; omega)
    have A5684 := loc2t (s 1 + q)
    have w5685 := Wc (s 1) (s 1 + q) (by ring)
    have w5686 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5687 : s 1 + q = (s 6 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j0 j2 j3 j4 j7 k7 p1 p2 p3 p4 p5 p7 g2 g3 g4 w5673 w5674 hs5675 l5676 l5677 w5680 l5683 w5685 w5686 A5684; rcases A5684 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5684
    have l5688 := L6 (0) (s 1 + q) (by clear * - hs5687; omega) (by clear * - m6 hs5687; omega)
    have l5689 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs5687; omega) (by clear * - hs5687; omega)
    have A5690 := loc2t (s 0 + q)
    have w5691 := Wc (s 0) (s 0 + q) (by ring)
    have w5692 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5693 : s 0 + q = (s 3 + 0 * K) := by clear * - hA m0 m1 m6 m8 hlast j0 j2 j3 j4 j5 j7 k7 p1 p2 p3 p4 p5 p7 g2 g3 g4 g5 w5674 hs5675 l5677 w5679 l5682 w5685 w5686 hs5687 l5688 l5689 w5691 w5692 A5690; rcases A5690 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5690
    have l5694 := L3 (0) (s 0 + q) (by clear * - hs5693; omega) (by clear * - m3 hs5693; omega)
    have l5695 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5693; omega) (by clear * - hs5693; omega)
    have A5696 := loc2t (s 2 + q)
    have w5697 := Wc (s 2) (s 2 + q) (by ring)
    have w5698 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5699 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j3 j4 p3 p4 p5 g3 g4 w5674 hs5675 l5677 hs5687 w5697 A5696; rcases A5696 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5696
    have l5700 := L6 (0) (s 2 + q) (by clear * - hs5699; omega) (by clear * - hs5699; omega)
    have l5701 := L6 (0) (s 2 + q - 1) (by clear * - hs5699; omega) (by clear * - hs5699; omega)
    have A5702 := loc2t (s 3 + q)
    have w5703 := Wc (s 3) (s 3 + q) (by ring)
    have w5704 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m3 m4 m5 j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 w5674 hs5675 l5677 hs5681 hs5693 hs5699 w5703 w5704 A5702; rcases A5702 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5705 := L8 (0) (s 5 + q) (by clear * - hs5675; omega) (by clear * - m8 hlast hs5675; omega)
    have l5706 := L7 (0) (s 5 + q - 1) (by clear * - m7 hs5675; omega) (by clear * - hs5675; omega)
    have A5707 := loc2t (s 1 + q)
    have w5708 := Wc (s 1) (s 1 + q) (by ring)
    have w5709 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5710 : s 1 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m8 hlast j0 j2 j3 j4 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g6 w5673 w5674 hs5675 l5705 l5706 w5708 w5709 A5707; rcases A5707 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5707
    have l5711 := L5 (0) (s 1 + q) (by clear * - hs5710; omega) (by clear * - m5 hs5710; omega)
    have l5712 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs5710; omega) (by clear * - hs5710; omega)
    have A5713 := loc2t (s 0 + q)
    have w5714 := Wc (s 0) (s 0 + q) (by ring)
    have w5715 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m5 m6 m7 m8 hlast j0 j2 j3 j4 j6 j7 k7 p2 p3 p4 p5 p6 p7 g2 g3 g4 g6 w5674 l5706 w5708 hs5710 l5711 w5714 w5715 A5713; rcases A5713 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5716 := L8 (0) (s 5 + q) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have l5717 := L8 (0) (s 5 + q - 1) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have A5718 := loc2t (s 0 + q)
    have w5719 := Wc (s 0) (s 0 + q) (by ring)
    have w5720 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k7 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g8 w5674 hs5675 l5717 w5719 w5720 A5718; rcases A5718 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5721 := L0 (1) (s 5 + q) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have l5722 := L0 (1) (s 5 + q - 1) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have A5723 := loc2t (s 0 + q)
    have w5724 := Wc (s 0) (s 0 + q) (by ring)
    have w5725 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5726 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m1 m2 m5 m6 m7 m8 hlast j0 j3 j4 j5 j6 j7 j8 k7 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g8 w5673 w5674 hs5675 l5721 l5722 w5724 w5725 A5723; rcases A5723 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5723
    rcases hs5726 with hs5726 | hs5726
    ·
      have l5727 := L3 (0) (s 0 + q) (by clear * - hs5726; omega) (by clear * - m3 hs5726; omega)
      have l5728 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5726; omega) (by clear * - hs5726; omega)
      have A5729 := loc2u (s 0 - q)
      have w5730 := Wc (s 0 - q) (s 0) (by ring)
      have w5731 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      exfalso; (clear * - hq1 m1 m2 m5 m6 m7 j0 j4 j5 j6 j7 j8 k4 k7 p4 p5 p6 p7 p8 p0 g4 g5 g6 g8 hs5675 w5724 hs5726 l5727 w5731 A5729; rcases A5729 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l5732 := L4 (0) (s 0 + q) (by clear * - hs5726; omega) (by clear * - hq1 hs5675; omega)
      have l5733 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs5726; omega) (by clear * - hs5726; omega)
      have A5734 := loc2t (s 1 + q)
      have w5735 := Wc (s 1) (s 1 + q) (by ring)
      have w5736 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs5737 : s 1 + q = (s 6 + 0 * K) := by clear * - hq1 m1 m2 m3 m5 j0 j2 j3 j8 p1 p2 p3 p8 p0 g0 g2 g3 g8 w5673 hs5675 l5721 w5725 hs5726 l5733 w5735 w5736 A5734; rcases A5734 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A5734
      have l5738 := L6 (0) (s 1 + q) (by clear * - hs5737; omega) (by clear * - m6 hs5737; omega)
      have l5739 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs5737; omega) (by clear * - hs5737; omega)
      have A5740 := loc2t (s 2 + q)
      have w5741 := Wc (s 2) (s 2 + q) (by ring)
      have w5742 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs5743 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 j2 j3 j8 p3 p8 p0 g2 g3 g8 w5725 hs5726 l5733 hs5737 w5741 w5742 A5740; rcases A5740 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A5740
      have l5744 := L6 (0) (s 2 + q) (by clear * - hs5743; omega) (by clear * - hs5743; omega)
      have l5745 := L6 (0) (s 2 + q - 1) (by clear * - hs5743; omega) (by clear * - hs5743; omega)
      have A5746 := loc2t (s 4 + q)
      have w5747 := Wc (s 4) (s 4 + q) (by ring)
      have w5748 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - hq1 m2 m3 m5 j0 j2 j3 j5 j7 j8 k7 p2 p3 p5 p7 p8 p0 g2 g3 g5 g8 w5673 hs5675 l5721 w5725 hs5726 l5733 w5735 l5738 hs5743 w5747 A5746; rcases A5746 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5749 := L1 (1) (s 5 + q) (by clear * - hs5675; omega) (by clear * - m1 hs5675; omega)
    have l5750 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs5675; omega) (by clear * - hs5675; omega)
    have A5751 := loc2t (s 1 + q)
    have w5752 := Wc (s 1) (s 1 + q) (by ring)
    have w5753 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 m8 hlast j2 j3 j4 p1 p2 p3 p4 p5 g2 g3 g4 w5674 hs5675 l5750 w5752 w5753 A5751; rcases A5751 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5754 := L3 (1) (s 5 + q) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have l5755 := L3 (1) (s 5 + q - 1) (by clear * - hs5675; omega) (by clear * - hs5675; omega)
    have A5756 := loc2t (s 0 + q)
    have w5757 := Wc (s 0) (s 0 + q) (by ring)
    have w5758 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5759 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w5674 hs5675 l5755 w5757 w5758 A5756; rcases A5756 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5756
    have l5760 := L4 (0) (s 0 + q) (by clear * - hs5759; omega) (by clear * - hq1 m0 m1 m2 hs5675; omega)
    have l5761 := L3 (0) (s 0 + q - 1) (by clear * - m5 m6 m7 m8 hlast hs5675; omega) (by clear * - hs5759; omega)
    have A5762 := loc2t (s 1 + q)
    have w5763 := Wc (s 1) (s 1 + q) (by ring)
    have w5764 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 j2 j3 p2 p3 p5 p0 g2 g3 w5674 hs5675 l5755 w5758 hs5759 l5761 w5763 A5762; rcases A5762 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5765 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5766 := loc2t (s 5 + q)
  have w5767 := Wc (s 5) (s 5 + q) (by ring)
  have w5768 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs5769 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 3 + 1 * K) < s 5 + q ∧ s 5 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 j8 k8 p2 p3 p4 p5 p6 p7 p8 p0 g2 g3 g4 g5 g6 g7 w5767 w5768 A5766; rcases A5766 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5766
  rcases hs5769 with hs5769 | hs5769 | hs5769 | hs5769
  ·
    have l5770 := L8 (0) (s 5 + q) (by clear * - hs5769; omega) (by clear * - hs5769; omega)
    have l5771 := L8 (0) (s 5 + q - 1) (by clear * - hs5769; omega) (by clear * - hs5769; omega)
    have A5772 := loc2t (s 0 + q)
    have w5773 := Wc (s 0) (s 0 + q) (by ring)
    have w5774 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j0 j3 j4 j5 j6 j7 j8 k8 p3 p4 p5 p6 p7 p8 p0 g3 g4 g5 g6 g7 w5768 hs5769 l5771 w5773 w5774 A5772; rcases A5772 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5775 := L0 (1) (s 5 + q) (by clear * - hs5769; omega) (by clear * - hs5769; omega)
    have l5776 := L0 (1) (s 5 + q - 1) (by clear * - hs5769; omega) (by clear * - hs5769; omega)
    have A5777 := loc2t (s 1 + q)
    have w5778 := Wc (s 1) (s 1 + q) (by ring)
    have w5779 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5780 : s 1 + q = (s 6 + 0 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g4 g5 g6 g7 w5767 w5768 hs5769 l5775 l5776 w5778 w5779 A5777; rcases A5777 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5777
    have l5781 := L6 (0) (s 1 + q) (by clear * - hs5780; omega) (by clear * - m6 hs5780; omega)
    have l5782 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs5780; omega) (by clear * - hs5780; omega)
    have A5783 := loc2t (s 6 + q)
    have w5784 := Wc (s 6) (s 6 + q) (by ring)
    have w5785 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 m7 m8 hlast j2 j3 j4 p2 p3 p4 p5 g2 g3 g4 w5768 hs5769 l5776 w5778 hs5780 l5781 w5784 A5783; rcases A5783 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5786 := L1 (1) (s 5 + q) (by clear * - hs5769; omega) (by clear * - m1 hs5769; omega)
    have l5787 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs5769; omega) (by clear * - hs5769; omega)
    have A5788 := loc2t (s 1 + q)
    have w5789 := Wc (s 1) (s 1 + q) (by ring)
    have w5790 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 m8 hlast j2 j3 j4 p1 p2 p3 p4 p5 g2 g3 g4 w5768 hs5769 l5787 w5789 w5790 A5788; rcases A5788 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5791 := L3 (1) (s 5 + q) (by clear * - hs5769; omega) (by clear * - hs5769; omega)
    have l5792 := L3 (1) (s 5 + q - 1) (by clear * - hs5769; omega) (by clear * - hs5769; omega)
    have A5793 := loc2t (s 0 + q)
    have w5794 := Wc (s 0) (s 0 + q) (by ring)
    have w5795 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5796 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m5 m6 m7 m8 hlast j0 j4 j5 j6 j7 j8 k4 k8 p4 p5 p6 p7 p8 p0 g5 g6 g7 hs5769 w5794 w5795 A5793; rcases A5793 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5793
    have l5797 := L4 (0) (s 0 + q) (by clear * - hs5796; omega) (by clear * - hq1 m0 m1 m2 hs5769; omega)
    have l5798 := L3 (0) (s 0 + q - 1) (by clear * - m5 m6 m7 m8 hlast hs5769; omega) (by clear * - hs5796; omega)
    have A5799 := loc2t (s 1 + q)
    have w5800 := Wc (s 1) (s 1 + q) (by ring)
    have w5801 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 m6 j2 j3 p2 p3 p5 p0 g2 g3 w5768 hs5769 l5792 w5795 hs5796 l5798 w5800 A5799; rcases A5799 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5802 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5803 := loc2t (s 0 + q)
  have w5804 := Wc (s 0) (s 0 + q) (by ring)
  have w5805 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs5806 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g5 g6 g7 g8 w5804 w5805 A5803; rcases A5803 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5803
  rcases hs5806 with hs5806 | hs5806 | hs5806
  ·
    have l5807 := L2 (0) (s 0 + q) (by clear * - hs5806; omega) (by clear * - m2 hs5806; omega)
    have l5808 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs5806; omega) (by clear * - hs5806; omega)
    have A5809 := loc2t (s 4 + q)
    have w5810 := Wc (s 4) (s 4 + q) (by ring)
    have w5811 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs5812 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j3 j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 g7 w5804 w5805 hs5806 l5807 l5808 w5810 A5809; rcases A5809 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5809
    have l5813 := L4 (0) (s 4 + q) (by clear * - hs5812; omega) (by clear * - hs5812; omega)
    have l5814 := L4 (0) (s 4 + q - 1) (by clear * - hs5812; omega) (by clear * - hs5812; omega)
    have A5815 := loc2t (s 1 + q)
    have w5816 := Wc (s 1) (s 1 + q) (by ring)
    have w5817 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5818 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j3 j4 p1 p3 p4 g1 g3 g4 w5804 l5807 hs5812 w5816 w5817 A5815; rcases A5815 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5815
    have l5819 := L2 (0) (s 1 + q) (by clear * - hs5818; omega) (by clear * - hs5818; omega)
    have l5820 := L2 (0) (s 1 + q - 1) (by clear * - hs5818; omega) (by clear * - hs5818; omega)
    have A5821 := loc2t (s 2 + q)
    have w5822 := Wc (s 2) (s 2 + q) (by ring)
    have w5823 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hA m3 m5 m6 m7 m8 hlast j5 j6 j7 j8 p2 p5 p6 p7 p8 p0 g5 g6 g7 g8 w5805 hs5806 l5808 hs5812 hs5818 w5823 A5821; rcases A5821 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5824 := L3 (0) (s 0 + q) (by clear * - hs5806; omega) (by clear * - m3 hs5806; omega)
    have l5825 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5806; omega) (by clear * - hs5806; omega)
    have A5826 := loc2t (s 1 + q)
    have w5827 := Wc (s 1) (s 1 + q) (by ring)
    have w5828 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5829 : s 1 + q = (s 8 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j5 j6 j7 j8 k4 p1 p2 p4 p5 p6 p7 p8 p0 g2 g5 g6 g7 g8 w5804 w5805 hs5806 l5824 l5825 w5827 w5828 A5826; rcases A5826 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5826
    have l5830 := L8 (0) (s 1 + q) (by clear * - hs5829; omega) (by clear * - hq1 m1 m2 hs5806; omega)
    have l5831 := L7 (0) (s 1 + q - 1) (by clear * - m7 hs5829; omega) (by clear * - hs5829; omega)
    have A5832 := loc2t (s 2 + q)
    have w5833 := Wc (s 2) (s 2 + q) (by ring)
    have w5834 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs5835 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 hs5806 hs5829; omega
    clear A5832
    have l5836 := L8 (0) (s 2 + q) (by clear * - hs5835; omega) (by clear * - hs5835; omega)
    have l5837 := L8 (0) (s 2 + q - 1) (by clear * - hs5835; omega) (by clear * - hs5835; omega)
    have A5838 := loc2t (s 3 + q)
    have w5839 := Wc (s 3) (s 3 + q) (by ring)
    have w5840 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 j0 j4 j5 j6 j7 k4 p1 p4 p5 p6 p7 p0 g5 g6 g7 hs5806 w5828 hs5829 l5831 hs5835 w5839 A5838; rcases A5838 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5841 := L4 (0) (s 0 + q) (by clear * - hs5806; omega) (by clear * - m4 hs5806; omega)
    have l5842 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs5806; omega) (by clear * - hs5806; omega)
    have A5843 := loc2t (s 1 + q)
    have w5844 := Wc (s 1) (s 1 + q) (by ring)
    have w5845 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j2 j3 j5 j6 j7 j8 p2 p3 p5 p6 p7 p8 p0 g2 g3 g5 g6 g7 g8 w5805 hs5806 l5842 w5844 A5843; rcases A5843 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5846 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5847 := loc2t (s 1 + q)
  have w5848 := Wc (s 1) (s 1 + q) (by ring)
  have w5849 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs5850 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g3 g5 g6 g7 g8 w5848 w5849 A5847; rcases A5847 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5847
  rcases hs5850 with hs5850 | hs5850 | hs5850
  ·
    have l5851 := L2 (0) (s 1 + q) (by clear * - hs5850; omega) (by clear * - hs5850; omega)
    have l5852 := L2 (0) (s 1 + q - 1) (by clear * - hs5850; omega) (by clear * - hs5850; omega)
    have A5853 := loc2t (s 4 + q)
    have w5854 := Wc (s 4) (s 4 + q) (by ring)
    have w5855 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j3 j5 j6 j7 j8 p1 p3 p4 p5 p6 p7 p8 p0 g0 g3 g5 g6 g7 g8 w5848 w5849 hs5850 l5851 l5852 w5854 w5855 A5853; rcases A5853 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5856 := L4 (0) (s 1 + q) (by clear * - hs5850; omega) (by clear * - m4 hs5850; omega)
    have l5857 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs5850; omega) (by clear * - hs5850; omega)
    have A5858 := loc2t (s 0 + q)
    have w5859 := Wc (s 0) (s 0 + q) (by ring)
    have w5860 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5861 : s 0 + q = (s 3 + 0 * K) := by clear * - hA m0 m1 m2 m4 m5 m6 m7 m8 hlast j0 j2 j3 j5 j6 j7 j8 k2 k3 p1 p2 p3 p5 p6 p7 p8 p0 g5 g6 g7 g8 w5848 w5849 hs5850 l5856 l5857 w5859 w5860 A5858; rcases A5858 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5858
    have l5862 := L3 (0) (s 0 + q) (by clear * - hs5861; omega) (by clear * - m0 hs5850; omega)
    have l5863 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs5861; omega) (by clear * - hs5861; omega)
    have A5864 := loc2t (s 2 + q)
    have w5865 := Wc (s 2) (s 2 + q) (by ring)
    have w5866 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j5 j6 j7 j8 p2 p5 p6 p7 p8 p0 g5 g6 g7 g8 w5848 hs5850 l5856 w5860 l5863 w5865 w5866 A5864; rcases A5864 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5867 := L8 (0) (s 1 + q) (by clear * - hs5850; omega) (by clear * - hs5850; omega)
    have l5868 := L8 (0) (s 1 + q - 1) (by clear * - hs5850; omega) (by clear * - hs5850; omega)
    have A5869 := loc2t (s 4 + q)
    have w5870 := Wc (s 4) (s 4 + q) (by ring)
    have w5871 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j1 j5 j6 j7 j8 p1 p5 p6 p7 p8 g1 g5 g6 g7 g8 w5848 hs5850 l5867 w5870 A5869; rcases A5869 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub5872 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A5873 := loc2t (s 4 + q)
  have w5874 := Wc (s 4) (s 4 + q) (by ring)
  have w5875 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs5876 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) ∨ s 4 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 p0 g0 g2 g3 g4 g5 g6 g7 w5874 w5875 A5873; rcases A5873 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A5873
  rcases hs5876 with hs5876 | hs5876 | hs5876 | hs5876 | hs5876 | hs5876
  ·
    have l5877 := L5 (0) (s 4 + q) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have l5878 := L5 (0) (s 4 + q - 1) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have A5879 := loc2u (s 8 - q)
    have w5880 := Wc (s 8 - q) (s 8) (by ring)
    have w5881 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs5882 : ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m6 m7 m8 hlast j4 j6 j7 j8 p6 p7 p8 g4 g6 g7 g8 w5875 hs5876 l5878 w5880 w5881 A5879; rcases A5879 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5879
    have l5883 := L6 (0) (s 8 - q) (by clear * - hs5882; omega) (by clear * - hs5882; omega)
    have l5884 := L6 (0) (s 8 - q - 1) (by clear * - hs5882; omega) (by clear * - hs5882; omega)
    have A5885 := loc2t (s 0 + q)
    have w5886 := Wc (s 0) (s 0 + q) (by ring)
    have w5887 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m8 hlast j0 j4 j6 p6 p0 g0 g4 g6 w5875 hs5876 l5878 w5880 hs5882 l5883 w5886 A5885; rcases A5885 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5888 := L8 (0) (s 4 + q) (by clear * - hs5876; omega) (by clear * - m8 hlast hs5876; omega)
    have l5889 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs5876; omega) (by clear * - hs5876; omega)
    have A5890 := loc2t (s 8 + q)
    have w5891 := Wc (s 8) (s 8 + q) (by ring)
    have w5892 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs5893 : s 8 + q = (s 1 + 1 * K) := by clear * - hq1 hA m0 m1 m2 m3 m8 hlast j2 j3 j5 j6 j7 p2 p3 p5 p6 p7 p8 g2 g3 g5 g6 g7 w5874 hs5876 l5888 w5891 w5892 A5890; rcases A5890 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5890
    have l5894 := L1 (1) (s 8 + q) (by clear * - hs5893; omega) (by clear * - m1 hs5893; omega)
    have l5895 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs5893; omega) (by clear * - hs5893; omega)
    have A5896 := loc2t (s 1 + q)
    have w5897 := Wc (s 1) (s 1 + q) (by ring)
    have w5898 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5899 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j2 j3 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p8 g2 g3 g5 g6 g7 w5875 hs5876 l5889 w5892 hs5893 l5895 w5897 w5898 A5896; rcases A5896 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5896
    have l5900 := L6 (0) (s 1 + q) (by clear * - hs5899; omega) (by clear * - hs5899; omega)
    have l5901 := L6 (0) (s 1 + q - 1) (by clear * - hs5899; omega) (by clear * - hs5899; omega)
    have A5902 := loc2t (s 5 + q)
    have w5903 := Wc (s 5) (s 5 + q) (by ring)
    have w5904 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs5905 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m7 m8 hlast j1 j6 p1 p6 g1 g6 hs5876 hs5893 w5897 hs5899 l5900 w5903 A5902; rcases A5902 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5902
    have l5906 := L8 (0) (s 5 + q) (by clear * - hs5905; omega) (by clear * - hs5905; omega)
    have l5907 := L8 (0) (s 5 + q - 1) (by clear * - hs5905; omega) (by clear * - hs5905; omega)
    have A5908 := loc2t (s 6 + q)
    have w5909 := Wc (s 6) (s 6 + q) (by ring)
    have w5910 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs5911 : s 6 + q = (s 0 + 1 * K) := by clear * - m0 m1 m2 m3 m5 m7 j5 j6 j7 p5 p6 p7 p8 g5 g6 g7 w5874 hs5876 l5888 w5892 hs5893 l5895 hs5899 hs5905 w5909 w5910 A5908; rcases A5908 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5908
    have l5912 := L0 (1) (s 6 + q) (by clear * - hs5911; omega) (by clear * - m7 hs5893 hs5899; omega)
    have l5913 := L8 (0) (s 6 + q - 1) (by clear * - m5 hs5905; omega) (by clear * - hs5911; omega)
    have A5914 := loc2t (s 0 + q)
    have w5915 := Wc (s 0) (s 0 + q) (by ring)
    have w5916 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5917 : s 0 + q = (s 2 + 0 * K) := by clear * - m4 m5 m7 j1 j2 j5 j6 p1 p2 p5 p6 p0 g1 g2 g5 g6 w5874 hs5876 l5888 hs5893 w5897 hs5899 l5900 hs5911 w5915 w5916 A5914; rcases A5914 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5914
    have l5918 := L2 (0) (s 0 + q) (by clear * - hs5917; omega) (by clear * - m2 hs5917; omega)
    have l5919 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs5917; omega) (by clear * - hs5917; omega)
    have A5920 := loc2t (s 7 + q)
    have w5921 := Wc (s 7) (s 7 + q) (by ring)
    have w5922 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs5923 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m7 hs5893 hs5899 hs5911; omega
    clear A5920
    have l5924 := L0 (1) (s 7 + q) (by clear * - hs5923; omega) (by clear * - hs5923; omega)
    have l5925 := L0 (1) (s 7 + q - 1) (by clear * - hs5923; omega) (by clear * - hs5923; omega)
    have A5926 := loc2u (s 0 - q)
    have w5927 := Wc (s 0 - q) (s 0) (by ring)
    have w5928 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs5929 : s 0 - q = (s 6 - 1 * K) := by clear * - hs5911; omega
    clear A5926
    have l5930 := L6 (-1) (s 0 - q) (by clear * - hs5911; omega) (by clear * - hs5923; omega)
    have l5931 := L5 (-1) (s 0 - q - 1) (by clear * - hs5905; omega) (by clear * - hs5929; omega)
    have A5932 := loc2u (s 1 - q)
    have w5933 := Wc (s 1 - q) (s 1) (by ring)
    have w5934 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs5935 : s 1 - q = (s 8 - 1 * K) := by clear * - hs5893; omega
    clear A5932
    have l5936 := L8 (-1) (s 1 - q) (by clear * - hs5893; omega) (by clear * - hs5893 hs5905; omega)
    have l5937 := L7 (-1) (s 1 - q - 1) (by clear * - hs5923; omega) (by clear * - hs5893; omega)
    have A5938 := loc2u (s 2 - q)
    have w5939 := Wc (s 2 - q) (s 2) (by ring)
    have w5940 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs5941 : s 2 - q = (s 0 + 0 * K) := by clear * - hs5917; omega
    clear A5938
    have l5942 := L0 (0) (s 2 - q) (by clear * - hs5917; omega) (by clear * - m2 m3 m4 m5 hs5899; omega)
    have l5943 := L8 (-1) (s 2 - q - 1) (by clear * - m1 hs5935; omega) (by clear * - hs5917; omega)
    have A5944 := loc2u (s 3 - q)
    have w5945 := Wc (s 3 - q) (s 3) (by ring)
    have w5946 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs5947 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 m5 hs5899 hs5917; omega
    clear A5944
    have l5948 := L0 (0) (s 3 - q) (by clear * - hs5947; omega) (by clear * - hs5947; omega)
    have l5949 := L0 (0) (s 3 - q - 1) (by clear * - hs5947; omega) (by clear * - hs5947; omega)
    have A5950 := loc2u (s 4 - q)
    have w5951 := Wc (s 4 - q) (s 4) (by ring)
    have w5952 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    exfalso; (clear * - m3 m4 m5 j1 j3 j5 j6 p1 p3 p4 p5 p6 g1 g3 g5 g6 hs5876 hs5893 w5897 hs5899 l5900 hs5911 w5915 l5918 hs5947 w5951 w5952 A5950; rcases A5950 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5953 := L8 (0) (s 4 + q) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have l5954 := L8 (0) (s 4 + q - 1) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have A5955 := loc2t (s 1 + q)
    have w5956 := Wc (s 1) (s 1 + q) (by ring)
    have w5957 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5958 : s 1 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 j0 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g0 g2 g3 g4 g6 g8 w5875 hs5876 l5954 w5956 w5957 A5955; rcases A5955 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5955
    have l5959 := L4 (0) (s 1 + q) (by clear * - hs5958; omega) (by clear * - m4 hs5958; omega)
    have l5960 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs5958; omega) (by clear * - hs5958; omega)
    have A5961 := loc2t (s 7 + q)
    have w5962 := Wc (s 7) (s 7 + q) (by ring)
    have w5963 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m4 m5 m6 m7 j2 j3 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 g7 w5874 w5875 hs5876 l5953 l5954 w5957 hs5958 l5960 w5962 A5961; rcases A5961 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5964 := L0 (1) (s 4 + q) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have l5965 := L0 (1) (s 4 + q - 1) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have A5966 := loc2t (s 7 + q)
    have w5967 := Wc (s 7) (s 7 + q) (by ring)
    have w5968 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 m5 m6 m7 m8 hlast j1 j3 j5 j6 j7 p1 p3 p4 p5 p6 p7 g1 g3 g5 g6 g7 w5874 w5875 hs5876 l5964 l5965 w5967 A5966; rcases A5966 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5969 := L1 (1) (s 4 + q) (by clear * - hs5876; omega) (by clear * - m1 hs5876; omega)
    have l5970 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs5876; omega) (by clear * - hs5876; omega)
    have A5971 := loc2t (s 1 + q)
    have w5972 := Wc (s 1) (s 1 + q) (by ring)
    have w5973 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5974 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m4 m5 m6 m7 m8 hlast j1 j2 j3 p2 p3 g1 g2 g3 hs5876 w5972 w5973 A5971; rcases A5971 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5971
    have l5975 := L2 (0) (s 1 + q) (by clear * - hs5974; omega) (by clear * - hs5974; omega)
    have l5976 := L2 (0) (s 1 + q - 1) (by clear * - hs5974; omega) (by clear * - hs5974; omega)
    have A5977 := loc2t (s 7 + q)
    have w5978 := Wc (s 7) (s 7 + q) (by ring)
    have w5979 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m3 m4 m5 m6 m7 m8 hlast j5 j6 j7 p5 p6 p7 g5 g6 g7 w5874 hs5876 l5969 w5972 hs5974 l5975 w5978 A5977; rcases A5977 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l5980 := L2 (1) (s 4 + q) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have l5981 := L2 (1) (s 4 + q - 1) (by clear * - hs5876; omega) (by clear * - hs5876; omega)
    have A5982 := loc2t (s 1 + q)
    have w5983 := Wc (s 1) (s 1 + q) (by ring)
    have w5984 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs5985 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j2 j4 p2 p4 g2 g4 w5874 hs5876 l5980 w5983 A5982; rcases A5982 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A5982
    have l5986 := L2 (0) (s 1 + q) (by clear * - hs5985; omega) (by clear * - hs5985; omega)
    have l5987 := L2 (0) (s 1 + q - 1) (by clear * - hs5985; omega) (by clear * - hs5985; omega)
    have A5988 := loc2t (s 0 + q)
    have w5989 := Wc (s 0) (s 0 + q) (by ring)
    have w5990 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs5991 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - m0 m4 m5 m6 m7 m8 hlast hs5876 hs5985; omega
    clear A5988
    have l5992 := L2 (0) (s 0 + q) (by clear * - hs5991; omega) (by clear * - hs5991; omega)
    have l5993 := L2 (0) (s 0 + q - 1) (by clear * - hs5991; omega) (by clear * - hs5991; omega)
    have A5994 := loc2t (s 5 + q)
    have w5995 := Wc (s 5) (s 5 + q) (by ring)
    have w5996 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs5997 : ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by clear * - m0 m4 m5 m6 m7 m8 hlast hs5876 hs5985; omega
    clear A5994
    have l5998 := L2 (1) (s 5 + q) (by clear * - hs5997; omega) (by clear * - hs5997; omega)
    have l5999 := L2 (1) (s 5 + q - 1) (by clear * - hs5997; omega) (by clear * - hs5997; omega)
    have A6000 := loc2t (s 6 + q)
    have w6001 := Wc (s 6) (s 6 + q) (by ring)
    have w6002 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 m8 hlast j5 j6 p5 p6 g5 g6 w5874 hs5876 l5980 hs5985 w6001 w6002 A6000; rcases A6000 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
