import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 2

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
---+--+-, ---+--++, ---+-+--, ---+-+-+, ---+-++-, ---+-+++, ---++---, ---++--+, ---++-+-, ---++-++, ---+++--, ---+++-+, ---++++-, ---+++++, --+-----, --+----+, --+---+-, --+---++ of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

set_option maxHeartbeats 4000000

theorem sub224 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A225 := loc2t (s 3 + q)
  have w226 := Wc (s 3) (s 3 + q) (by ring)
  have w227 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs228 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w226 w227 A225; rcases A225 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A225
  rcases hs228 with hs228 | hs228 | hs228
  ·
    have l229 := L4 (0) (s 3 + q) (by clear * - hs228; omega) (by clear * - hs228; omega)
    have l230 := L4 (0) (s 3 + q - 1) (by clear * - hs228; omega) (by clear * - hs228; omega)
    have A231 := loc2t (s 6 + q)
    have w232 := Wc (s 6) (s 6 + q) (by ring)
    have w233 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m7 hlast j0 j1 j2 j4 j5 j7 k4 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g2 g5 g7 w227 hs228 l230 w232 w233 A231; rcases A231 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l234 := L6 (0) (s 3 + q) (by clear * - hs228; omega) (by clear * - m6 hs228; omega)
    have l235 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs228; omega) (by clear * - hs228; omega)
    have A236 := loc2t (s 0 + q)
    have w237 := Wc (s 0) (s 0 + q) (by ring)
    have w238 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs239 : s 0 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j7 k4 k5 p1 p2 p3 p4 p5 p7 p0 g1 g2 g7 w226 w227 hs228 l234 l235 w237 w238 A236; rcases A236 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A236
    have l240 := L4 (0) (s 0 + q) (by clear * - hs239; omega) (by clear * - m4 hs239; omega)
    have l241 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs239; omega) (by clear * - hs239; omega)
    have A242 := loc2t (s 1 + q)
    have w243 := Wc (s 1) (s 1 + q) (by ring)
    have w244 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs245 : s 1 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 j0 j1 j2 j4 j5 j7 k4 k5 p1 p2 p3 p4 p5 p7 p0 g1 g2 g7 w226 w227 l234 l235 hs239 w243 w244 A242; rcases A242 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A242
    have l246 := L5 (0) (s 1 + q) (by clear * - hs245; omega) (by clear * - m1 m2 hs228; omega)
    have l247 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs239; omega) (by clear * - hs245; omega)
    have A248 := loc2t (s 2 + q)
    have w249 := Wc (s 2) (s 2 + q) (by ring)
    have w250 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs251 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 hs228 hs245; omega
    clear A248
    have l252 := L5 (0) (s 2 + q) (by clear * - hs251; omega) (by clear * - hs251; omega)
    have l253 := L5 (0) (s 2 + q - 1) (by clear * - hs251; omega) (by clear * - hs251; omega)
    have A254 := loc2t (s 4 + q)
    have w255 := Wc (s 4) (s 4 + q) (by ring)
    have w256 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m6 j0 j1 j2 j5 j7 k5 p1 p2 p3 p5 p7 p0 g1 g2 g7 w227 hs228 l235 hs239 hs245 hs251 w255 A254; rcases A254 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l257 := L1 (1) (s 3 + q) (by clear * - hs228; omega) (by clear * - hs228; omega)
    have l258 := L1 (1) (s 3 + q - 1) (by clear * - hs228; omega) (by clear * - hs228; omega)
    have A259 := loc2t (s 0 + q)
    have w260 := Wc (s 0) (s 0 + q) (by ring)
    have w261 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 p1 p3 g0 g1 w227 hs228 l258 w261 A259; rcases A259 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub262 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A263 := loc2t (s 7 + q)
  have w264 := Wc (s 7) (s 7 + q) (by ring)
  have w265 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs266 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ ((s 4 + 1 * K) < s 7 + q ∧ s 7 + q < (s 5 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j6 j7 p1 p2 p4 p6 p7 p0 g0 g1 g2 g4 g6 g7 w264 w265 A263; rcases A263 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A263
  rcases hs266 with hs266 | hs266 | hs266 | hs266
  ·
    have l267 := L0 (1) (s 7 + q) (by clear * - hs266; omega) (by clear * - hs266; omega)
    have l268 := L0 (1) (s 7 + q - 1) (by clear * - hs266; omega) (by clear * - hs266; omega)
    have A269 := loc2t (s 5 + q)
    have w270 := Wc (s 5) (s 5 + q) (by ring)
    have w271 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs272 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hlast j6 j7 p6 p7 g6 g7 w264 hs266 l267 w270 A269; rcases A269 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A269
    have l273 := L5 (0) (s 5 + q) (by clear * - hs272; omega) (by clear * - hs272; omega)
    have l274 := L5 (0) (s 5 + q - 1) (by clear * - hs272; omega) (by clear * - hs272; omega)
    have A275 := loc2t (s 1 + q)
    have w276 := Wc (s 1) (s 1 + q) (by ring)
    have w277 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m6 m7 hlast j6 j7 p1 p6 p7 g6 g7 w264 hs266 l267 hs272 w277 A275; rcases A275 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l278 := L3 (1) (s 7 + q) (by clear * - hs266; omega) (by clear * - m3 hs266; omega)
    have l279 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs266; omega) (by clear * - hs266; omega)
    have A280 := loc2t (s 0 + q)
    have w281 := Wc (s 0) (s 0 + q) (by ring)
    have w282 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs283 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 hlast j0 j1 j2 j4 j5 j6 k4 k5 p1 p2 p4 p5 p6 p7 g1 g2 g6 w265 hs266 l279 w281 w282 A280; rcases A280 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A280
    have l284 := L4 (0) (s 0 + q) (by clear * - hs283; omega) (by clear * - m4 hs283; omega)
    have l285 := L3 (0) (s 0 + q - 1) (by clear * - m7 hlast hs266; omega) (by clear * - hs283; omega)
    have A286 := loc2t (s 1 + q)
    have w287 := Wc (s 1) (s 1 + q) (by ring)
    have w288 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs289 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m7 hlast j0 j1 j2 j5 j6 k5 p1 p2 p5 p6 p7 p0 g1 g2 g6 w264 w265 hs266 l278 l279 w281 l284 w287 w288 A286; rcases A286 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A286
    have l290 := L4 (0) (s 1 + q) (by clear * - hs289; omega) (by clear * - hs289; omega)
    have l291 := L4 (0) (s 1 + q - 1) (by clear * - hs289; omega) (by clear * - hs289; omega)
    have A292 := loc2t (s 3 + q)
    have w293 := Wc (s 3) (s 3 + q) (by ring)
    have w294 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m7 hlast j0 j1 j2 j5 j6 k5 p1 p2 p3 p5 p6 p7 p0 g1 g2 g6 w264 w265 hs266 l278 l279 w281 l284 w293 w294 A292; rcases A292 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l295 := L3 (1) (s 7 + q) (by clear * - hs266; omega) (by clear * - hs266; omega)
    have l296 := L3 (1) (s 7 + q - 1) (by clear * - hs266; omega) (by clear * - hs266; omega)
    have A297 := loc2t (s 3 + q)
    have w298 := Wc (s 3) (s 3 + q) (by ring)
    have w299 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs300 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m4 m5 m7 hlast j0 j1 j2 j4 k4 p1 p2 p3 p4 p0 g1 g2 g4 w264 hs266 l295 w298 w299 A297; rcases A297 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A297
    have l301 := L6 (0) (s 3 + q) (by clear * - hs300; omega) (by clear * - hq1 hs266; omega)
    have l302 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs300; omega) (by clear * - hs300; omega)
    have A303 := loc2t (s 6 + q)
    have w304 := Wc (s 6) (s 6 + q) (by ring)
    have w305 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs306 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hq1 m0 m1 m2 m5 m7 hlast j0 j1 j2 p1 p2 p3 p6 p7 p0 g0 g1 g2 w264 w265 hs266 l295 l296 w299 hs300 l302 w304 w305 A303; rcases A303 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A303
    have l307 := L1 (1) (s 6 + q) (by clear * - hs306; omega) (by clear * - hs306; omega)
    have l308 := L1 (1) (s 6 + q - 1) (by clear * - hs306; omega) (by clear * - hs306; omega)
    have A309 := loc2u (s 2 - q)
    have w310 := Wc (s 2 - q) (s 2) (by ring)
    have w311 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    exfalso; (clear * - m0 m2 m4 m5 m7 hlast j0 j1 j2 p1 p2 p7 p0 g0 g1 g2 w264 w265 hs266 l295 l296 hs306 w310 A309; rcases A309 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l312 := L4 (1) (s 7 + q) (by clear * - hs266; omega) (by clear * - hs266; omega)
    have l313 := L4 (1) (s 7 + q - 1) (by clear * - hs266; omega) (by clear * - hs266; omega)
    have A314 := loc2t (s 0 + q)
    have w315 := Wc (s 0) (s 0 + q) (by ring)
    have w316 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs317 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m7 hlast j0 j5 j6 j7 k5 p5 p6 p7 g6 g7 w264 hs266 l312 w315 w316 A314; rcases A314 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A314
    have l318 := L5 (0) (s 0 + q) (by clear * - hs317; omega) (by clear * - m5 hs317; omega)
    have l319 := L4 (0) (s 0 + q - 1) (by clear * - m7 hlast hs266; omega) (by clear * - hs317; omega)
    have A320 := loc2t (s 1 + q)
    have w321 := Wc (s 1) (s 1 + q) (by ring)
    have w322 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs323 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m5 m7 hlast j1 j6 j7 p1 p6 p7 g1 g6 g7 w264 hs266 l312 w315 l318 w321 w322 A320; rcases A320 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A320
    have l324 := L5 (0) (s 1 + q) (by clear * - hs323; omega) (by clear * - hs323; omega)
    have l325 := L5 (0) (s 1 + q - 1) (by clear * - hs323; omega) (by clear * - hs323; omega)
    have A326 := loc2t (s 2 + q)
    have w327 := Wc (s 2) (s 2 + q) (by ring)
    have w328 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m7 hlast j1 j2 j6 p1 p2 p6 g1 g2 g6 hs266 w315 l318 hs323 w327 A326; rcases A326 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub329 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A330 := loc2t (s 3 + q)
  have w331 := Wc (s 3) (s 3 + q) (by ring)
  have w332 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs333 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 j7 k4 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g6 g7 w331 w332 A330; rcases A330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A330
  rcases hs333 with hs333 | hs333
  ·
    have l334 := L4 (0) (s 3 + q) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have l335 := L4 (0) (s 3 + q - 1) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have A336 := loc2t (s 5 + q)
    have w337 := Wc (s 5) (s 5 + q) (by ring)
    have w338 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m7 hlast j0 j1 j2 j4 j6 j7 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g6 g7 w332 hs333 l335 w337 w338 A336; rcases A336 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l339 := L1 (1) (s 3 + q) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have l340 := L1 (1) (s 3 + q - 1) (by clear * - hs333; omega) (by clear * - hs333; omega)
    have A341 := loc2t (s 0 + q)
    have w342 := Wc (s 0) (s 0 + q) (by ring)
    have w343 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs333 w343 A341; rcases A341 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub344 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A345 := loc2t (s 3 + q)
  have w346 := Wc (s 3) (s 3 + q) (by ring)
  have w347 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs348 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j6 p1 p2 p3 p6 p0 g0 g1 g2 g3 g6 w346 w347 A345; rcases A345 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A345
  rcases hs348 with hs348 | hs348 | hs348 | hs348 | hs348 | hs348
  ·
    have l349 := L4 (0) (s 3 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l350 := L4 (0) (s 3 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A351 := loc2t (s 7 + q)
    have w352 := Wc (s 7) (s 7 + q) (by ring)
    have w353 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs354 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 hlast j0 j1 j2 j7 p1 p2 p3 p0 g0 g1 g2 g7 w346 w347 hs348 l349 l350 w352 w353 A351; rcases A351 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A351
    have l355 := L0 (1) (s 7 + q) (by clear * - hs354; omega) (by clear * - hs354; omega)
    have l356 := L0 (1) (s 7 + q - 1) (by clear * - hs354; omega) (by clear * - hs354; omega)
    have A357 := loc2t (s 4 + q)
    have w358 := Wc (s 4) (s 4 + q) (by ring)
    have w359 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs360 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m5 m6 m7 hlast j0 j1 j2 j5 p1 p2 p3 p5 p7 p0 g0 g1 g2 g5 w347 hs348 l350 w353 hs354 l356 w358 A357; rcases A357 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A357
    have l361 := L4 (0) (s 4 + q) (by clear * - hs360; omega) (by clear * - hs360; omega)
    have l362 := L4 (0) (s 4 + q - 1) (by clear * - hs360; omega) (by clear * - hs360; omega)
    have A363 := loc2t (s 1 + q)
    have w364 := Wc (s 1) (s 1 + q) (by ring)
    have w365 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 hlast j1 j2 p2 p3 g1 g2 w347 l350 hs354 hs360 w365 A363; rcases A363 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l366 := L5 (0) (s 3 + q) (by clear * - hs348; omega) (by clear * - m5 hs348; omega)
    have l367 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs348; omega) (by clear * - hs348; omega)
    have A368 := loc2t (s 7 + q)
    have w369 := Wc (s 7) (s 7 + q) (by ring)
    have w370 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j6 k4 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g6 w346 w347 hs348 l366 l367 w369 w370 A368; rcases A368 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l371 := L5 (0) (s 3 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l372 := L5 (0) (s 3 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A373 := loc2t (s 0 + q)
    have w374 := Wc (s 0) (s 0 + q) (by ring)
    have w375 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 hlast j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g1 g2 g3 g5 w347 hs348 l372 w375 A373; rcases A373 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l376 := L6 (0) (s 3 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l377 := L6 (0) (s 3 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A378 := loc2t (s 7 + q)
    have w379 := Wc (s 7) (s 7 + q) (by ring)
    have w380 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 hlast j0 j1 j2 j4 j6 k6 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g4 w346 w347 hs348 l376 l377 w379 w380 A378; rcases A378 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l381 := L7 (0) (s 3 + q) (by clear * - hs348; omega) (by clear * - m7 hlast hs348; omega)
    have l382 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs348; omega) (by clear * - hs348; omega)
    have A383 := loc2t (s 0 + q)
    have w384 := Wc (s 0) (s 0 + q) (by ring)
    have w385 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs386 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j4 j5 j6 k4 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g5 w346 w347 hs348 l381 l382 w384 w385 A383; rcases A383 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A383
    have l387 := L4 (0) (s 0 + q) (by clear * - hs386; omega) (by clear * - m4 hs386; omega)
    have l388 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs386; omega) (by clear * - hs386; omega)
    have A389 := loc2t (s 2 + q)
    have w390 := Wc (s 2) (s 2 + q) (by ring)
    have w391 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs392 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 j1 j2 j5 p1 p2 p5 g1 g2 g5 hs348 w384 hs386 l387 w390 w391 A389; rcases A389 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A389
    have l393 := L6 (0) (s 2 + q) (by clear * - hs392; omega) (by clear * - hs392; omega)
    have l394 := L6 (0) (s 2 + q - 1) (by clear * - hs392; omega) (by clear * - hs392; omega)
    have A395 := loc2t (s 4 + q)
    have w396 := Wc (s 4) (s 4 + q) (by ring)
    have w397 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m3 m4 m5 j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 p0 g1 g2 g5 w347 hs348 l382 hs386 hs392 w396 A395; rcases A395 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l398 := L1 (1) (s 3 + q) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have l399 := L1 (1) (s 3 + q - 1) (by clear * - hs348; omega) (by clear * - hs348; omega)
    have A400 := loc2t (s 0 + q)
    have w401 := Wc (s 0) (s 0 + q) (by ring)
    have w402 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs348 w402 A400; rcases A400 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub403 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A404 := loc2t (s 6 + q)
  have w405 := Wc (s 6) (s 6 + q) (by ring)
  have w406 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs407 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ ((s 3 + 1 * K) < s 6 + q ∧ s 6 + q < (s 4 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j6 j7 k4 p1 p2 p4 p5 p6 p7 p0 g0 g1 g2 g5 g6 g7 w405 w406 A404; rcases A404 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A404
  rcases hs407 with hs407 | hs407
  ·
    have l408 := L7 (0) (s 6 + q) (by clear * - hs407; omega) (by clear * - hs407; omega)
    have l409 := L7 (0) (s 6 + q - 1) (by clear * - hs407; omega) (by clear * - hs407; omega)
    have A410 := loc2t (s 3 + q)
    have w411 := Wc (s 3) (s 3 + q) (by ring)
    have w412 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs413 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j6 k4 p1 p2 p3 p4 p6 p0 g0 g1 g2 g3 g6 w406 hs407 l409 w411 w412 A410; rcases A410 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A410
    have l414 := L4 (0) (s 3 + q) (by clear * - hs413; omega) (by clear * - hs413; omega)
    have l415 := L4 (0) (s 3 + q - 1) (by clear * - hs413; omega) (by clear * - hs413; omega)
    have A416 := loc2t (s 0 + q)
    have w417 := Wc (s 0) (s 0 + q) (by ring)
    have w418 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 j0 j1 j2 p1 p2 p3 g0 g1 g2 hs407 w411 w412 hs413 l414 l415 w418 A416; rcases A416 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l419 := L3 (1) (s 6 + q) (by clear * - hs407; omega) (by clear * - hs407; omega)
    have l420 := L3 (1) (s 6 + q - 1) (by clear * - hs407; omega) (by clear * - hs407; omega)
    have A421 := loc2t (s 0 + q)
    have w422 := Wc (s 0) (s 0 + q) (by ring)
    have w423 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs424 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m6 m7 hlast j0 j4 j5 j6 k4 p4 p5 p6 g5 g6 w405 hs407 l419 w422 w423 A421; rcases A421 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A421
    have l425 := L4 (0) (s 0 + q) (by clear * - hs424; omega) (by clear * - m4 hs424; omega)
    have l426 := L3 (0) (s 0 + q - 1) (by clear * - m6 m7 hlast hs407; omega) (by clear * - hs424; omega)
    have A427 := loc2t (s 1 + q)
    have w428 := Wc (s 1) (s 1 + q) (by ring)
    have w429 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 m7 hlast j0 j1 j4 j5 j6 j7 k4 p1 p4 p5 p6 p7 p0 g1 g5 g6 g7 w405 hs407 l419 w428 A427; rcases A427 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub430 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A431 := loc2t (s 0 + q)
  have w432 := Wc (s 0) (s 0 + q) (by ring)
  have w433 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs434 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k1 k2 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g6 g7 w432 w433 A431; rcases A431 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A431
  have l435 := L4 (0) (s 0 + q) (by clear * - hs434; omega) (by clear * - m4 hs434; omega)
  have l436 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs434; omega) (by clear * - hs434; omega)
  have A437 := loc2t (s 1 + q)
  have w438 := Wc (s 1) (s 1 + q) (by ring)
  have w439 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs440 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j5 j6 j7 p1 p5 p6 p7 g1 g5 g6 g7 w432 hs434 l435 w438 A437; rcases A437 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A437
  have l441 := L4 (0) (s 1 + q) (by clear * - hs440; omega) (by clear * - hs440; omega)
  have l442 := L4 (0) (s 1 + q - 1) (by clear * - hs440; omega) (by clear * - hs440; omega)
  have A443 := loc2t (s 2 + q)
  have w444 := Wc (s 2) (s 2 + q) (by ring)
  have w445 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 j1 j2 j5 j6 j7 p1 p2 p5 p6 p7 g1 g2 g5 g6 g7 w432 hs434 l435 hs440 w444 A443; rcases A443 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub446 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A447 := loc2t (s 3 + q)
  have w448 := Wc (s 3) (s 3 + q) (by ring)
  have w449 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs450 : ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 j7 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g3 g5 g6 g7 w448 w449 A447; rcases A447 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A447
  have l451 := L1 (1) (s 3 + q) (by clear * - hs450; omega) (by clear * - hs450; omega)
  have l452 := L1 (1) (s 3 + q - 1) (by clear * - hs450; omega) (by clear * - hs450; omega)
  have A453 := loc2t (s 0 + q)
  have w454 := Wc (s 0) (s 0 + q) (by ring)
  have w455 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs450 w455 A453; rcases A453 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub456 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A457 := loc2t (s 3 + q)
  have w458 := Wc (s 3) (s 3 + q) (by ring)
  have w459 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs460 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 p1 p2 p3 p4 p6 p0 g0 g1 g2 g3 g4 g6 w458 w459 A457; rcases A457 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A457
  rcases hs460 with hs460 | hs460 | hs460 | hs460
  ·
    have l461 := L5 (0) (s 3 + q) (by clear * - hs460; omega) (by clear * - hs460; omega)
    have l462 := L5 (0) (s 3 + q - 1) (by clear * - hs460; omega) (by clear * - hs460; omega)
    have A463 := loc2t (s 0 + q)
    have w464 := Wc (s 0) (s 0 + q) (by ring)
    have w465 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w459 hs460 l462 w465 A463; rcases A463 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l466 := L6 (0) (s 3 + q) (by clear * - hs460; omega) (by clear * - hs460; omega)
    have l467 := L6 (0) (s 3 + q - 1) (by clear * - hs460; omega) (by clear * - hs460; omega)
    have A468 := loc2t (s 7 + q)
    have w469 := Wc (s 7) (s 7 + q) (by ring)
    have w470 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs471 : s 7 + q = (s 4 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 hlast j0 j1 j2 j3 j4 k1 p1 p2 p3 p4 p7 p0 g1 g2 g3 g4 w458 w459 hs460 l466 l467 w469 w470 A468; rcases A468 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A468
    have l472 := L4 (1) (s 7 + q) (by clear * - hs471; omega) (by clear * - m4 hs471; omega)
    have l473 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs471; omega) (by clear * - hs471; omega)
    have A474 := loc2t (s 4 + q)
    have w475 := Wc (s 4) (s 4 + q) (by ring)
    have w476 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m7 hlast j3 j4 p4 g3 g4 w459 hs460 l467 hs471 w475 w476 A474; rcases A474 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l477 := L7 (0) (s 3 + q) (by clear * - hs460; omega) (by clear * - m7 hlast hs460; omega)
    have l478 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs460; omega) (by clear * - hs460; omega)
    have A479 := loc2t (s 0 + q)
    have w480 := Wc (s 0) (s 0 + q) (by ring)
    have w481 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs482 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j4 j5 j6 k5 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 w458 w459 l477 l478 w480 w481 A479; rcases A479 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A479
    have l483 := L5 (0) (s 0 + q) (by clear * - hs482; omega) (by clear * - m5 hs482; omega)
    have l484 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs482; omega) (by clear * - hs482; omega)
    have A485 := loc2t (s 1 + q)
    have w486 := Wc (s 1) (s 1 + q) (by ring)
    have w487 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs488 : s 1 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m7 hlast j0 j1 j2 j4 j5 k5 p1 p2 p3 p4 p5 p0 g1 g2 g4 w458 w459 hs460 l477 l478 hs482 w486 w487 A485; rcases A485 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A485
    have l489 := L6 (0) (s 1 + q) (by clear * - hs488; omega) (by clear * - m1 m2 hs460; omega)
    have l490 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs482; omega) (by clear * - hs488; omega)
    have A491 := loc2t (s 2 + q)
    have w492 := Wc (s 2) (s 2 + q) (by ring)
    have w493 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs494 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 hs460 hs488; omega
    clear A491
    have l495 := L6 (0) (s 2 + q) (by clear * - hs494; omega) (by clear * - hs494; omega)
    have l496 := L6 (0) (s 2 + q - 1) (by clear * - hs494; omega) (by clear * - hs494; omega)
    have A497 := loc2t (s 4 + q)
    have w498 := Wc (s 4) (s 4 + q) (by ring)
    have w499 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs500 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m3 m4 hs460 hs482; omega
    clear A497
    have l501 := L7 (0) (s 4 + q) (by clear * - hs500; omega) (by clear * - hs500; omega)
    have l502 := L7 (0) (s 4 + q - 1) (by clear * - hs500; omega) (by clear * - hs500; omega)
    have A503 := loc2t (s 5 + q)
    have w504 := Wc (s 5) (s 5 + q) (by ring)
    have w505 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 m5 j0 j1 j2 j4 j5 j6 k5 k6 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 w458 w459 l477 l478 hs482 hs494 hs500 w504 w505 A503; rcases A503 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l506 := L1 (1) (s 3 + q) (by clear * - hs460; omega) (by clear * - hs460; omega)
    have l507 := L1 (1) (s 3 + q - 1) (by clear * - hs460; omega) (by clear * - hs460; omega)
    have A508 := loc2t (s 0 + q)
    have w509 := Wc (s 0) (s 0 + q) (by ring)
    have w510 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 p1 p3 g0 g1 w459 hs460 l507 w510 A508; rcases A508 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub511 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A512 := loc2t (s 3 + q)
  have w513 := Wc (s 3) (s 3 + q) (by ring)
  have w514 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs515 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 k5 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g7 w513 w514 A512; rcases A512 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A512
  rcases hs515 with hs515 | hs515
  ·
    have l516 := L5 (0) (s 3 + q) (by clear * - hs515; omega) (by clear * - hs515; omega)
    have l517 := L5 (0) (s 3 + q - 1) (by clear * - hs515; omega) (by clear * - hs515; omega)
    have A518 := loc2t (s 0 + q)
    have w519 := Wc (s 0) (s 0 + q) (by ring)
    have w520 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w514 hs515 l517 w520 A518; rcases A518 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l521 := L1 (1) (s 3 + q) (by clear * - hs515; omega) (by clear * - hs515; omega)
    have l522 := L1 (1) (s 3 + q - 1) (by clear * - hs515; omega) (by clear * - hs515; omega)
    have A523 := loc2t (s 0 + q)
    have w524 := Wc (s 0) (s 0 + q) (by ring)
    have w525 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 p1 p3 g0 g1 w514 hs515 l522 w525 A523; rcases A523 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub526 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A527 := loc2t (s 0 + q)
  have w528 := Wc (s 0) (s 0 + q) (by ring)
  have w529 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs530 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k1 k2 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g6 g7 w528 w529 A527; rcases A527 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A527
  have l531 := L5 (0) (s 0 + q) (by clear * - hs530; omega) (by clear * - m5 hs530; omega)
  have l532 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs530; omega) (by clear * - hs530; omega)
  have A533 := loc2t (s 1 + q)
  have w534 := Wc (s 1) (s 1 + q) (by ring)
  have w535 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs536 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j6 j7 p1 p6 p7 g1 g6 g7 w528 hs530 l531 w534 A533; rcases A533 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A533
  have l537 := L5 (0) (s 1 + q) (by clear * - hs536; omega) (by clear * - hs536; omega)
  have l538 := L5 (0) (s 1 + q - 1) (by clear * - hs536; omega) (by clear * - hs536; omega)
  have A539 := loc2t (s 2 + q)
  have w540 := Wc (s 2) (s 2 + q) (by ring)
  have w541 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 j1 j2 j6 j7 p1 p2 p6 p7 g1 g2 g6 g7 w528 hs530 l531 hs536 w540 A539; rcases A539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub542 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A543 := loc2t (s 3 + q)
  have w544 := Wc (s 3) (s 3 + q) (by ring)
  have w545 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs546 : ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j6 j7 k6 p1 p2 p3 p4 p6 p7 p0 g1 g2 g3 g4 g6 g7 w544 w545 A543; rcases A543 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A543
  have l547 := L1 (1) (s 3 + q) (by clear * - hs546; omega) (by clear * - hs546; omega)
  have l548 := L1 (1) (s 3 + q - 1) (by clear * - hs546; omega) (by clear * - hs546; omega)
  have A549 := loc2t (s 0 + q)
  have w550 := Wc (s 0) (s 0 + q) (by ring)
  have w551 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j0 j1 p1 p3 g0 g1 w545 hs546 l548 w551 A549; rcases A549 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub552 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A553 := loc2t (s 0 + q)
  have w554 := Wc (s 0) (s 0 + q) (by ring)
  have w555 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs556 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k1 k2 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g7 w554 w555 A553; rcases A553 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A553
  have l557 := L6 (0) (s 0 + q) (by clear * - hs556; omega) (by clear * - m6 hs556; omega)
  have l558 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs556; omega) (by clear * - hs556; omega)
  have A559 := loc2t (s 1 + q)
  have w560 := Wc (s 1) (s 1 + q) (by ring)
  have w561 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs562 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g7 hs556 w560 A559; rcases A559 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A559
  have l563 := L6 (0) (s 1 + q) (by clear * - hs562; omega) (by clear * - hs562; omega)
  have l564 := L6 (0) (s 1 + q - 1) (by clear * - hs562; omega) (by clear * - hs562; omega)
  have A565 := loc2t (s 2 + q)
  have w566 := Wc (s 2) (s 2 + q) (by ring)
  have w567 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j0 j1 j2 k2 p1 p2 p0 g1 g2 w554 hs556 l557 hs562 w566 A565; rcases A565 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub568 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A569 := loc2t (s 0 + q)
  have w570 := Wc (s 0) (s 0 + q) (by ring)
  have w571 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k1 k2 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 w570 w571 A569; rcases A569 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub572 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A573 := loc2t (s 0 + q)
  have w574 := Wc (s 0) (s 0 + q) (by ring)
  have w575 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 j0 j1 j2 j3 j4 j5 j6 j7 k1 k2 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g4 g5 g6 g7 w574 w575 A573; rcases A573 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub576 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A577 := loc2t (s 2 + q)
  have w578 := Wc (s 2) (s 2 + q) (by ring)
  have w579 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j3 j4 j5 j6 j7 p1 p2 p3 p4 p5 p6 p7 p0 g0 g1 g3 g4 g5 g6 g7 w578 w579 A577; rcases A577 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub580 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A581 := loc2t (s 2 + q)
  have w582 := Wc (s 2) (s 2 + q) (by ring)
  have w583 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs584 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 7 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 p0 g0 g1 g2 g3 g4 g5 g6 w582 w583 A581; rcases A581 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A581
  rcases hs584 with hs584 | hs584 | hs584
  ·
    have l585 := L3 (0) (s 2 + q) (by clear * - hs584; omega) (by clear * - hs584; omega)
    have l586 := L3 (0) (s 2 + q - 1) (by clear * - hs584; omega) (by clear * - hs584; omega)
    have A587 := loc2t (s 6 + q)
    have w588 := Wc (s 6) (s 6 + q) (by ring)
    have w589 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs590 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 p1 p2 p4 p5 p6 p0 g0 g1 g2 g4 g5 w583 hs584 l586 w588 w589 A587; rcases A587 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A587
    have l591 := L6 (0) (s 6 + q) (by clear * - hs590; omega) (by clear * - hs590; omega)
    have l592 := L6 (0) (s 6 + q - 1) (by clear * - hs590; omega) (by clear * - hs590; omega)
    have A593 := loc2t (s 4 + q)
    have w594 := Wc (s 4) (s 4 + q) (by ring)
    have w595 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m7 hlast j5 j6 p5 p6 g5 g6 hs584 hs590 w594 A593; rcases A593 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l596 := L7 (0) (s 2 + q) (by clear * - hs584; omega) (by clear * - m7 hlast hs584; omega)
    have l597 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs584; omega) (by clear * - hs584; omega)
    have A598 := loc2t (s 7 + q)
    have w599 := Wc (s 7) (s 7 + q) (by ring)
    have w600 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hlast j3 j4 j5 j6 p2 p3 p4 p5 p6 p7 g3 g4 g5 g6 w582 w583 hs584 l596 l597 w599 w600 A598; rcases A598 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l601 := L0 (1) (s 2 + q) (by clear * - hs584; omega) (by clear * - hs584; omega)
    have l602 := L0 (1) (s 2 + q - 1) (by clear * - hs584; omega) (by clear * - hs584; omega)
    have A603 := loc2t (s 5 + q)
    have w604 := Wc (s 5) (s 5 + q) (by ring)
    have w605 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w582 w583 hs584 l601 l602 w604 A603; rcases A603 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub606 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A607 := loc2t (s 2 + q)
  have w608 := Wc (s 2) (s 2 + q) (by ring)
  have w609 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  have hs610 : ((s 3 + 0 * K) < s 2 + q ∧ s 2 + q < (s 4 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 0 + 1 * K) < s 2 + q ∧ s 2 + q < (s 1 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w608 w609 A607; rcases A607 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A607
  rcases hs610 with hs610 | hs610 | hs610
  ·
    have l611 := L3 (0) (s 2 + q) (by clear * - hs610; omega) (by clear * - hs610; omega)
    have l612 := L3 (0) (s 2 + q - 1) (by clear * - hs610; omega) (by clear * - hs610; omega)
    have A613 := loc2t (s 5 + q)
    have w614 := Wc (s 5) (s 5 + q) (by ring)
    have w615 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs616 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j7 p1 p2 p4 p5 p7 p0 g0 g1 g2 g4 g5 g7 w609 hs610 l612 w614 A613; rcases A613 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A613
    have l617 := L5 (0) (s 5 + q) (by clear * - hs616; omega) (by clear * - hs616; omega)
    have l618 := L5 (0) (s 5 + q - 1) (by clear * - hs616; omega) (by clear * - hs616; omega)
    have A619 := loc2t (s 4 + q)
    have w620 := Wc (s 4) (s 4 + q) (by ring)
    have w621 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m6 m7 hlast j4 j5 p5 g4 g5 hs610 hs616 w621 A619; rcases A619 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l622 := L6 (0) (s 2 + q) (by clear * - hs610; omega) (by clear * - m6 hs610; omega)
    have l623 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs610; omega) (by clear * - hs610; omega)
    have A624 := loc2t (s 6 + q)
    have w625 := Wc (s 6) (s 6 + q) (by ring)
    have w626 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j7 p1 p2 p6 p7 p0 g0 g1 g7 w609 hs610 l623 w625 w626 A624; rcases A624 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l627 := L0 (1) (s 2 + q) (by clear * - hs610; omega) (by clear * - hs610; omega)
    have l628 := L0 (1) (s 2 + q - 1) (by clear * - hs610; omega) (by clear * - hs610; omega)
    have A629 := loc2t (s 5 + q)
    have w630 := Wc (s 5) (s 5 + q) (by ring)
    have w631 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 m7 hlast j3 j4 j5 p2 p3 p4 p5 g3 g4 g5 w608 w609 hs610 l627 l628 w630 A629; rcases A629 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub632 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A633 := loc2t (s 6 + q)
  have w634 := Wc (s 6) (s 6 + q) (by ring)
  have w635 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs636 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ s 6 + q = (s 2 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j3 j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 g1 g3 g4 g5 g6 g7 w634 w635 A633; rcases A633 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A633
  rcases hs636 with hs636 | hs636 | hs636 | hs636
  ·
    have l637 := L0 (1) (s 6 + q) (by clear * - hs636; omega) (by clear * - hs636; omega)
    have l638 := L0 (1) (s 6 + q - 1) (by clear * - hs636; omega) (by clear * - hs636; omega)
    have A639 := loc2t (s 2 + q)
    have w640 := Wc (s 2) (s 2 + q) (by ring)
    have w641 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m5 m6 m7 hlast j1 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 g6 w634 w635 hs636 l637 l638 w640 w641 A639; rcases A639 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l642 := L1 (1) (s 6 + q) (by clear * - hs636; omega) (by clear * - hs636; omega)
    have l643 := L1 (1) (s 6 + q - 1) (by clear * - hs636; omega) (by clear * - hs636; omega)
    have A644 := loc2t (s 2 + q)
    have w645 := Wc (s 2) (s 2 + q) (by ring)
    have w646 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs647 : s 2 + q = (s 7 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 m7 hlast j0 j3 j4 j5 p2 p3 p4 p5 p6 p0 g0 g3 g4 g5 w634 w635 hs636 l642 l643 w645 w646 A644; rcases A644 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A644
    have l648 := L7 (0) (s 2 + q) (by clear * - hs647; omega) (by clear * - m7 hlast hs647; omega)
    have l649 := L6 (0) (s 2 + q - 1) (by clear * - m6 hs647; omega) (by clear * - hs647; omega)
    have A650 := loc2t (s 7 + q)
    have w651 := Wc (s 7) (s 7 + q) (by ring)
    have w652 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m2 m3 m4 m5 m6 m7 hlast j0 j1 p1 p0 g0 g1 hs636 hs647 w651 A650; rcases A650 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l653 := L2 (1) (s 6 + q) (by clear * - hs636; omega) (by clear * - m2 hs636; omega)
    have l654 := L1 (1) (s 6 + q - 1) (by clear * - m1 hs636; omega) (by clear * - hs636; omega)
    have A655 := loc2t (s 0 + q)
    have w656 := Wc (s 0) (s 0 + q) (by ring)
    have w657 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs658 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 j0 j1 j3 j4 j5 j7 k1 p1 p3 p4 p5 p6 p7 p0 g3 g4 g5 g7 w634 w635 l653 l654 w656 w657 A655; rcases A655 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A655
    have l659 := L3 (0) (s 0 + q) (by clear * - hs658; omega) (by clear * - m3 hs658; omega)
    have l660 := L2 (0) (s 0 + q - 1) (by clear * - m6 m7 hlast hs636; omega) (by clear * - hs658; omega)
    have A661 := loc2t (s 2 + q)
    have w662 := Wc (s 2) (s 2 + q) (by ring)
    have w663 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m2 m3 m4 m5 m6 j3 j4 j5 p2 p3 p4 p5 p6 g3 g4 g5 w635 hs636 l654 hs658 w662 w663 A661; rcases A661 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l664 := L4 (1) (s 6 + q) (by clear * - hs636; omega) (by clear * - hs636; omega)
    have l665 := L4 (1) (s 6 + q - 1) (by clear * - hs636; omega) (by clear * - hs636; omega)
    have A666 := loc2t (s 0 + q)
    have w667 := Wc (s 0) (s 0 + q) (by ring)
    have w668 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 hlast j6 j7 p6 p7 p0 g6 g7 w635 hs636 l665 w668 A666; rcases A666 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
