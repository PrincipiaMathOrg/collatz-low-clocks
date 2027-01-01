import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 15

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-+-+-, -+-+-+-++, -+-+-++-- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub9230 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A9231 := loc2t (s 0 + q)
  have w9232 := Wc (s 0) (s 0 + q) (by ring)
  have w9233 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs9234 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p8 p0 g0 g1 g3 g5 g8 w9232 w9233 A9231; rcases A9231 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9231
  rcases hs9234 with hs9234 | hs9234 | hs9234 | hs9234 | hs9234 | hs9234 | hs9234 | hs9234 | hs9234
  ·
    have l9235 := L0 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have l9236 := L0 (0) (s 0 + q - 1) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w9233 l9236; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9233 l9236; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w9233 l9236; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9233 l9236; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w9233 l9236; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9233 l9236; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w9233 l9236; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9233 l9236; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w9233 l9236; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9237 := L2 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - m2 hs9234; omega)
    have l9238 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9234; omega) (by clear * - hs9234; omega)
    have A9239 := loc2u (s 2 - q)
    have w9240 := Wc (s 2 - q) (s 2) (by ring)
    have w9241 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs9242 : s 2 - q = (s 0 + 0 * K) := by clear * - hs9234; omega
    clear A9239
    have l9243 := L0 (0) (s 2 - q) (by clear * - hs9234; omega) (by clear * - m0 hs9234; omega)
    have l9244 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs9234; omega) (by clear * - hs9234; omega)
    have A9245 := loc2t (s 8 + q)
    have w9246 := Wc (s 8) (s 8 + q) (by ring)
    have w9247 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs9248 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j8 p0 g0 g8 hs9234 w9247 A9245; rcases A9245 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9245
    rcases hs9248 with hs9248 | hs9248 | hs9248
    ·
      have l9249 := L8 (0) (s 8 + q) (by clear * - hs9248; omega) (by clear * - hs9248; omega)
      have l9250 := L8 (0) (s 8 + q - 1) (by clear * - hs9248; omega) (by clear * - hs9248; omega)
      have A9251 := loc2t (s 2 + q)
      have w9252 := Wc (s 2) (s 2 + q) (by ring)
      have w9253 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs9254 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs9234 hs9248; omega
      clear A9251
      have l9255 := L8 (0) (s 2 + q) (by clear * - hs9254; omega) (by clear * - hs9254; omega)
      have l9256 := L8 (0) (s 2 + q - 1) (by clear * - hs9254; omega) (by clear * - hs9254; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9237 w9252 l9255; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w9232 w9233 l9237 l9238 w9252 l9255; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9237 w9252 l9255; omega
      have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 l9237 w9247 l9250 w9252 l9255; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9237 w9252 l9255; omega
      have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 l9237 w9247 l9250 w9252 l9255; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9237 w9252 l9255; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 l9237 w9247 l9250 w9252 l9255; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9237 w9252 l9255; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9257 := L0 (1) (s 8 + q) (by clear * - hs9248; omega) (by clear * - m0 hs9248; omega)
      have l9258 := L8 (0) (s 8 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs9248; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9246 l9257; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w9233 l9238 w9246 l9257; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9246 l9257; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9246 w9247 l9257 l9258; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9246 l9257; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9246 w9247 l9257 l9258; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9246 l9257; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9246 w9247 l9257 l9258; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9246 l9257; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9259 := L1 (1) (s 8 + q) (by clear * - hs9248; omega) (by clear * - hs9248; omega)
      have l9260 := L1 (1) (s 8 + q - 1) (by clear * - hs9248; omega) (by clear * - hs9248; omega)
      have A9261 := loc2u (s 3 - q)
      have w9262 := Wc (s 3 - q) (s 3) (by ring)
      have w9263 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs9264 : s 3 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j0 j2 j3 j8 k2 p2 p3 p0 g3 g8 hs9234 w9247 hs9248 l9260 w9262 A9261; rcases A9261 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9261
      rcases hs9264 with hs9264 | hs9264
      ·
        have l9265 := L1 (0) (s 3 - q) (by clear * - hs9264; omega) (by clear * - hs9248 hs9264; omega)
        have l9266 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs9234; omega) (by clear * - hs9264; omega)
        have A9267 := loc2t (s 1 + q)
        have w9268 := Wc (s 1) (s 1 + q) (by ring)
        have w9269 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs9270 : s 1 + q = (s 3 + 0 * K) := by clear * - hs9264; omega
        clear A9267
        have l9271 := L3 (0) (s 1 + q) (by clear * - hs9264; omega) (by clear * - m3 hs9264; omega)
        have l9272 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs9234; omega) (by clear * - hs9264; omega)
        have A9273 := loc2t (s 2 + q)
        have w9274 := Wc (s 2) (s 2 + q) (by ring)
        have w9275 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs9276 : s 2 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 j8 k4 k6 p2 p3 p4 p5 p6 p7 p0 g3 g5 g7 g8 w9232 hs9234 l9237 w9247 l9260 hs9264 w9274 w9275 A9273; rcases A9273 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A9273
        rcases hs9276 with hs9276 | hs9276 | hs9276 | hs9276 | hs9276 | hs9276
        ·
          have l9277 := L4 (0) (s 2 + q) (by clear * - hs9276; omega) (by clear * - m4 hs9276; omega)
          have l9278 := L3 (0) (s 2 + q - 1) (by clear * - hs9248 hs9264; omega) (by clear * - hs9276; omega)
          have A9279 := loc2t (s 4 + q)
          have w9280 := Wc (s 4) (s 4 + q) (by ring)
          have w9281 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
          have hs9282 : ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j0 j2 j3 j8 k2 p2 p3 p4 p0 g3 g8 hs9234 w9247 hs9248 l9260 hs9276 w9281 A9279; rcases A9279 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A9279
          have l9283 := L1 (1) (s 4 + q) (by clear * - hs9282; omega) (by clear * - hs9282; omega)
          have l9284 := L1 (1) (s 4 + q - 1) (by clear * - hs9282; omega) (by clear * - hs9282; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p0 g0 g8 w9232 l9237 w9247 l9260 w9274 l9277 w9280 l9283; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9237 w9274 l9277 w9280 l9283; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9274 l9277 w9280 l9283; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9262 l9265 w9274 l9277 w9280 l9283; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w9262 l9265 w9280 l9283; omega
          have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 p0 g5 g7 g8 w9232 l9237 w9247 l9260 w9274 l9277 w9280 l9283; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p0 g6 g8 w9232 l9237 w9247 l9260 w9274 l9277 w9280 l9283; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 p0 g5 g7 g8 w9232 l9237 w9247 l9260 w9274 l9277 w9280 l9283; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w9233 l9238 w9247 l9260; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9285 := L4 (0) (s 2 + q) (by clear * - hs9276; omega) (by clear * - hs9276; omega)
          have l9286 := L4 (0) (s 2 + q - 1) (by clear * - hs9276; omega) (by clear * - hs9276; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p2 p0 g0 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9285 l9286; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w9232 l9237 w9274 w9275 l9285 l9286; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w9274 w9275 l9285 l9286; omega
          have e3 : v 3 = 1 := by clear * - j3 p2 p3 g3 w9262 l9265 w9274 w9275 l9285 l9286; omega
          have e4 : v 4 = -1 := by clear * - j4 p2 p4 g4 w9262 l9265 w9275 l9286; omega
          have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 p2 p5 p6 p7 p8 p0 g5 g7 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9285 l9286; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p2 p0 g6 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9285 l9286; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 p2 p5 p6 p7 p8 p0 g5 g7 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9285 l9286; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w9233 l9238 w9247 l9260; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9287 := L6 (0) (s 2 + q) (by clear * - hs9276; omega) (by clear * - m6 hs9276; omega)
          have l9288 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs9276; omega) (by clear * - hs9276; omega)
          have A9289 := loc2t (s 6 + q)
          have w9290 := Wc (s 6) (s 6 + q) (by ring)
          have w9291 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs9292 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j4 j5 j8 k2 k4 p2 p3 p4 p5 p6 p0 g3 g5 g8 hs9234 w9247 l9260 hs9264 w9275 hs9276 l9288 w9291 A9289; rcases A9289 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A9289
          have l9293 := L1 (1) (s 6 + q) (by clear * - hs9292; omega) (by clear * - hs9292; omega)
          have l9294 := L1 (1) (s 6 + q - 1) (by clear * - hs9292; omega) (by clear * - hs9292; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p0 g0 g8 w9232 l9237 w9247 l9260 w9274 l9287 w9290 l9293; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9237 w9274 l9287 w9290 l9293; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9274 l9287 w9290 l9293; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9262 l9265 w9274 l9287 w9290 l9293; omega
          have e4 : v 4 = -1 := by clear * - j0 j8 k4 p0 g4 g8 w9232 l9237 w9247 l9260 w9274 l9287 w9290 l9293; omega
          have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j8 k4 p2 p3 p4 p5 p0 g3 g5 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9287 l9288 w9290 l9293; omega
          have e6 : v 6 = -1 := by clear * - j6 p2 p6 g6 w9275 l9288 w9290 l9293; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 p8 g7 w9247 l9260 w9290 l9293; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w9233 l9238 w9247 l9260; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9295 := L6 (0) (s 2 + q) (by clear * - hs9276; omega) (by clear * - hs9276; omega)
          have l9296 := L6 (0) (s 2 + q - 1) (by clear * - hs9276; omega) (by clear * - hs9276; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p2 p0 g0 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9295 l9296; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w9232 l9237 w9274 w9275 l9295 l9296; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w9274 w9275 l9295 l9296; omega
          have e3 : v 3 = 1 := by clear * - j3 p2 p3 g3 w9262 l9265 w9274 w9275 l9295 l9296; omega
          have e4 : v 4 = -1 := by clear * - j0 j8 k4 p2 p0 g4 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9295 l9296; omega
          have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j8 k4 k6 p2 p3 p4 p5 p6 p0 g3 g5 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9295 l9296; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p2 p0 g6 g8 w9232 l9237 w9247 l9260 w9274 w9275 l9295 l9296; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 p8 g7 w9247 l9260 w9275 l9296; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w9233 l9238 w9247 l9260; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9297 := L8 (0) (s 2 + q) (by clear * - hs9276; omega) (by clear * - hq1 hs9234; omega)
          have l9298 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs9276; omega) (by clear * - hs9276; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9237 w9274 l9297; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w9232 w9233 l9237 l9238 w9274 l9297; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9237 w9274 l9297; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w9233 l9238 w9262 l9265 w9274 l9297; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9237 w9274 l9297; omega
          have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 w9233 l9237 l9238 w9247 l9260 w9274 l9297; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9237 w9274 l9297; omega
          have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 w9233 l9237 l9238 w9247 l9260 w9274 l9297; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9237 w9274 l9297; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9299 := L8 (0) (s 2 + q) (by clear * - hs9276; omega) (by clear * - hs9276; omega)
          have l9300 := L8 (0) (s 2 + q - 1) (by clear * - hs9276; omega) (by clear * - hs9276; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9237 w9274 l9299; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w9232 w9233 l9237 l9238 w9274 l9299; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9237 w9274 l9299; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w9233 l9238 w9262 l9265 w9274 l9299; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9237 w9274 l9299; omega
          have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 w9233 l9237 l9238 w9247 l9260 w9274 l9299; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9237 w9274 l9299; omega
          have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 w9233 l9237 l9238 w9247 l9260 w9274 l9299; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9237 w9274 l9299; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9301 := L1 (0) (s 3 - q) (by clear * - hs9264; omega) (by clear * - hs9264; omega)
        have l9302 := L1 (0) (s 3 - q - 1) (by clear * - hs9264; omega) (by clear * - hs9264; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p3 p0 g0 g8 w9232 l9237 w9247 l9260 w9263 l9302; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p3 g1 w9232 l9237 w9263 l9302; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w9263 l9302; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w9262 w9263 l9301 l9302; omega
        have e4 : v 4 = -1 := by clear * - j0 j8 k4 p3 p0 g4 g8 w9232 l9237 w9247 l9260 w9263 l9302; omega
        have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 g8 w9232 l9237 w9247 l9260 w9263 l9302; omega
        have e6 : v 6 = -1 := by clear * - j0 j8 k6 p3 p0 g6 g8 w9232 l9237 w9247 l9260 w9263 l9302; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 g8 w9232 l9237 w9247 l9260 w9263 l9302; omega
        have e8 : v 8 = -1 := by clear * - j8 p0 g8 w9233 l9238 w9247 l9260; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9303 := L2 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have l9304 := L2 (0) (s 0 + q - 1) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w9232 w9233 l9303 l9304; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w9232 w9233 l9303 l9304; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w9232 w9233 l9303 l9304; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k8 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 w9233 l9303 l9304; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w9232 w9233 l9303 l9304; omega
    have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k8 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 w9233 l9303 l9304; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w9232 w9233 l9303 l9304; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k6 k8 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 w9232 w9233 l9303 l9304; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w9232 w9233 l9303 l9304; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9305 := L4 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - m4 hs9234; omega)
    have l9306 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs9234; omega) (by clear * - hs9234; omega)
    have A9307 := loc2u (s 0 - q)
    have w9308 := Wc (s 0 - q) (s 0) (by ring)
    have w9309 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9310 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k2 k4 k6 p1 p2 p3 p4 p5 p8 p0 g1 g3 g5 g6 g8 hs9234 w9308 w9309 A9307; rcases A9307 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9307
    rcases hs9310 with hs9310 | hs9310 | hs9310 | hs9310 | hs9310
    ·
      have l9311 := L4 (-1) (s 0 - q) (by clear * - hs9310; omega) (by clear * - hs9310; omega)
      have l9312 := L4 (-1) (s 0 - q - 1) (by clear * - hs9310; omega) (by clear * - hs9310; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w9232 l9305 w9309 l9312; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w9232 w9233 l9305 l9306 w9309 l9312; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w9232 l9305 w9309 l9312; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w9232 w9233 l9305 l9306 w9309 l9312; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w9232 l9305 w9309 l9312; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w9232 l9305 w9309 l9312; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w9232 l9305 w9309 l9312; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w9232 l9305 w9309 l9312; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w9232 l9305 w9309 l9312; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9313 := L6 (-1) (s 0 - q) (by clear * - hs9310; omega) (by clear * - m6 hs9310; omega)
      have l9314 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs9310; omega) (by clear * - hs9310; omega)
      have A9315 := loc2t (s 4 + q)
      have w9316 := Wc (s 4) (s 4 + q) (by ring)
      have w9317 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9318 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j8 p8 p0 g0 g8 w9232 hs9234 l9305 hs9310 w9316 A9315; rcases A9315 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9315
      rcases hs9318 with hs9318 | hs9318 | hs9318
      ·
        have l9319 := L6 (0) (s 4 + q) (by clear * - hs9318; omega) (by clear * - hs9318; omega)
        have l9320 := L6 (0) (s 4 + q - 1) (by clear * - hs9318; omega) (by clear * - hs9318; omega)
        have A9321 := loc2t (s 6 + q)
        have w9322 := Wc (s 6) (s 6 + q) (by ring)
        have w9323 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs9324 : s 6 + q = (s 0 + 1 * K) := by clear * - hs9310; omega
        clear A9321
        have l9325 := L0 (1) (s 6 + q) (by clear * - hs9310; omega) (by clear * - m0 hs9310; omega)
        have l9326 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs9310; omega) (by clear * - hs9310; omega)
        have A9327 := loc2t (s 7 + q)
        have w9328 := Wc (s 7) (s 7 + q) (by ring)
        have w9329 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs9330 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m7 m8 hlast j0 j3 j8 p3 p8 p0 g0 g3 g8 w9233 hs9234 l9306 hs9310 hs9318 w9328 A9327; rcases A9327 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A9327
        rcases hs9330 with hs9330 | hs9330 | hs9330 | hs9330
        ·
          have l9331 := L1 (1) (s 7 + q) (by clear * - hs9330; omega) (by clear * - m1 hs9330; omega)
          have l9332 := L0 (1) (s 7 + q - 1) (by clear * - hA m0 m1 m2 m3 hs9234 hs9318; omega) (by clear * - hs9330; omega)
          have A9333 := loc2t (s 1 + q)
          have w9334 := Wc (s 1) (s 1 + q) (by ring)
          have w9335 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
          have hs9336 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m7 j0 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p8 p0 g3 g5 g8 hs9234 w9309 l9314 hs9318 hs9324 w9328 hs9330 l9331 w9335 A9333; rcases A9333 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A9333
          have l9337 := L6 (0) (s 1 + q) (by clear * - hs9336; omega) (by clear * - hs9336; omega)
          have l9338 := L6 (0) (s 1 + q - 1) (by clear * - hs9336; omega) (by clear * - hs9336; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p8 p0 g0 g8 w9308 l9313 w9328 l9331 w9334 l9337; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9308 l9313 w9334 l9337; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p8 p0 g2 g8 w9308 l9313 w9328 l9331 w9334 l9337; omega
          have e3 : v 3 = 1 := by clear * - j0 j2 j3 j8 k2 p2 p3 p4 p8 p0 g3 g8 w9308 l9313 w9317 l9320 w9328 l9331; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w9316 w9317 l9319 l9320; omega
          have e5 : v 5 = 1 := by clear * - j5 j8 p5 p8 p0 g5 g8 w9309 l9314 w9316 l9319 w9328 l9331 w9334 l9337; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p8 p0 g6 g8 w9308 l9313 w9328 l9331 w9334 l9337; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9328 l9331 w9334 l9337; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p0 g8 w9308 l9313 w9328 l9331 w9334 l9337; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9339 := L1 (1) (s 7 + q) (by clear * - hs9330; omega) (by clear * - hs9330; omega)
          have l9340 := L1 (1) (s 7 + q - 1) (by clear * - hs9330; omega) (by clear * - hs9330; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p7 p8 p0 g0 g8 w9308 l9313 w9328 w9329 l9339 l9340; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p7 g1 w9308 l9313 w9329 l9340; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p7 p8 p0 g2 g8 w9308 l9313 w9328 w9329 l9339 l9340; omega
          have e3 : v 3 = 1 := by clear * - j0 j2 j3 j8 k2 p2 p3 p4 p8 p0 g3 g8 w9308 l9313 w9317 l9320 w9328 l9339; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w9316 w9317 l9319 l9320; omega
          have e5 : v 5 = 1 := by clear * - j5 j8 p5 p7 p8 p0 g5 g8 w9309 l9314 w9316 l9319 w9328 w9329 l9339 l9340; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p7 p8 p0 g6 g8 w9308 l9313 w9328 w9329 l9339 l9340; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w9328 w9329 l9339 l9340; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p7 p8 p0 g8 w9308 l9313 w9328 w9329 l9339 l9340; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9341 := L3 (1) (s 7 + q) (by clear * - hs9330; omega) (by clear * - m3 hs9330; omega)
          have l9342 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs9330; omega) (by clear * - hs9330; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p4 p8 p0 g0 g8 w9308 l9313 w9317 l9320 w9328 l9341; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 p0 g1 g3 g8 w9308 l9313 w9317 l9320 w9328 l9341; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p4 p8 p0 g2 g8 w9308 l9313 w9317 l9320 w9328 l9341; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 p7 g3 w9317 l9320 w9329 l9342; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w9316 w9317 l9319 l9320; omega
          have e5 : v 5 = 1 := by clear * - j5 j8 p4 p5 p8 p0 g5 g8 w9309 l9314 w9316 w9317 l9319 l9320 w9328 l9341; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p4 p8 p0 g6 g8 w9308 l9313 w9317 l9320 w9328 l9341; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w9317 l9320 w9328 l9341; omega
          have e8 : v 8 = -1 := by clear * - j8 p8 p0 g8 w9233 l9306 w9328 l9341; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
        ·
          have l9343 := L3 (1) (s 7 + q) (by clear * - hs9330; omega) (by clear * - hs9330; omega)
          have l9344 := L3 (1) (s 7 + q - 1) (by clear * - hs9330; omega) (by clear * - hs9330; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p4 p8 p0 g0 g8 w9308 l9313 w9317 l9320 w9328 l9343; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 p0 g1 g3 g8 w9308 l9313 w9317 l9320 w9328 l9343; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p4 p8 p0 g2 g8 w9308 l9313 w9317 l9320 w9328 l9343; omega
          have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j8 k2 p1 p2 p3 p4 p8 p0 g1 g3 g8 w9308 l9313 w9317 l9320 w9328 l9343; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w9316 w9317 l9319 l9320; omega
          have e5 : v 5 = 1 := by clear * - j5 j8 p4 p5 p8 p0 g5 g8 w9309 l9314 w9316 w9317 l9319 l9320 w9328 l9343; omega
          have e6 : v 6 = -1 := by clear * - j0 j8 k6 p4 p8 p0 g6 g8 w9308 l9313 w9317 l9320 w9328 l9343; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w9317 l9320 w9328 l9343; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 p0 g8 w9308 l9313 w9317 l9320 w9328 l9343; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9345 := L8 (0) (s 4 + q) (by clear * - hs9318; omega) (by clear * - m4 m5 hs9310; omega)
        have l9346 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs9318; omega) (by clear * - hs9318; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9305 w9316 l9345; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9232 w9233 l9305 l9306 w9316 l9345; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9305 w9316 l9345; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9232 w9233 l9305 l9306 w9316 l9345; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9305 w9316 l9345; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p0 g5 w9309 l9314 w9316 l9345; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9305 w9316 l9345; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 p0 g5 g7 w9232 w9233 l9305 l9306 w9316 w9317 l9345 l9346; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9305 w9316 l9345; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9347 := L8 (0) (s 4 + q) (by clear * - hs9318; omega) (by clear * - hs9318; omega)
        have l9348 := L8 (0) (s 4 + q - 1) (by clear * - hs9318; omega) (by clear * - hs9318; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9305 w9316 l9347; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9232 w9233 l9305 l9306 w9316 l9347; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9305 w9316 l9347; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9232 w9233 l9305 l9306 w9316 l9347; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9305 w9316 l9347; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p0 g5 w9309 l9314 w9316 l9347; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9305 w9316 l9347; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w9232 l9305 w9316 l9347; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9305 w9316 l9347; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9349 := L6 (-1) (s 0 - q) (by clear * - hs9310; omega) (by clear * - hs9310; omega)
      have l9350 := L6 (-1) (s 0 - q - 1) (by clear * - hs9310; omega) (by clear * - hs9310; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w9308 w9309 l9349 l9350; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w9233 l9306 w9308 w9309 l9349 l9350; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w9308 w9309 l9349 l9350; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w9233 l9306 w9308 w9309 l9349 l9350; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w9308 w9309 l9349 l9350; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w9308 w9309 l9349 l9350; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w9308 w9309 l9349 l9350; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w9308 w9309 l9349 l9350; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w9308 w9309 l9349 l9350; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9351 := L8 (-1) (s 0 - q) (by clear * - hs9310; omega) (by clear * - hq1 hq2; omega)
      have l9352 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs9310; omega) (by clear * - hs9310; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9308 l9351; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9233 l9306 w9308 l9351; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9308 l9351; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9233 l9306 w9308 l9351; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9308 l9351; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9308 w9309 l9351 l9352; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9308 l9351; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9308 w9309 l9351 l9352; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9308 l9351; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9353 := L8 (-1) (s 0 - q) (by clear * - hs9310; omega) (by clear * - hs9310; omega)
      have l9354 := L8 (-1) (s 0 - q - 1) (by clear * - hs9310; omega) (by clear * - hs9310; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9308 l9353; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9233 l9306 w9308 l9353; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9308 l9353; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w9233 l9306 w9308 l9353; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9308 l9353; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9308 l9353; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9308 l9353; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9308 l9353; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9308 l9353; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9355 := L4 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have l9356 := L4 (0) (s 0 + q - 1) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w9232 w9233 l9355 l9356; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w9232 w9233 l9355 l9356; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w9232 w9233 l9355 l9356; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w9232 w9233 l9355 l9356; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w9232 w9233 l9355 l9356; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w9232 w9233 l9355 l9356; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w9232 w9233 l9355 l9356; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w9232 w9233 l9355 l9356; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w9232 w9233 l9355 l9356; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9357 := L6 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - m6 hs9234; omega)
    have l9358 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs9234; omega) (by clear * - hs9234; omega)
    have A9359 := loc2t (s 6 + q)
    have w9360 := Wc (s 6) (s 6 + q) (by ring)
    have w9361 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs9362 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j7 p7 g7 hs9234 w9360 A9359; rcases A9359 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9359
    rcases hs9362 with hs9362 | hs9362 | hs9362
    ·
      have l9363 := L6 (0) (s 6 + q) (by clear * - hs9362; omega) (by clear * - hs9362; omega)
      have l9364 := L6 (0) (s 6 + q - 1) (by clear * - hs9362; omega) (by clear * - hs9362; omega)
      have A9365 := loc2t (s 1 + q)
      have w9366 := Wc (s 1) (s 1 + q) (by ring)
      have w9367 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs9368 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs9234 hs9362; omega
      clear A9365
      have l9369 := L6 (0) (s 1 + q) (by clear * - hs9368; omega) (by clear * - hs9368; omega)
      have l9370 := L6 (0) (s 1 + q - 1) (by clear * - hs9368; omega) (by clear * - hs9368; omega)
      have A9371 := loc2t (s 2 + q)
      have w9372 := Wc (s 2) (s 2 + q) (by ring)
      have w9373 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs9374 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs9362 hs9368; omega
      clear A9371
      have l9375 := L6 (0) (s 2 + q) (by clear * - hs9374; omega) (by clear * - hs9374; omega)
      have l9376 := L6 (0) (s 2 + q - 1) (by clear * - hs9374; omega) (by clear * - hs9374; omega)
      have A9377 := loc2t (s 3 + q)
      have w9378 := Wc (s 3) (s 3 + q) (by ring)
      have w9379 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs9380 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs9362 hs9368; omega
      clear A9377
      have l9381 := L6 (0) (s 3 + q) (by clear * - hs9380; omega) (by clear * - hs9380; omega)
      have l9382 := L6 (0) (s 3 + q - 1) (by clear * - hs9380; omega) (by clear * - hs9380; omega)
      have A9383 := loc2t (s 4 + q)
      have w9384 := Wc (s 4) (s 4 + q) (by ring)
      have w9385 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9386 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs9362 hs9368; omega
      clear A9383
      have l9387 := L6 (0) (s 4 + q) (by clear * - hs9386; omega) (by clear * - hs9386; omega)
      have l9388 := L6 (0) (s 4 + q - 1) (by clear * - hs9386; omega) (by clear * - hs9386; omega)
      have A9389 := loc2t (s 5 + q)
      have w9390 := Wc (s 5) (s 5 + q) (by ring)
      have w9391 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs9392 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 hs9362 hs9368; omega
      clear A9389
      have l9393 := L6 (0) (s 5 + q) (by clear * - hs9392; omega) (by clear * - hs9392; omega)
      have l9394 := L6 (0) (s 5 + q - 1) (by clear * - hs9392; omega) (by clear * - hs9392; omega)
      have A9395 := loc2t (s 7 + q)
      have w9396 := Wc (s 7) (s 7 + q) (by ring)
      have w9397 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs9398 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) ∨ s 7 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) ∨ s 7 + q = (s 5 + 1 * K) ∨ ((s 5 + 1 * K) < s 7 + q ∧ s 7 + q < (s 6 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j5 j8 k2 k4 p1 p2 p3 p4 p5 p6 p8 p0 g1 g3 g5 g8 w9232 hs9234 l9357 w9361 hs9362 l9364 w9396 A9395; rcases A9395 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9395
      rcases hs9398 with hs9398 | hs9398 | hs9398 | hs9398 | hs9398 | hs9398
      ·
        have l9399 := L1 (1) (s 7 + q) (by clear * - hs9398; omega) (by clear * - m1 hs9398; omega)
        have l9400 := L0 (1) (s 7 + q - 1) (by clear * - hA hs9234 hs9362; omega) (by clear * - hs9398; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p0 g0 g8 w9232 l9357 w9366 l9369 w9396 l9399; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9357 w9366 l9369; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9366 l9369 w9372 l9375; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9372 l9375 w9378 l9381; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w9378 l9381 w9384 l9387; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w9361 l9364 w9384 l9387; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w9361 l9364; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9366 l9369 w9396 l9399; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p0 g8 w9232 l9357 w9366 l9369 w9396 l9399; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9401 := L1 (1) (s 7 + q) (by clear * - hs9398; omega) (by clear * - hs9398; omega)
        have l9402 := L1 (1) (s 7 + q - 1) (by clear * - hs9398; omega) (by clear * - hs9398; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p0 g0 g8 w9232 l9357 w9366 l9369 w9396 l9401; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9357 w9366 l9369; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9366 l9369 w9372 l9375; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9372 l9375 w9378 l9381; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w9378 l9381 w9384 l9387; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w9361 l9364 w9384 l9387; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w9361 l9364; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9366 l9369 w9396 l9401; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p0 g8 w9232 l9357 w9366 l9369 w9396 l9401; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9403 := L3 (1) (s 7 + q) (by clear * - hs9398; omega) (by clear * - m3 hs9398; omega)
        have l9404 := L2 (1) (s 7 + q - 1) (by clear * - m2 hs9398; omega) (by clear * - hs9398; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p0 g0 g8 w9232 l9357 w9378 l9381 w9396 l9403; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9357 w9366 l9369; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9366 l9369 w9372 l9375; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9372 l9375 w9378 l9381; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w9378 l9381 w9384 l9387; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w9361 l9364 w9384 l9387; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w9361 l9364; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9378 l9381 w9396 l9403; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p0 g8 w9232 l9357 w9378 l9381 w9396 l9403; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9405 := L3 (1) (s 7 + q) (by clear * - hs9398; omega) (by clear * - hs9398; omega)
        have l9406 := L3 (1) (s 7 + q - 1) (by clear * - hs9398; omega) (by clear * - hs9398; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p8 p0 g0 g8 w9232 l9357 w9378 l9381 w9396 l9405; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9357 w9366 l9369; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9366 l9369 w9372 l9375; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9372 l9375 w9378 l9381; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w9378 l9381 w9384 l9387; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w9361 l9364 w9384 l9387; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w9361 l9364; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9378 l9381 w9396 l9405; omega
        have e8 : v 8 = -1 := by clear * - j0 j8 k8 p8 p0 g8 w9232 l9357 w9378 l9381 w9396 l9405; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9407 := L5 (1) (s 7 + q) (by clear * - hs9398; omega) (by clear * - m7 m8 hlast hs9234; omega)
        have l9408 := L4 (1) (s 7 + q - 1) (by clear * - m4 hs9398; omega) (by clear * - hs9398; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p6 p8 p0 g0 g8 w9232 l9357 w9361 l9364 w9396 l9407; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9357 w9366 l9369; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9366 l9369 w9372 l9375; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9372 l9375 w9378 l9381; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w9378 l9381 w9384 l9387; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w9361 l9364 w9384 l9387; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w9361 l9364; omega
        have e7 : v 7 = 1 := by clear * - j7 p6 p7 g7 w9361 l9364 w9396 l9407; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 p0 g8 w9233 l9358 w9396 l9407; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
      ·
        have l9409 := L5 (1) (s 7 + q) (by clear * - hs9398; omega) (by clear * - hs9398; omega)
        have l9410 := L5 (1) (s 7 + q - 1) (by clear * - hs9398; omega) (by clear * - hs9398; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p6 p8 p0 g0 g8 w9232 l9357 w9361 l9364 w9396 l9409; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9232 l9357 w9366 l9369; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9366 l9369 w9372 l9375; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 g3 w9372 l9375 w9378 l9381; omega
        have e4 : v 4 = -1 := by clear * - j4 p4 g4 w9378 l9381 w9384 l9387; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w9361 l9364 w9384 l9387; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w9361 l9364; omega
        have e7 : v 7 = 1 := by clear * - j7 p6 p7 g7 w9361 l9364 w9396 l9409; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 p0 g8 w9233 l9358 w9396 l9409; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9411 := L8 (0) (s 6 + q) (by clear * - hs9362; omega) (by clear * - hq1 hs9234; omega)
      have l9412 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs9362; omega) (by clear * - hs9362; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9357 w9360 l9411; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w9232 w9233 l9357 l9358 w9360 l9411; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9357 w9360 l9411; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w9232 w9233 l9357 l9358 w9360 l9411; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9357 w9360 l9411; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w9232 w9233 l9357 l9358 w9360 l9411; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9357 w9360 l9411; omega
      have e7 : v 7 = 1 := by clear * - j7 p6 p7 p0 g7 w9233 l9358 w9360 w9361 l9411 l9412; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9357 w9360 l9411; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
    ·
      have l9413 := L8 (0) (s 6 + q) (by clear * - hs9362; omega) (by clear * - hs9362; omega)
      have l9414 := L8 (0) (s 6 + q - 1) (by clear * - hs9362; omega) (by clear * - hs9362; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9357 w9360 l9413; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w9232 w9233 l9357 l9358 w9360 l9413; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9357 w9360 l9413; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w9232 w9233 l9357 l9358 w9360 l9413; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9357 w9360 l9413; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 p0 g1 g3 g5 w9232 w9233 l9357 l9358 w9360 l9413; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9357 w9360 l9413; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w9232 l9357 w9360 l9413; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9357 w9360 l9413; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9415 := L6 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have l9416 := L6 (0) (s 0 + q - 1) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w9232 w9233 l9415 l9416; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w9232 w9233 l9415 l9416; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w9232 w9233 l9415 l9416; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w9232 w9233 l9415 l9416; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w9232 w9233 l9415 l9416; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k6 p1 p2 p3 p4 p5 p6 g1 g3 g5 w9232 w9233 l9415 l9416; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w9232 w9233 l9415 l9416; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w9232 w9233 l9415 l9416; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w9232 w9233 l9415 l9416; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9417 := L8 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l9418 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs9234; omega) (by clear * - hs9234; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9417; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9232 w9233 l9417 l9418; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9417; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9232 w9233 l9417 l9418; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9417; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9232 w9233 l9417 l9418; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9417; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9232 w9233 l9417 l9418; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9417; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
  ·
    have l9419 := L8 (0) (s 0 + q) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have l9420 := L8 (0) (s 0 + q - 1) (by clear * - hs9234; omega) (by clear * - hs9234; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w9232 l9419; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9232 l9419; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w9232 l9419; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9232 l9419; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w9232 l9419; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9232 l9419; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w9232 l9419; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 w9232 l9419; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w9232 l9419; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T35
theorem sub9442 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs9425 : s 0 + q = (s 2 + 0 * K))
    (hs9432 : s 2 - q = (s 0 + 0 * K))
    (hs9439 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w9423 := Wc (s 0) (s 0 + q) (by ring)
  have w9424 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l9426 := L2 (0) (s 0 + q) (by clear * - hs9425; omega) (by clear * - m2 hs9425; omega)
  have l9427 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9425; omega) (by clear * - hs9425; omega)
  have w9430 := Wc (s 2 - q) (s 2) (by ring)
  have w9431 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l9433 := L0 (0) (s 2 - q) (by clear * - hs9425; omega) (by clear * - m0 hs9425; omega)
  have l9434 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs9425; omega) (by clear * - hs9425; omega)
  have w9437 := Wc (s 7) (s 7 + q) (by ring)
  have w9438 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l9440 := L0 (1) (s 7 + q) (by clear * - hs9439; omega) (by clear * - hs9439; omega)
  have l9441 := L0 (1) (s 7 + q - 1) (by clear * - hs9439; omega) (by clear * - hs9439; omega)
  have A9443 := loc2t (s 8 + q)
  have w9444 := Wc (s 8) (s 8 + q) (by ring)
  have w9445 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs9446 : s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 g8 hs9425 hs9439 w9444 A9443; rcases A9443 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9443
  rcases hs9446 with hs9446 | hs9446
  ·
    have l9447 := L1 (1) (s 8 + q) (by clear * - hs9446; omega) (by clear * - m1 hs9446; omega)
    have l9448 := L0 (1) (s 8 + q - 1) (by clear * - m7 hs9439; omega) (by clear * - hs9446; omega)
    have A9449 := loc2u (s 1 - q)
    have w9450 := Wc (s 1 - q) (s 1) (by ring)
    have w9451 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9452 : s 1 - q = (s 8 - 1 * K) := by clear * - hs9446; omega
    clear A9449
    have l9453 := L8 (-1) (s 1 - q) (by clear * - hs9446; omega) (by clear * - m8 hlast hs9452; omega)
    have l9454 := L7 (-1) (s 1 - q - 1) (by clear * - hs9439; omega) (by clear * - hs9452; omega)
    have A9455 := loc2u (s 0 - q)
    have w9456 := Wc (s 0 - q) (s 0) (by ring)
    have w9457 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9458 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m1 m2 m3 j0 j3 j4 j5 j6 j7 j8 k4 k6 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 g8 hs9425 w9437 hs9439 l9440 hs9446 w9456 w9457 A9455; rcases A9455 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9455
    rcases hs9458 with hs9458 | hs9458
    ·
      have l9459 := L4 (-1) (s 0 - q) (by clear * - hs9458; omega) (by clear * - m4 hs9458; omega)
      have l9460 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs9458; omega) (by clear * - hs9458; omega)
      have A9461 := loc2t (s 4 + q)
      have w9462 := Wc (s 4) (s 4 + q) (by ring)
      have w9463 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9464 : s 4 + q = (s 0 + 1 * K) := by clear * - hs9458; omega
      clear A9461
      have l9465 := L0 (1) (s 4 + q) (by clear * - hs9458; omega) (by clear * - m4 m5 m6 hs9439; omega)
      have l9466 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs9458; omega) (by clear * - hs9464; omega)
      have A9467 := loc2t (s 5 + q)
      have w9468 := Wc (s 5) (s 5 + q) (by ring)
      have w9469 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs9470 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 hs9439 hs9458; omega
      clear A9467
      have l9471 := L0 (1) (s 5 + q) (by clear * - hs9470; omega) (by clear * - hs9470; omega)
      have l9472 := L0 (1) (s 5 + q - 1) (by clear * - hs9470; omega) (by clear * - hs9470; omega)
      have A9473 := loc2t (s 6 + q)
      have w9474 := Wc (s 6) (s 6 + q) (by ring)
      have w9475 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs9476 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 hs9439 hs9464; omega
      clear A9473
      have l9477 := L0 (1) (s 6 + q) (by clear * - hs9476; omega) (by clear * - hs9476; omega)
      have l9478 := L0 (1) (s 6 + q - 1) (by clear * - hs9476; omega) (by clear * - hs9476; omega)
      have A9479 := loc2u (s 4 - q)
      have w9480 := Wc (s 4 - q) (s 4) (by ring)
      have w9481 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - hq1 hA m1 m6 j5 j7 j8 p4 p5 p8 p0 g5 g7 g8 hs9425 w9438 hs9439 l9441 w9457 hs9458 l9460 w9468 l9471 w9480 w9481 A9479; rcases A9479 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l9482 := L6 (-1) (s 0 - q) (by clear * - hs9458; omega) (by clear * - hs9439; omega)
      have l9483 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs9458; omega) (by clear * - hs9458; omega)
      have A9484 := loc2t (s 2 + q)
      have w9485 := Wc (s 2) (s 2 + q) (by ring)
      have w9486 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs9487 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m7 j0 j1 j3 j4 j5 j6 j7 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9423 hs9425 l9426 w9437 hs9439 l9440 hs9458 w9485 w9486 A9484; rcases A9484 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9484
      have l9488 := L7 (0) (s 2 + q) (by clear * - hs9487; omega) (by clear * - hs9487; omega)
      have l9489 := L7 (0) (s 2 + q - 1) (by clear * - hs9487; omega) (by clear * - hs9487; omega)
      have A9490 := loc2t (s 4 + q)
      have w9491 := Wc (s 4) (s 4 + q) (by ring)
      have w9492 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9493 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 k6 p5 p6 p7 p0 g5 g7 w9423 l9426 hs9446 hs9458 w9485 hs9487 l9488 w9491 A9490; rcases A9490 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9490
      have l9494 := L7 (0) (s 4 + q) (by clear * - hs9493; omega) (by clear * - hs9493; omega)
      have l9495 := L7 (0) (s 4 + q - 1) (by clear * - hs9493; omega) (by clear * - hs9493; omega)
      have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p2 p5 p6 p7 g5 g7 w9424 l9427 w9437 l9440 w9486 l9489 w9491 l9494; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w9437 l9440 w9486 l9489; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w9485 w9486 l9488 l9489; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w9485 l9488 w9492 l9495; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w9491 w9492 l9494 l9495; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 k6 p2 p5 p6 p7 g5 g7 w9424 l9427 w9437 l9440 w9486 l9489 w9491 l9494; omega
      have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p2 p5 p6 p7 g5 g7 w9424 l9427 w9437 l9440 w9486 l9489 w9491 l9494; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w9437 w9438 l9440 l9441; omega
      have e8 : v 8 = 1 := by clear * - j8 p2 p8 p0 g8 w9424 l9427 w9486 l9489; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T1
  ·
    have l9496 := L1 (1) (s 8 + q) (by clear * - hs9446; omega) (by clear * - hs9446; omega)
    have l9497 := L1 (1) (s 8 + q - 1) (by clear * - hs9446; omega) (by clear * - hs9446; omega)
    have A9498 := loc2u (s 1 - q)
    have w9499 := Wc (s 1 - q) (s 1) (by ring)
    have w9500 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9501 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - hs9439 hs9446; omega
    clear A9498
    have l9502 := L7 (-1) (s 1 - q) (by clear * - hs9439; omega) (by clear * - hs9446; omega)
    have l9503 := L7 (-1) (s 1 - q - 1) (by clear * - hs9439; omega) (by clear * - hs9446; omega)
    have A9504 := loc2u (s 0 - q)
    have w9505 := Wc (s 0 - q) (s 0) (by ring)
    have w9506 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9507 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m2 m3 j1 j2 j5 j7 j8 p1 p2 p5 p7 p0 g1 g2 g5 g7 g8 hs9425 w9437 hs9439 l9440 w9445 hs9446 l9497 w9505 w9506 A9504; rcases A9504 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9504
    rcases hs9507 with hs9507 | hs9507
    ·
      have l9508 := L4 (-1) (s 0 - q) (by clear * - hs9507; omega) (by clear * - m4 hs9507; omega)
      have l9509 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs9507; omega) (by clear * - hs9507; omega)
      have A9510 := loc2t (s 4 + q)
      have w9511 := Wc (s 4) (s 4 + q) (by ring)
      have w9512 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9513 : s 4 + q = (s 0 + 1 * K) := by clear * - hs9507; omega
      clear A9510
      have l9514 := L0 (1) (s 4 + q) (by clear * - hs9507; omega) (by clear * - m4 m5 m6 hs9439; omega)
      have l9515 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs9507; omega) (by clear * - hs9507; omega)
      have A9516 := loc2t (s 5 + q)
      have w9517 := Wc (s 5) (s 5 + q) (by ring)
      have w9518 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs9519 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 hs9439 hs9507; omega
      clear A9516
      have l9520 := L0 (1) (s 5 + q) (by clear * - hs9519; omega) (by clear * - hs9519; omega)
      have l9521 := L0 (1) (s 5 + q - 1) (by clear * - hs9519; omega) (by clear * - hs9519; omega)
      have A9522 := loc2t (s 6 + q)
      have w9523 := Wc (s 6) (s 6 + q) (by ring)
      have w9524 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs9525 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 hs9439 hs9507; omega
      clear A9522
      have l9526 := L0 (1) (s 6 + q) (by clear * - hs9525; omega) (by clear * - hs9525; omega)
      have l9527 := L0 (1) (s 6 + q - 1) (by clear * - hs9525; omega) (by clear * - hs9525; omega)
      have A9528 := loc2u (s 4 - q)
      have w9529 := Wc (s 4 - q) (s 4) (by ring)
      have w9530 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - hq1 hA m6 j1 j5 j8 p1 p4 p5 p0 g1 g5 g8 hs9425 hs9439 w9445 hs9446 l9497 w9506 hs9507 l9509 w9517 l9520 w9529 w9530 A9528; rcases A9528 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l9531 := L6 (-1) (s 0 - q) (by clear * - hs9507; omega) (by clear * - hs9439; omega)
      have l9532 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs9507; omega) (by clear * - hs9507; omega)
      have A9533 := loc2t (s 2 + q)
      have w9534 := Wc (s 2) (s 2 + q) (by ring)
      have w9535 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs9536 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 j0 j3 j4 j5 j6 j7 j8 k4 k6 p2 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 g8 w9423 w9424 hs9425 l9426 l9427 hs9439 hs9446 hs9507 w9534 w9535 A9533; rcases A9533 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9533
      have l9537 := L7 (0) (s 2 + q) (by clear * - hs9536; omega) (by clear * - hs9536; omega)
      have l9538 := L7 (0) (s 2 + q - 1) (by clear * - hs9536; omega) (by clear * - hs9536; omega)
      have A9539 := loc2t (s 4 + q)
      have w9540 := Wc (s 4) (s 4 + q) (by ring)
      have w9541 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9542 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m2 m3 m4 m5 j0 j5 j6 j7 k6 p5 p6 p7 p0 g5 g7 w9423 l9426 hs9439 hs9446 hs9507 w9534 hs9536 l9537 w9540 A9539; rcases A9539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9539
      have l9543 := L7 (0) (s 4 + q) (by clear * - hs9542; omega) (by clear * - hs9542; omega)
      have l9544 := L7 (0) (s 4 + q - 1) (by clear * - hs9542; omega) (by clear * - hs9542; omega)
      have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 p8 g5 g7 w9424 l9427 w9437 l9440 w9445 l9497 w9540 l9543; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p8 g1 w9437 l9440 w9445 l9497; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 p8 g2 w9445 l9497 w9534 l9537; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w9534 l9537 w9541 l9544; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w9540 w9541 l9543 l9544; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 p8 g5 g7 w9424 l9427 w9437 l9440 w9445 l9497 w9540 l9543; omega
      have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 p8 g5 g7 w9424 l9427 w9437 l9440 w9445 l9497 w9540 l9543; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w9437 w9438 l9440 l9441; omega
      have e8 : v 8 = 1 := by clear * - j8 p0 g8 w9424 l9427 w9445 l9497; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T1

theorem sub9435 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs9425 : s 0 + q = (s 2 + 0 * K))
    (hs9432 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w9423 := Wc (s 0) (s 0 + q) (by ring)
  have w9424 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l9426 := L2 (0) (s 0 + q) (by clear * - hs9425; omega) (by clear * - m2 hs9425; omega)
  have l9427 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9425; omega) (by clear * - hs9425; omega)
  have w9430 := Wc (s 2 - q) (s 2) (by ring)
  have w9431 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l9433 := L0 (0) (s 2 - q) (by clear * - hs9425; omega) (by clear * - m0 hs9425; omega)
  have l9434 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs9425; omega) (by clear * - hs9425; omega)
  have A9436 := loc2t (s 7 + q)
  have w9437 := Wc (s 7) (s 7 + q) (by ring)
  have w9438 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs9439 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j7 j8 p8 p0 g7 g8 w9424 hs9425 l9427 w9438 A9436; rcases A9436 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9436
  rcases hs9439 with hs9439 | hs9439
  ·
    have l9440 := L0 (1) (s 7 + q) (by clear * - hs9439; omega) (by clear * - hs9439; omega)
    have l9441 := L0 (1) (s 7 + q - 1) (by clear * - hs9439; omega) (by clear * - hs9439; omega)
    exact sub9442 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs9425 hs9432 hs9439
  ·
    have l9545 := L1 (1) (s 7 + q) (by clear * - hs9439; omega) (by clear * - m7 m8 hlast hs9425; omega)
    have l9546 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs9439; omega) (by clear * - hs9439; omega)
    have A9547 := loc2t (s 8 + q)
    have w9548 := Wc (s 8) (s 8 + q) (by ring)
    have w9549 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs9550 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m7 m8 hlast hs9425 hs9439; omega
    clear A9547
    have l9551 := L1 (1) (s 8 + q) (by clear * - hs9550; omega) (by clear * - hs9550; omega)
    have l9552 := L1 (1) (s 8 + q - 1) (by clear * - hs9550; omega) (by clear * - hs9550; omega)
    have A9553 := loc2u (s 1 - q)
    have w9554 := Wc (s 1 - q) (s 1) (by ring)
    have w9555 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs9556 : s 1 - q = (s 7 - 1 * K) := by clear * - hs9439; omega
    clear A9553
    have l9557 := L7 (-1) (s 1 - q) (by clear * - hs9439; omega) (by clear * - hs9550; omega)
    have l9558 := L6 (-1) (s 1 - q - 1) (by clear * - m6 hs9439; omega) (by clear * - hs9439; omega)
    have A9559 := loc2u (s 0 - q)
    have w9560 := Wc (s 0 - q) (s 0) (by ring)
    have w9561 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9562 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hA m2 m3 m4 m5 j1 j5 j7 j8 p1 p5 p7 p8 p0 g1 g5 g7 g8 w9423 hs9425 l9426 w9437 l9545 w9560 w9561 A9559; rcases A9559 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9559
    rcases hs9562 with hs9562 | hs9562
    ·
      have l9563 := L4 (-1) (s 0 - q) (by clear * - hs9562; omega) (by clear * - m4 hs9562; omega)
      have l9564 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs9562; omega) (by clear * - hs9562; omega)
      have A9565 := loc2t (s 4 + q)
      have w9566 := Wc (s 4) (s 4 + q) (by ring)
      have w9567 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9568 : s 4 + q = (s 0 + 1 * K) := by clear * - hs9562; omega
      clear A9565
      have l9569 := L0 (1) (s 4 + q) (by clear * - hs9562; omega) (by clear * - m4 m5 m6 hs9439; omega)
      have l9570 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs9562; omega) (by clear * - hs9562; omega)
      have A9571 := loc2t (s 5 + q)
      have w9572 := Wc (s 5) (s 5 + q) (by ring)
      have w9573 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs9574 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 hs9439 hs9562; omega
      clear A9571
      have l9575 := L0 (1) (s 5 + q) (by clear * - hs9574; omega) (by clear * - hs9574; omega)
      have l9576 := L0 (1) (s 5 + q - 1) (by clear * - hs9574; omega) (by clear * - hs9574; omega)
      have A9577 := loc2t (s 6 + q)
      have w9578 := Wc (s 6) (s 6 + q) (by ring)
      have w9579 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs9580 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 hs9439 hs9562; omega
      clear A9577
      have l9581 := L0 (1) (s 6 + q) (by clear * - hs9580; omega) (by clear * - hs9580; omega)
      have l9582 := L0 (1) (s 6 + q - 1) (by clear * - hs9580; omega) (by clear * - hs9580; omega)
      have A9583 := loc2u (s 4 - q)
      have w9584 := Wc (s 4 - q) (s 4) (by ring)
      have w9585 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      exfalso; (clear * - hA m2 m3 m6 m7 m8 hlast j1 j5 j8 p1 p4 p5 p8 p0 g1 g5 g8 hs9425 w9437 hs9439 l9545 w9561 hs9562 l9564 w9572 hs9574 l9575 w9584 w9585 A9583; rcases A9583 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l9586 := L6 (-1) (s 0 - q) (by clear * - hs9562; omega) (by clear * - m6 hs9562; omega)
      have l9587 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs9562; omega) (by clear * - hs9562; omega)
      have A9588 := loc2t (s 2 + q)
      have w9589 := Wc (s 2) (s 2 + q) (by ring)
      have w9590 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs9591 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 j1 j7 j8 p1 p2 p7 p8 p0 g1 g7 g8 w9423 w9424 hs9425 l9426 l9427 w9437 l9545 hs9550 hs9562 w9589 w9590 A9588; rcases A9588 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9588
      have l9592 := L7 (0) (s 2 + q) (by clear * - hs9591; omega) (by clear * - hs9591; omega)
      have l9593 := L7 (0) (s 2 + q - 1) (by clear * - hs9591; omega) (by clear * - hs9591; omega)
      have A9594 := loc2t (s 4 + q)
      have w9595 := Wc (s 4) (s 4 + q) (by ring)
      have w9596 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs9597 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m0 m2 m3 m4 m5 m6 j0 j5 j6 j7 k6 p5 p6 p7 p0 g5 g7 w9423 l9426 hs9550 hs9562 w9589 hs9591 l9592 w9595 A9594; rcases A9594 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9594
      have l9598 := L7 (0) (s 4 + q) (by clear * - hs9597; omega) (by clear * - hs9597; omega)
      have l9599 := L7 (0) (s 4 + q - 1) (by clear * - hs9597; omega) (by clear * - hs9597; omega)
      have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w9423 w9424 l9426 l9427 w9437 l9545 w9589 l9592 w9595 l9598; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w9423 l9426 w9437 l9545 w9589 l9592; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w9437 l9545 w9589 l9592; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w9589 l9592 w9596 l9599; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w9595 w9596 l9598 l9599; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w9423 w9424 l9426 l9427 w9437 l9545 w9589 l9592 w9595 l9598; omega
      have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 g5 g7 w9423 w9424 l9426 l9427 w9437 l9545 w9589 l9592 w9595 l9598; omega
      have e7 : v 7 = 1 := by clear * - j7 g7 w9423 l9426 w9438 l9546 w9589 l9592; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 p0 g8 w9424 l9427 w9437 l9545; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T1

theorem sub9428 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    (hs9425 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w9423 := Wc (s 0) (s 0 + q) (by ring)
  have w9424 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l9426 := L2 (0) (s 0 + q) (by clear * - hs9425; omega) (by clear * - m2 hs9425; omega)
  have l9427 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9425; omega) (by clear * - hs9425; omega)
  have A9429 := loc2u (s 2 - q)
  have w9430 := Wc (s 2 - q) (s 2) (by ring)
  have w9431 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs9432 : s 2 - q = (s 0 + 0 * K) := by clear * - hs9425; omega
  clear A9429
  have l9433 := L0 (0) (s 2 - q) (by clear * - hs9425; omega) (by clear * - m0 hs9425; omega)
  have l9434 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs9425; omega) (by clear * - hs9425; omega)
  exact sub9435 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs9425 hs9432

theorem sub9421 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A9422 := loc2t (s 0 + q)
  have w9423 := Wc (s 0) (s 0 + q) (by ring)
  have w9424 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs9425 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g7 g8 w9423 w9424 A9422; rcases A9422 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9422
  rcases hs9425 with hs9425 | hs9425 | hs9425
  ·
    have l9426 := L2 (0) (s 0 + q) (by clear * - hs9425; omega) (by clear * - m2 hs9425; omega)
    have l9427 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs9425; omega) (by clear * - hs9425; omega)
    exact sub9428 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs9425
  ·
    have l9600 := L4 (0) (s 0 + q) (by clear * - hs9425; omega) (by clear * - m4 hs9425; omega)
    have l9601 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs9425; omega) (by clear * - hs9425; omega)
    have A9602 := loc2u (s 0 - q)
    have w9603 := Wc (s 0 - q) (s 0) (by ring)
    have w9604 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs9605 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j5 j6 j7 j8 k6 p5 p6 p7 p8 p0 g5 g7 g8 w9423 hs9425 l9600 w9603 w9604 A9602; rcases A9602 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9602
    have l9606 := L6 (-1) (s 0 - q) (by clear * - hs9605; omega) (by clear * - m6 hs9605; omega)
    have l9607 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs9605; omega) (by clear * - hs9605; omega)
    have A9608 := loc2t (s 4 + q)
    have w9609 := Wc (s 4) (s 4 + q) (by ring)
    have w9610 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9611 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p4 p7 p8 p0 g7 g8 w9423 w9424 hs9425 l9600 l9601 w9603 hs9605 l9606 w9609 w9610 A9608; rcases A9608 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9608
    have l9612 := L7 (0) (s 4 + q) (by clear * - hs9611; omega) (by clear * - hs9611; omega)
    have l9613 := L7 (0) (s 4 + q - 1) (by clear * - hs9611; omega) (by clear * - hs9611; omega)
    have A9614 := loc2t (s 2 + q)
    have w9615 := Wc (s 2) (s 2 + q) (by ring)
    have w9616 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs9617 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j1 j3 j5 j7 p1 p2 p3 p4 p5 p7 g1 g3 g5 g7 w9423 hs9425 l9600 w9609 w9610 hs9611 l9612 l9613 w9615 w9616 A9614; rcases A9614 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9614
    rcases hs9617 with hs9617 | hs9617 | hs9617
    ·
      have l9618 := L4 (0) (s 2 + q) (by clear * - hs9617; omega) (by clear * - hs9617; omega)
      have l9619 := L4 (0) (s 2 + q - 1) (by clear * - hs9617; omega) (by clear * - hs9617; omega)
      have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w9423 l9600 w9616 l9619; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w9615 w9616 l9618 l9619; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w9609 w9610 l9612 l9613 w9615 l9618; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w9609 w9610 l9612 l9613; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9423 l9600 w9603 l9606 w9609 l9612; omega
      have e8 : v 8 = 1 := by clear * - j8 p4 p8 p0 g8 w9424 l9601 w9610 l9613; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T1
    ·
      have l9620 := L6 (0) (s 2 + q) (by clear * - hs9617; omega) (by clear * - m6 hs9617; omega)
      have l9621 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs9617; omega) (by clear * - hs9617; omega)
      have A9622 := loc2t (s 6 + q)
      have w9623 := Wc (s 6) (s 6 + q) (by ring)
      have w9624 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs9625 : s 6 + q = (s 0 + 1 * K) := by clear * - hs9605; omega
      clear A9622
      have l9626 := L0 (1) (s 6 + q) (by clear * - hs9605; omega) (by clear * - m0 hs9605; omega)
      have l9627 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs9605; omega) (by clear * - hs9605; omega)
      have A9628 := loc2u (s 2 - q)
      have w9629 := Wc (s 2 - q) (s 2) (by ring)
      have w9630 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs9631 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 8 - 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j3 j5 j6 j7 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g5 g7 w9423 hs9425 l9600 w9609 w9610 hs9611 l9612 l9613 hs9617 w9629 w9630 A9628; rcases A9628 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A9628
      have l9632 := L7 (-1) (s 2 - q) (by clear * - hs9631; omega) (by clear * - hs9631; omega)
      have l9633 := L7 (-1) (s 2 - q - 1) (by clear * - hs9631; omega) (by clear * - hs9631; omega)
      have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w9423 l9600 w9609 l9612 w9630 l9633; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w9629 w9630 l9632 l9633; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w9610 l9613 w9629 l9632; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w9609 w9610 l9612 l9613; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w9609 l9612 w9616 l9621 w9630 l9633; omega
      have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9423 l9600 w9603 l9606 w9609 l9612; omega
      have e8 : v 8 = 1 := by clear * - j8 p4 p8 p0 g8 w9424 l9601 w9610 l9613; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T1
    ·
      have l9634 := L7 (0) (s 2 + q) (by clear * - hs9617; omega) (by clear * - hs9617; omega)
      have l9635 := L7 (0) (s 2 + q - 1) (by clear * - hs9617; omega) (by clear * - hs9617; omega)
      have e0 : v 0 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w9423 l9600 w9609 l9612 w9616 l9635; omega
      have e2 : v 2 = -1 := by clear * - j2 g2 w9615 w9616 l9634 l9635; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w9610 l9613 w9615 l9634; omega
      have e4 : v 4 = -1 := by clear * - j4 g4 w9609 w9610 l9612 l9613; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e6 : v 6 = -2 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 g5 g7 w9423 w9424 l9600 l9601 w9609 w9610 l9612 l9613; omega
      have e7 : v 7 = 1 := by clear * - j7 p7 g7 w9423 l9600 w9603 l9606 w9609 l9612; omega
      have e8 : v 8 = 1 := by clear * - j8 p4 p8 p0 g8 w9424 l9601 w9610 l9613; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T1
  ·
    have l9636 := L6 (0) (s 0 + q) (by clear * - hs9425; omega) (by clear * - m6 hs9425; omega)
    have l9637 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs9425; omega) (by clear * - hs9425; omega)
    have A9638 := loc2t (s 6 + q)
    have w9639 := Wc (s 6) (s 6 + q) (by ring)
    have w9640 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w9424 hs9425 l9637 w9639 w9640 A9638; rcases A9638 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub9641 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A9642 := loc2t (s 6 + q)
  have w9643 := Wc (s 6) (s 6 + q) (by ring)
  have w9644 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs9645 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ s 6 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 6 + q ∧ s 6 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j5 j6 j7 j8 k2 p2 p5 p6 p7 p8 p0 g2 g5 g6 g7 g8 w9643 w9644 A9642; rcases A9642 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A9642
  rcases hs9645 with hs9645 | hs9645 | hs9645 | hs9645 | hs9645 | hs9645
  ·
    have l9646 := L7 (0) (s 6 + q) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have l9647 := L7 (0) (s 6 + q - 1) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have A9648 := loc2t (s 4 + q)
    have w9649 := Wc (s 4) (s 4 + q) (by ring)
    have w9650 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs9651 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j5 j6 p5 p6 g5 g6 w9643 hs9645 l9646 w9649 A9648; rcases A9648 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9648
    have l9652 := L4 (0) (s 4 + q) (by clear * - hs9651; omega) (by clear * - hs9651; omega)
    have l9653 := L4 (0) (s 4 + q - 1) (by clear * - hs9651; omega) (by clear * - hs9651; omega)
    have A9654 := loc2t (s 0 + q)
    have w9655 := Wc (s 0) (s 0 + q) (by ring)
    have w9656 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs9657 : ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 hlast hs9645 hs9651; omega
    clear A9654
    have l9658 := L4 (0) (s 0 + q) (by clear * - hs9657; omega) (by clear * - hs9657; omega)
    have l9659 := L4 (0) (s 0 + q - 1) (by clear * - hs9657; omega) (by clear * - hs9657; omega)
    have A9660 := loc2t (s 1 + q)
    have w9661 := Wc (s 1) (s 1 + q) (by ring)
    have w9662 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs9663 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 hlast hs9645 hs9651; omega
    clear A9660
    have l9664 := L4 (0) (s 1 + q) (by clear * - hs9663; omega) (by clear * - hs9663; omega)
    have l9665 := L4 (0) (s 1 + q - 1) (by clear * - hs9663; omega) (by clear * - hs9663; omega)
    have A9666 := loc2t (s 2 + q)
    have w9667 := Wc (s 2) (s 2 + q) (by ring)
    have w9668 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs9669 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 hlast hs9645 hs9651; omega
    clear A9666
    have l9670 := L4 (0) (s 2 + q) (by clear * - hs9669; omega) (by clear * - hs9669; omega)
    have l9671 := L4 (0) (s 2 + q - 1) (by clear * - hs9669; omega) (by clear * - hs9669; omega)
    have A9672 := loc2t (s 3 + q)
    have w9673 := Wc (s 3) (s 3 + q) (by ring)
    have w9674 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs9675 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m5 m8 hlast hs9645 hs9651; omega
    clear A9672
    have l9676 := L4 (0) (s 3 + q) (by clear * - hs9675; omega) (by clear * - hs9675; omega)
    have l9677 := L4 (0) (s 3 + q - 1) (by clear * - hs9675; omega) (by clear * - hs9675; omega)
    have A9678 := loc2t (s 5 + q)
    have w9679 := Wc (s 5) (s 5 + q) (by ring)
    have w9680 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m8 hlast j5 j6 p6 g5 g6 w9643 hs9645 l9646 hs9651 w9680 A9678; rcases A9678 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9681 := L1 (1) (s 6 + q) (by clear * - hs9645; omega) (by clear * - m1 hs9645; omega)
    have l9682 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs9645; omega) (by clear * - hs9645; omega)
    have A9683 := loc2t (s 0 + q)
    have w9684 := Wc (s 0) (s 0 + q) (by ring)
    have w9685 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs9686 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m5 j0 j2 j3 j4 j5 j7 j8 k2 k4 p2 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 g8 w9643 w9644 hs9645 l9681 l9682 w9684 w9685 A9683; rcases A9683 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9683
    have l9687 := L4 (0) (s 0 + q) (by clear * - hs9686; omega) (by clear * - m4 hs9686; omega)
    have l9688 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs9686; omega) (by clear * - hs9686; omega)
    have A9689 := loc2t (s 1 + q)
    have w9690 := Wc (s 1) (s 1 + q) (by ring)
    have w9691 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m6 m7 m8 hlast j0 j2 j3 j4 j5 j7 j8 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g5 g7 g8 w9643 w9644 hs9645 l9681 l9682 w9690 w9691 A9689; rcases A9689 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9692 := L1 (1) (s 6 + q) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have l9693 := L1 (1) (s 6 + q - 1) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have A9694 := loc2t (s 0 + q)
    have w9695 := Wc (s 0) (s 0 + q) (by ring)
    have w9696 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs9697 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m2 m3 m6 m7 m8 hlast j0 j2 j3 j4 j5 j7 j8 k2 k4 p2 p3 p4 p5 p7 p8 p0 g3 g5 g7 g8 w9643 hs9645 l9692 w9695 w9696 A9694; rcases A9694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9694
    have l9698 := L4 (0) (s 0 + q) (by clear * - hs9697; omega) (by clear * - m4 hs9697; omega)
    have l9699 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs9697; omega) (by clear * - hs9697; omega)
    have A9700 := loc2t (s 1 + q)
    have w9701 := Wc (s 1) (s 1 + q) (by ring)
    have w9702 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs9703 : s 1 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m2 m3 m4 m6 m7 m8 hlast j0 j2 j3 j4 j7 j8 k2 k4 p1 p2 p3 p4 p7 p8 p0 g3 g7 g8 w9643 hs9645 l9692 w9695 l9698 w9701 w9702 A9700; rcases A9700 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9700
    have l9704 := L5 (0) (s 1 + q) (by clear * - hs9703; omega) (by clear * - hq1 hs9645; omega)
    have l9705 := L4 (0) (s 1 + q - 1) (by clear * - m0 hs9697; omega) (by clear * - hs9703; omega)
    have A9706 := loc2t (s 2 + q)
    have w9707 := Wc (s 2) (s 2 + q) (by ring)
    have w9708 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs9709 : s 2 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m2 m3 m6 j0 j3 j4 j7 j8 k4 p2 p3 p4 p7 p8 p0 g3 g7 g8 w9643 hs9645 l9692 w9695 hs9697 l9698 hs9703 w9707 w9708 A9706; rcases A9706 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A9706
    have l9710 := L8 (0) (s 2 + q) (by clear * - hs9709; omega) (by clear * - hq1 m2 m3 hs9697; omega)
    have l9711 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs9709; omega) (by clear * - hs9709; omega)
    have A9712 := loc2t (s 3 + q)
    have w9713 := Wc (s 3) (s 3 + q) (by ring)
    have w9714 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs9715 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 hs9697 hs9709; omega
    clear A9712
    have l9716 := L8 (0) (s 3 + q) (by clear * - hs9715; omega) (by clear * - hs9715; omega)
    have l9717 := L8 (0) (s 3 + q - 1) (by clear * - hs9715; omega) (by clear * - hs9715; omega)
    have A9718 := loc2t (s 4 + q)
    have w9719 := Wc (s 4) (s 4 + q) (by ring)
    have w9720 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m4 m5 m6 m7 j0 j2 j3 j7 j8 k2 p2 p3 p4 p7 p8 p0 g3 g7 g8 w9643 l9692 w9695 hs9697 l9698 hs9709 hs9715 w9719 w9720 A9718; rcases A9718 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9721 := L2 (1) (s 6 + q) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have l9722 := L2 (1) (s 6 + q - 1) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have A9723 := loc2t (s 0 + q)
    have w9724 := Wc (s 0) (s 0 + q) (by ring)
    have w9725 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m6 m7 m8 hlast j0 j3 j4 j5 j6 j7 j8 k4 p3 p4 p5 p6 p7 p8 p0 g3 g5 g6 g7 g8 w9643 hs9645 l9721 w9724 A9723; rcases A9723 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9726 := L3 (1) (s 6 + q) (by clear * - hs9645; omega) (by clear * - m3 hs9645; omega)
    have l9727 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs9645; omega) (by clear * - hs9645; omega)
    have A9728 := loc2t (s 0 + q)
    have w9729 := Wc (s 0) (s 0 + q) (by ring)
    have w9730 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 m8 hlast j0 j4 j5 j7 j8 k4 p4 p5 p7 p8 p0 g5 g7 g8 w9643 hs9645 l9726 w9729 w9730 A9728; rcases A9728 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l9731 := L3 (1) (s 6 + q) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have l9732 := L3 (1) (s 6 + q - 1) (by clear * - hs9645; omega) (by clear * - hs9645; omega)
    have A9733 := loc2t (s 0 + q)
    have w9734 := Wc (s 0) (s 0 + q) (by ring)
    have w9735 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 m7 m8 hlast j0 j4 j5 j6 j7 j8 k4 p4 p5 p6 p7 p8 p0 g5 g6 g7 g8 w9643 hs9645 l9731 w9734 A9733; rcases A9733 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
