import Mathlib

/-!
# B15 price-separation dichotomy, lines 4319/1495 (conditional packaging)

Part `lean-d9a2b1d9e9e4`, notes `n-6f2c1d8826`, `n-b8b089e579`.

`CheapSix`, `Shield`, `stock`, `W`, `MarkRequired`,
`ResidualOwnerRequired` and `OriginalActiveBuyer` have no landed Lean
definitions pinning them to the catalogue objects, so they are abstract
parameters here and every routing fact from the notes is an explicit
hypothesis. Proved unconditionally: the exact affine arithmetic of both
Guarded B15 lines (`B % 576 = 82`, `F % 4608 = 946`, closed forms in `u`),
the dichotomy by cases on `CheapSix F`, and strict price separation
between the two branches when `1 ≤ K` and `0 < B`.

This does NOT prove Residual-owner existence, does not discharge either
callback (`noDivergentOrbit` / `noNontrivialCycle`), and does not prove
Collatz.
-/

namespace B15Dichotomy4319

/-- Line 4319: `z = 19 + 27u`, `S = 10282519090 + 7247757312z`,
`B = 36S + 10`, `F = 42892210 + 30233088z`. Exact closed forms. -/
theorem line4319 (u : ℕ) :
    let z := 19 + 27 * u
    let S := 10282519090 + 7247757312 * z
    let B := 36 * S + 10
    let F := 42892210 + 30233088 * z
    B = 5327636688658 + 7044820107264 * u ∧
    F = 617320882 + 816293376 * u ∧
    B % 576 = 82 ∧ F % 4608 = 946 ∧ 0 < B := by
  intro z S B F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [z, S, B, F] <;> omega

/-- Line 1495: `z = 213 + 243u`, same `S`, `B`, `F` formulas. -/
theorem line1495 (u : ℕ) :
    let z := 213 + 243 * u
    let S := 10282519090 + 7247757312 * z
    let B := 36 * S + 10
    let F := 42892210 + 30233088 * z
    B = 55945973755666 + 63403380965376 * u ∧
    F = 6482539954 + 7346640384 * u ∧
    B % 576 = 82 ∧ F % 4608 = 946 ∧ 0 < B := by
  intro z S B F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [z, S, B, F] <;> omega

/-- The dichotomy. All catalogue routing facts are explicit hypotheses:
Shield iff CheapSix (n-6f2c1d8826), the two stock values, the two `W`
values under `OriginalActiveBuyer`, and Mark/Residual necessity on the
`¬CheapSix` branch (n-b8b089e579). `K` is the critical-original price
multiplier, with `1 ≤ K` stated explicitly. -/
theorem dichotomy
    (CheapSix Shield MarkRequired ResidualOwnerRequired
      OriginalActiveBuyer : ℕ → Prop)
    (stock W : ℕ → ℕ) (K B F : ℕ)
    (hBuyer : OriginalActiveBuyer B) (hK : 1 ≤ K)
    (hShieldIff : Shield B ↔ CheapSix F)
    (hStockCheap : CheapSix F → stock B = 2 ^ 30 * B)
    (hWCheap : CheapSix F → W B = K * 2 ^ 30 * B)
    (hStockNot : ¬ CheapSix F → 2 ^ 96 * B ≤ stock B)
    (hWNot : ¬ CheapSix F → W B = B)
    (hMark : ¬ CheapSix F → MarkRequired B)
    (hResidual : ¬ CheapSix F → ResidualOwnerRequired B) :
    (CheapSix F ∧ Shield B ∧ stock B = 2 ^ 30 * B ∧ W B = K * 2 ^ 30 * B) ∨
    (¬ CheapSix F ∧ ¬ Shield B ∧ 2 ^ 96 * B ≤ stock B ∧ W B = B ∧
      MarkRequired B ∧ ResidualOwnerRequired B) := by
  by_cases h : CheapSix F
  · exact Or.inl ⟨h, hShieldIff.mpr h, hStockCheap h, hWCheap h⟩
  · exact Or.inr ⟨h, fun hs => h (hShieldIff.mp hs), hStockNot h,
      hWNot h, hMark h, hResidual h⟩

/-- Strict separation: on the CheapSix branch the price `K * 2^30 * B`
strictly exceeds the `¬CheapSix` price `B`, and the CheapSix stock
`2^30 * B` is strictly below the `¬CheapSix` stock floor `2^96 * B`,
whenever `1 ≤ K` and `0 < B` (both lines have `0 < B` by the arithmetic
above). So the two branches cannot coincide. -/
theorem price_separation_strict {K B : ℕ} (hK : 1 ≤ K) (hB : 0 < B) :
    B < K * 2 ^ 30 * B ∧ 2 ^ 30 * B < 2 ^ 96 * B := by
  constructor
  · calc B = 1 * B := (one_mul B).symm
      _ < K * 2 ^ 30 * B := by
          apply Nat.mul_lt_mul_of_lt_of_le (by omega : 1 < K * 2 ^ 30)
            (le_refl B) hB
  · apply Nat.mul_lt_mul_of_lt_of_le _ (le_refl B) hB
    exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

end B15Dichotomy4319
