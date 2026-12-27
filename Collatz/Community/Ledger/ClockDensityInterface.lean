import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Clock density from generation-cost hypotheses

Part lean-e3274788f375, interface (A) of n-bd838f5f83.

`Within n t` stands for "the orbit of `n` reaches the fixed target `a` within `t` steps"; for a
hitting time `τ_a`, take `Within n t := τ_a n ≤ t`. `src X` is the terminal-source family chosen
at scale `X`. Assume that for all `X ≥ X₀`:
* window: every `s ∈ src X` is odd with `X ≤ s < 32 X`;
* density: `c X ≤ #(src X)` with `c > 0`;
* generation cost: every `s ∈ src X` reaches `a` within `A K log X + B` steps. This is
  `n(X) ≤ K log X` together with `τ_a(s) ≤ A n(X) + B`.

Then the clock form holds: there are `δ > 0`, `C` and `Y₀` with
`δ Y ≤ #{odd n < Y : n reaches a within C log Y steps}` for all `Y ≥ Y₀`.
The constants are `δ = c/64`, `C = |A K| + |B|/log 2` and `Y₀ = 64 (X₀ + 1)`, taking `X = ⌊Y/32⌋`.

n-bd838f5f83 shows that density alone does not give this. The cost bound is the extra input,
and this theorem only states what it delivers.
-/

namespace CollatzConjecture.ClockDensityInterface

open Finset Real

open Classical in
/-- **Clock density from generation cost** (interface (A) of n-bd838f5f83). -/
theorem clock_density (Within : ℕ → ℕ → Prop) (src : ℕ → Finset ℕ) {c A K B : ℝ} {X₀ : ℕ}
    (hc : 0 < c)
    (window : ∀ X ≥ X₀, ∀ s ∈ src X, X ≤ s ∧ s < 32 * X ∧ Odd s)
    (density : ∀ X ≥ X₀, c * X ≤ (src X).card)
    (cost : ∀ X ≥ X₀, ∀ s ∈ src X, ∃ t : ℕ, (t : ℝ) ≤ A * K * Real.log X + B ∧ Within s t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      δ * (Y : ℝ) ≤ (((range Y).filter
        (fun n => Odd n ∧ ∃ t : ℕ, (t : ℝ) ≤ C * Real.log Y ∧ Within n t)).card : ℝ) := by
  refine ⟨c / 64, by positivity, |A * K| + |B| / Real.log 2, 64 * (X₀ + 1), ?_⟩
  intro Y hY
  set X := Y / 32 with hXdef
  have hX0 : X₀ ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hYX : Y ≤ 64 * X := by omega
  have hXY : X ≤ Y := by omega
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hlogXY : Real.log X ≤ Real.log Y :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hXY)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2Y : Real.log 2 ≤ Real.log Y :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ Y))
  have sub : src X ⊆ (range Y).filter
      (fun n => Odd n ∧ ∃ t : ℕ, (t : ℝ) ≤ (|A * K| + |B| / Real.log 2) * Real.log Y ∧ Within n t) := by
    intro s hs
    obtain ⟨_, hi, odd⟩ := window X hX0 s hs
    obtain ⟨t, ht, hw⟩ := cost X hX0 s hs
    rw [mem_filter, mem_range]
    refine ⟨by omega, odd, t, ?_, hw⟩
    have h1 : A * K * Real.log X ≤ |A * K| * Real.log Y :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hlogX).trans
        (mul_le_mul_of_nonneg_left hlogXY (abs_nonneg _))
    have h2 : B ≤ |B| / Real.log 2 * Real.log Y := by
      have e : |B| / Real.log 2 * Real.log 2 = |B| := div_mul_cancel₀ _ (ne_of_gt hl2)
      have m := mul_le_mul_of_nonneg_left hlog2Y (div_nonneg (abs_nonneg B) hl2.le)
      linarith [le_abs_self B]
    rw [add_mul]
    linarith
  have hcard := card_le_card sub
  have hd := density X hX0
  have hYX' : (Y : ℝ) ≤ 64 * X := by exact_mod_cast hYX
  calc c / 64 * Y ≤ c * X := by nlinarith
    _ ≤ (src X).card := hd
    _ ≤ _ := by exact_mod_cast hcard

#print axioms clock_density

end CollatzConjecture.ClockDensityInterface
