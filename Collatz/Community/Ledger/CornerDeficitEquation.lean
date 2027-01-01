import Mathlib.Tactic

/-!
Corner equation for normalised deficits (part `lean-724e6da09622`):
the corner step is `u' = 9 * u - 1`.  This file formalizes the
equivalence with the centred form about the fixed point `1 / 8`, the
iteration formula, and sign/monotonicity consequences.  The donor
counting bound that uses this equation is not proved here.
-/

namespace CornerDeficitEquation

/-- The corner step on normalised deficits. -/
noncomputable def cornerStep (u : ℝ) : ℝ := 9 * u - 1

/-- Fixed point of the corner step. -/
theorem cornerStep_fixed : cornerStep (1 / 8) = 1 / 8 := by
  simp [cornerStep]; norm_num

/-- Corner equation in centred form: `u' = 9u - 1` iff the centred
deficit is multiplied by `9`. -/
theorem corner_equation_iff (u u' : ℝ) :
    u' = 9 * u - 1 ↔ u' - 1 / 8 = 9 * (u - 1 / 8) := by
  constructor <;> intro h <;> linarith

/-- The corner step in centred coordinates. -/
theorem cornerStep_sub_fixed (u : ℝ) :
    cornerStep u - 1 / 8 = 9 * (u - 1 / 8) := by
  simp [cornerStep]; ring

/-- Iteration: after `n` corner steps the centred deficit is scaled
by `9 ^ n`. -/
theorem corner_iterate (u : ℕ → ℝ)
    (hstep : ∀ n, u (n + 1) = 9 * u n - 1) :
    ∀ n, u n - 1 / 8 = 9 ^ n * (u 0 - 1 / 8) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have h := corner_equation_iff (u n) (u (n + 1))
      have hcentred : u (n + 1) - 1 / 8 = 9 * (u n - 1 / 8) :=
        h.mp (hstep n)
      rw [hcentred, ih, pow_succ]
      ring

/-- Above the fixed point, the corner step strictly increases the
deficit; below it, strictly decreases it. -/
theorem cornerStep_gt_of_gt {u : ℝ} (hu : 1 / 8 < u) :
    u < cornerStep u := by
  simp [cornerStep]; linarith

theorem cornerStep_lt_of_lt {u : ℝ} (hu : u < 1 / 8) :
    cornerStep u < u := by
  simp [cornerStep]; linarith

/-- The corner step is strictly monotone. -/
theorem cornerStep_strictMono : StrictMono cornerStep := by
  intro a b hab
  simp [cornerStep]
  linarith

/-- Injectivity: equal corner outputs come from equal deficits, so the
corner equation determines the predecessor deficit uniquely. -/
theorem cornerStep_injective : Function.Injective cornerStep :=
  cornerStep_strictMono.injective

/-- Explicit inverse: `u = (u' + 1) / 9`. -/
theorem corner_predecessor (u u' : ℝ) (h : u' = 9 * u - 1) :
    u = (u' + 1) / 9 := by linarith

end CornerDeficitEquation
