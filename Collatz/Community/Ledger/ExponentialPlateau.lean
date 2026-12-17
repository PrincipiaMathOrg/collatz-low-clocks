import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exponential bound kills a positive plateau

Abstract limit core of tcejvan19's part `lean-ec0076145882`
(verification/formalization of the stated limit argument, not a new
mechanism).

If `0 ≤ R D ≤ Real.exp (-c * D)` for all `D : ℕ` and `c > 0`, then
`R D → 0`, moreover `D * R D → 0` (i.e. `R D / (1 / D) → 0`), and in
particular there is no positive plateau: no `ε > 0` satisfies
`ε ≤ R D` for all `D`.

Explicit remaining links (not proved here): identification of `R` with
the actual remaining-mergers residual, the exponential bound itself for
that residual, any density identification, and composition toward
`noDivergentOrbit` / `noNontrivialCycle`.  Neither callback is
discharged; Collatz is not proved.
-/

open Filter Topology

namespace ExponentialPlateau

/-- The exponential bound rewritten as a geometric bound with ratio
`Real.exp (-c) ∈ (0, 1)`. -/
theorem bound_pow {R : ℕ → ℝ} {c : ℝ}
    (hR : ∀ D : ℕ, R D ≤ Real.exp (-c * D)) (D : ℕ) :
    R D ≤ Real.exp (-c) ^ D := by
  have h := hR D
  rwa [show (-c * (D : ℝ)) = D * (-c) by ring, Real.exp_nat_mul] at h

theorem exp_neg_mem {c : ℝ} (hc : 0 < c) :
    0 < Real.exp (-c) ∧ Real.exp (-c) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- `R D → 0` by squeezing between `0` and `(exp (-c))^D`. -/
theorem tendsto_zero {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ D : ℕ, 0 ≤ R D)
    (hR : ∀ D : ℕ, R D ≤ Real.exp (-c * D)) :
    Tendsto R atTop (𝓝 0) := by
  obtain ⟨hpos, hlt⟩ := exp_neg_mem hc
  exact squeeze_zero h0 (bound_pow hR)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt)

/-- `D * R D → 0`: the residual is `o(1 / D)`. -/
theorem tendsto_mul_zero {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ D : ℕ, 0 ≤ R D)
    (hR : ∀ D : ℕ, R D ≤ Real.exp (-c * D)) :
    Tendsto (fun D : ℕ => (D : ℝ) * R D) atTop (𝓝 0) := by
  obtain ⟨hpos, hlt⟩ := exp_neg_mem hc
  refine squeeze_zero (g := fun D : ℕ => (D : ℝ) * Real.exp (-c) ^ D)
    (fun D => ?_) (fun D => ?_) ?_
  · exact mul_nonneg (Nat.cast_nonneg D) (h0 D)
  · exact mul_le_mul_of_nonneg_left (bound_pow hR D) (Nat.cast_nonneg D)
  · have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
    have hlim := hcomp.const_mul c⁻¹
    simp only [pow_one, mul_zero] at hlim
    refine hlim.congr (fun D => ?_)
    have hexp : Real.exp (-c) ^ D = Real.exp (-(c * D)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    simp only [Function.comp_apply]
    field_simp

/-- Ratio form: `R D / (1 / D) → 0`. -/
theorem tendsto_div_inv_zero {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ D : ℕ, 0 ≤ R D)
    (hR : ∀ D : ℕ, R D ≤ Real.exp (-c * D)) :
    Tendsto (fun D : ℕ => R D / (1 / (D : ℝ))) atTop (𝓝 0) := by
  refine (tendsto_mul_zero hc h0 hR).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  field_simp

/-- No positive plateau: `R` cannot stay above any `ε > 0`. -/
theorem no_positive_plateau {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ D : ℕ, 0 ≤ R D)
    (hR : ∀ D : ℕ, R D ≤ Real.exp (-c * D)) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ D : ℕ, ε ≤ R D := by
  rintro ⟨ε, hε, hplateau⟩
  have hev := (tendsto_order.mp (tendsto_zero hc h0 hR)).2 ε hε
  obtain ⟨D, hD⟩ := hev.exists
  exact absurd (hplateau D) (not_le.mpr hD)

/-- Eventually below any positive threshold. -/
theorem eventually_lt {R : ℕ → ℝ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (h0 : ∀ D : ℕ, 0 ≤ R D)
    (hR : ∀ D : ℕ, R D ≤ Real.exp (-c * D)) :
    ∀ᶠ D : ℕ in atTop, R D < ε :=
  (tendsto_order.mp (tendsto_zero hc h0 hR)).2 ε hε

#print axioms tendsto_zero
#print axioms tendsto_mul_zero
#print axioms tendsto_div_inv_zero
#print axioms no_positive_plateau
#print axioms eventually_lt

end ExponentialPlateau
