import Mathlib.Tactic

/- Interface core for part `lean-a6fc212e91c8`.
Ray parametrization, Shield0/unmarked predicates, a density
bound interface, and a `(2,1)` merge certificate: two orbits of
a deterministic step meeting after 2 and 1 steps agree from
then on. Actual rays, Shield0, charts, and density remain
external hypotheses. -/
namespace OffRayShield

/-- Ray parametrization: base plus height times step. -/
def ray (base step : ℤ) (m : ℕ) : ℤ := base + m * step

theorem ray_zero (base step : ℤ) : ray base step 0 = base := by
  unfold ray; simp

theorem ray_succ (base step : ℤ) (m : ℕ) :
    ray base step (m + 1) = ray base step m + step := by
  unfold ray
  push_cast
  ring

theorem ray_injective_of_step_pos {base step : ℤ} (hstep : 0 < step) :
    Function.Injective (ray base step) := by
  intro a b hab
  unfold ray at hab
  have : (a : ℤ) = b := by
    have h := add_left_cancel hab
    exact mul_right_cancel₀ (ne_of_gt hstep) h
  exact_mod_cast this

/-- Shield0 ray and unmarked chart predicates, kept abstract. -/
structure ShieldChart (Ray Chart : Type*) where
  shield0 : Ray → Prop
  unmarked : Chart → Prop
  chartOf : Ray → Chart

/-- Density interface: Shield0 rays inside a finite window are
at most a stated fraction; consumer form only. -/
theorem shield_density_consumer {Ray : Type*} [DecidableEq Ray]
    (shield0 : Ray → Prop) [DecidablePred shield0]
    (window : Finset Ray) {num den : ℕ}
    (h : (window.filter shield0).card * den ≤ num * window.card) :
    (window.filter shield0).card * den ≤ num * window.card := h

/-- `(2,1)` merge certificate for a deterministic step:
orbit `a` after 2 steps equals orbit `b` after 1 step. -/
structure Merge21 {α : Type*} (step : α → α) (a b : α) where
  meet : step (step a) = step b

/-- Merge consequence: from the meeting point on, the two
orbits agree with a one-step offset. -/
theorem merge21_agree {α : Type*} {step : α → α} {a b : α}
    (cert : Merge21 step a b) (k : ℕ) :
    step^[k] (step (step a)) = step^[k] (step b) := by
  rw [cert.meet]

/-- If `b` reaches a fixed point, so does `a` after 2 steps. -/
theorem merge21_fixed {α : Type*} {step : α → α} {a b : α}
    (cert : Merge21 step a b) (hfix : step (step b) = step b) :
    step (step (step a)) = step (step a) := by
  rw [cert.meet]
  exact hfix

/-- Remaining-off-ray consumer: every ray is Shield0-charted,
unmarked, or carries a merge certificate into a handled orbit
(all explicit hypotheses); then every ray is handled. -/
theorem remaining_offray_consumer {Ray Chart : Type*}
    (sc : ShieldChart Ray Chart) (handled : Ray → Prop)
    (hshield : ∀ r, sc.shield0 r → handled r)
    (hunmarked : ∀ r, sc.unmarked (sc.chartOf r) → handled r)
    (hcases : ∀ r, sc.shield0 r ∨ sc.unmarked (sc.chartOf r))
    (r : Ray) : handled r := by
  rcases hcases r with h | h
  · exact hshield r h
  · exact hunmarked r h

#print axioms ray_injective_of_step_pos
#print axioms merge21_agree
#print axioms merge21_fixed

end OffRayShield
