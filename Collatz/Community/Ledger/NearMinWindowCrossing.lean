import Mathlib

/-! Near-min window crossing, abstract form (lean-7ff7ef83d50e).
Source n-82d04d997d paper/numeric only; sequences are hypotheses. -/

namespace NearMinWindowCrossing

theorem eps_arg_le_max {epsArg eps eta : ℕ → ℝ}
    (h : ∀ t, epsArg t ≤ eps t ∨ epsArg t ≤ eta t) (t : ℕ) :
    epsArg t ≤ max (eps t) (eta t) := by
  rcases h t with h1 | h1
  · exact le_trans h1 (le_max_left _ _)
  · exact le_trans h1 (le_max_right _ _)

theorem summable_of_le_max {epsArg eps eta : ℕ → ℝ}
    (h0 : ∀ t, 0 ≤ epsArg t) (he0 : ∀ t, 0 ≤ eps t) (hη0 : ∀ t, 0 ≤ eta t)
    (h : ∀ t, epsArg t ≤ max (eps t) (eta t))
    (he : Summable eps) (hη : Summable eta) :
    Summable epsArg := by
  apply Summable.of_nonneg_of_le h0 _ (he.add hη)
  intro t
  refine le_trans (h t) ?_
  rcases le_total (eps t) (eta t) with hle | hle
  · rw [max_eq_right hle]; linarith [he0 t]
  · rw [max_eq_left hle]; linarith [hη0 t]

/-- Width equivalence: comparable nonnegative widths are summable
together. -/
theorem summable_width_iff {w u : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ t, 0 ≤ w t) (hu : ∀ t, 0 ≤ u t)
    (h1 : ∀ t, w t ≤ C * u t) (h2 : ∀ t, u t ≤ c⁻¹ * w t) :
    Summable w ↔ Summable u := by
  constructor
  · intro hwsum
    apply Summable.of_nonneg_of_le hu _ (hwsum.mul_left c⁻¹)
    intro t; simpa using h2 t
  · intro husum
    apply Summable.of_nonneg_of_le hw _ (husum.mul_left C)
    intro t; simpa using h1 t

/-- Combined: crossing control plus summable window/crossing errors
gives summable argmin error. -/
theorem summable_eps_arg {epsArg eps eta : ℕ → ℝ}
    (h0 : ∀ t, 0 ≤ epsArg t) (he0 : ∀ t, 0 ≤ eps t) (hη0 : ∀ t, 0 ≤ eta t)
    (h : ∀ t, epsArg t ≤ eps t ∨ epsArg t ≤ eta t)
    (he : Summable eps) (hη : Summable eta) :
    Summable epsArg :=
  summable_of_le_max h0 he0 hη0 (fun t => eps_arg_le_max h t) he hη

end NearMinWindowCrossing

#print axioms NearMinWindowCrossing.eps_arg_le_max
#print axioms NearMinWindowCrossing.summable_eps_arg
#print axioms NearMinWindowCrossing.summable_width_iff
