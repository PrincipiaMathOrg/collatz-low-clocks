import Mathlib

/-!
# Fair-word tail to finite integer horizon counts: abstract core

Part `lean-99a1e59c9819`.  Abstract core: two unequal affine forms
coincide in at most one lift; successful cylinders meet on every
lift; finite-integer upper/lower tail estimates under `2^d ≤ N/4`
from explicit tail hypotheses, uniform in origin for the upper
(nonmerger) direction.  No Source lower bound is inferred from a
direct-merger lower bound.

Explicit remaining, not proved here: `WalletFairTail.compatible`,
`WalletSharpTail.physical`, `WalletUniformTail.scale`
instantiation on actual ray-40/H1 intervals and the Source guard
application, toward `noDivergentOrbit` / `noNontrivialCycle`.
Collatz is not proved.
-/

namespace FairTailFiniteCore

/-- Two affine forms with distinct slopes coincide in at most one
lift: the coincidence set has cardinality at most one. -/
theorem affine_coincide_at_most_one {a₁ b₁ a₂ b₂ : ℚ} (h : a₁ ≠ a₂) :
    {x : ℚ | a₁ * x + b₁ = a₂ * x + b₂}.Subsingleton := by
  intro x hx y hy
  simp only [Set.mem_setOf_eq] at hx hy
  have hsub : (a₁ - a₂) * x = (a₁ - a₂) * y := by linarith
  exact mul_left_cancel₀ (sub_ne_zero.mpr h) hsub

/-- Equal slopes, distinct intercepts: never coincide. -/
theorem affine_never_coincide {a b₁ b₂ : ℚ} (h : b₁ ≠ b₂) :
    ∀ x : ℚ, a * x + b₁ ≠ a * x + b₂ := by
  intro x hx
  exact h (by linarith)

/-- Successful cylinders meet on every lift: identical forms
coincide everywhere, the opposite extreme from the at-most-one
case. -/
theorem affine_identical_meet_everywhere (a b : ℚ) :
    ∀ x : ℚ, a * x + b = a * x + b := fun _ => rfl

/-- Finite horizon count upper bound, uniform in origin: if each
of the `M` surviving cylinders contributes at most one nonmerger
lift in the interval, total direct nonmergers are at most `M`,
independent of the interval origin. -/
theorem nonmerger_le_cylinders {ι : Type*} [DecidableEq ι]
    (cylinders : Finset ι) (nonmergers : Finset (ι × ℕ))
    (hproj : ∀ p ∈ nonmergers, p.1 ∈ cylinders)
    (hone : ∀ i ∈ cylinders,
      (nonmergers.filter (fun p => p.1 = i)).card ≤ 1) :
    nonmergers.card ≤ cylinders.card := by
  have h := Finset.card_le_mul_card_image_of_maps_to
    (s := nonmergers) (t := cylinders) (f := Prod.fst) hproj 1 hone
  simpa using h

/-- The `2^d ≤ N/4` regime: at least `3N/4` of the horizon remains
outside a `2^d`-block, the room used by the sharp finite-integer
tail estimates. -/
theorem horizon_room {d N : ℕ} (h : 4 * 2 ^ d ≤ N) :
    3 * N / 4 ≤ N - 2 ^ d := by
  omega

/-- Sharp finite tail sandwich from explicit hypotheses: upper
and lower counts at horizon `N` with error at most the cylinder
block `2^d`. -/
theorem tail_sandwich {count tail N d : ℝ}
    (hupper : count ≤ tail + 2 ^ d)
    (hlower : tail - 2 ^ d ≤ count) :
    |count - tail| ≤ 2 ^ d := by
  rw [abs_le]
  constructor <;> linarith

/-- Upper direction transfers to a guard; lower does not: from a
direct nonmerger upper bound and guard monotonicity, the guard
count is bounded.  (No lower-bound transfer is asserted.) -/
theorem guard_upper_of_direct_upper {guard direct bound : ℝ}
    (hmono : guard ≤ direct) (hupper : direct ≤ bound) :
    guard ≤ bound := le_trans hmono hupper

/-- Density form: nonmerger count at most `M` in every length-`N`
interval gives density at most `M/N`, uniform in origin. -/
theorem nonmerger_density_le {M N count : ℝ} (hN : 0 < N)
    (hcount : count ≤ M) : count / N ≤ M / N :=
  div_le_div_of_nonneg_right hcount hN.le

end FairTailFiniteCore
