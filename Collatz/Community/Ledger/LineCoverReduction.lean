import Mathlib.Tactic.Ring

/-!
Line cover reduction implication (lean-f81a9ad0cd8f).

Conditional interface: a kernel cover of the ray29 line, together with
the ray40 condition and the reduction step (explicit hypothesis),
implies the RemainingOffRay reduction.  `R88Certificate` packages the
cover data in certificate format.  Unproved inputs (kernel cover
itself, ray40 condition, reduction step, callback assembly) are
explicit hypotheses/fields, not proved here.
-/

namespace LineCoverReduction

/-- R88 certificate format: cover data for the ray29 line plus the
ray40 side condition, as explicit fields. -/
structure R88Certificate (Cover Ray40 : Prop) where
  kernel_cover_ray29 : Cover
  ray40_condition : Ray40

/-- Main implication: kernel cover (ray29 line) + ray40 condition +
reduction step (explicit hypothesis) ⇒ RemainingOffRay reduction. -/
theorem remainingOffRay_of_kernel_cover
    {Cover Ray40 RemainingOffRay : Prop}
    (cert : R88Certificate Cover Ray40)
    (reduction_step : Cover → Ray40 → RemainingOffRay) :
    RemainingOffRay :=
  reduction_step cert.kernel_cover_ray29 cert.ray40_condition

/-- Family form: certificates for every index give the reduction for
every index. -/
theorem remainingOffRay_family {ι : Type*}
    {Cover Ray40 RemainingOffRay : ι → Prop}
    (cert : ∀ i, R88Certificate (Cover i) (Ray40 i))
    (reduction_step : ∀ i, Cover i → Ray40 i → RemainingOffRay i) :
    ∀ i, RemainingOffRay i :=
  fun i => remainingOffRay_of_kernel_cover (cert i) (reduction_step i)

/-- Contrapositive: failure of RemainingOffRay (given the reduction
step) means no R88 certificate exists: kernel cover or ray40 fails. -/
theorem no_certificate_of_not_remainingOffRay
    {Cover Ray40 RemainingOffRay : Prop}
    (reduction_step : Cover → Ray40 → RemainingOffRay)
    (hnot : ¬ RemainingOffRay) :
    ¬ Nonempty (R88Certificate Cover Ray40) := by
  rintro ⟨cert⟩
  exact hnot (remainingOffRay_of_kernel_cover cert reduction_step)

/-- Wallet-cover form: if every wallet item is covered by a
certificate, the reduction holds for every wallet item. -/
theorem remainingOffRay_wallet {ι : Type*} {Wallet : ι → Prop}
    {Cover Ray40 RemainingOffRay : ι → Prop}
    (cert : ∀ i, Wallet i → R88Certificate (Cover i) (Ray40 i))
    (reduction_step : ∀ i, Cover i → Ray40 i → RemainingOffRay i) :
    ∀ i, Wallet i → RemainingOffRay i :=
  fun i hi => remainingOffRay_of_kernel_cover (cert i hi) (reduction_step i)

end LineCoverReduction
