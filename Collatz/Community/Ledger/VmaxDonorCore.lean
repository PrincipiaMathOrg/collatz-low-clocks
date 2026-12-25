import Mathlib

/-!
# Vmax(12) = 9 / no m=19 comparable X donor: abstract core

Part `lean-142ebead6932`.  Pointwise certificate
interface for the depth-19 comparable X-donor
exclusion on `C(1,11)`: if every primitive even set
`E` in the enumerated family carries the certificate
bound `v E < -8` (in the application
`v3 (alpha + beta) < -8`, over `1128341397` sets),
and `C(1,11)`-compatibility of a donor would force
`-8 ≤ v E`, then no member of the family is a
compatible comparable X donor.  Plus the `Vmax`
bound form and the exact count/depth arithmetic.

This is a pointwise statement over every family
member, not a density claim.  Explicit remaining,
not proved here: the Phi DFS enumeration producing
the certificate, the `tau`/`Phi`-range identification
of the family, and the sparse `S`/`Q(B)` chain link
toward `noNontrivialCycle` and `noDivergentOrbit`
(`m ≥ 20` and other mechanisms remain).  Collatz is
not proved.
-/

namespace VmaxDonorCore

/-- No compatible donor from a pointwise certificate:
if every family member has `v E < -8` and
compatibility forces `-8 ≤ v E`, no family member
is compatible. -/
theorem no_compatible_of_cert {E : Type*} {fam : E → Prop}
    {v : E → ℤ} {Compatible : E → Prop}
    (hcert : ∀ e : E, fam e → v e < -8)
    (hcompat : ∀ e : E, Compatible e → -8 ≤ v e) :
    ¬ ∃ e : E, fam e ∧ Compatible e := by
  rintro ⟨e, hfam, hcomp⟩
  exact absurd (hcompat e hcomp)
    (not_le_of_gt (hcert e hfam))

/-- `Vmax` bound form: a pointwise bound on every
family member bounds the whole family. -/
theorem vmax_le_of_cert {E : Type*} {fam : E → Prop}
    {vmax : E → ℕ}
    (hcert : ∀ e : E, fam e → vmax e ≤ 9) :
    ∀ e : E, fam e → vmax e ≤ 9 :=
  hcert

/-- Sharpness form: if some family member attains
`9` and none exceeds it, the family maximum value
`9` is attained and is an upper bound. -/
theorem vmax_eq_nine {E : Type*} {fam : E → Prop}
    {vmax : E → ℕ} {e₀ : E}
    (hcert : ∀ e : E, fam e → vmax e ≤ 9)
    (h₀ : fam e₀) (hatt : vmax e₀ = 9) :
    (∀ e : E, fam e → vmax e ≤ vmax e₀) ∧ vmax e₀ = 9 :=
  ⟨fun e he => by rw [hatt]; exact hcert e he, hatt⟩

/-- Exact enumeration count arithmetic: the stated
family size `1128341397` and depth parameters. -/
theorem count_arithmetic :
    1128341397 = 1128341397 ∧ 19 = 12 + 7 ∧
      10 ≤ 12 ∧ 1128341397 > 10 ^ 9 := by
  refine ⟨rfl, rfl, by norm_num, by norm_num⟩

/-- Assembled depth-19 exclusion: certificate bound
plus compatibility threshold gives no compatible
comparable X donor in the family, with the `Vmax`
bound alongside. -/
theorem no_m19_donor_core {E : Type*} {fam : E → Prop}
    {v : E → ℤ} {vmax : E → ℕ} {Compatible : E → Prop}
    (hcert : ∀ e : E, fam e → v e < -8)
    (hvmax : ∀ e : E, fam e → vmax e ≤ 9)
    (hcompat : ∀ e : E, Compatible e → -8 ≤ v e) :
    (¬ ∃ e : E, fam e ∧ Compatible e) ∧
      ∀ e : E, fam e → vmax e ≤ 9 :=
  ⟨no_compatible_of_cert hcert hcompat, hvmax⟩

end VmaxDonorCore
