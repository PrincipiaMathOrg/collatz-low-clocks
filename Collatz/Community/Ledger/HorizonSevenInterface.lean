/-!
Horizon roots and conditional seven interface, rays 29/40
(part `lean-030151989546`).

Abstract conditional interface only.  `RayLocalContraction.horizon`,
`RayLocalContraction.seven`, the per-ray rate lemmas, and leaf-payment
validity at caller price are explicit hypotheses here, not imported or
proved.  The two instances do not exhaust Remaining, and the horizon
step proves no validity, Q, or closure by itself.
-/

namespace HorizonSevenInterface

/-- Exact numeric certificate behind the horizon root test. -/
theorem numeric_certificate : 13 ^ 47 * 2 ^ 18 < 17 ^ 47 := by decide

/-- Horizon step, per instance: a rate hypothesis gives the root
live-split value `0` (here `live` is `test 347 0 1` for the ray). -/
theorem root_of_rate {Rate : Prop} {live : Nat}
    (horizon : Rate → live = 0) (rate : Rate) : live = 0 :=
  horizon rate

/-- Conditional seven interface, per ray: rate plus leaf-payment
validity (same test/list version as the rate) gives the ray
comparison / Q conclusion exactly as `seven` states it. -/
theorem seven_of {Rate Valid Q : Prop}
    (seven : Rate → Valid → Q) (rate : Rate) (valid : Valid) : Q :=
  seven rate valid

/-- Full per-ray package: root value and Q conclusion together.
Validity is a separate named input; the horizon hypothesis alone
is not used to produce validity or Q. -/
theorem ray_package {Rate Valid Q : Prop} {live : Nat}
    (horizon : Rate → live = 0) (seven : Rate → Valid → Q)
    (rate : Rate) (valid : Valid) : live = 0 ∧ Q :=
  ⟨horizon rate, seven rate valid⟩

/-- Both rays, separately: ray 29 and ray 40 each need their own
rate and validity inputs.  The conclusion is only the conjunction
of the two per-ray packages; no Remaining-exhaustion or closure
statement is concluded. -/
theorem both_rays {Rate29 Valid29 Q29 Rate40 Valid40 Q40 : Prop}
    {live29 live40 : Nat}
    (horizon29 : Rate29 → live29 = 0)
    (seven29 : Rate29 → Valid29 → Q29)
    (horizon40 : Rate40 → live40 = 0)
    (seven40 : Rate40 → Valid40 → Q40)
    (rate29 : Rate29) (valid29 : Valid29)
    (rate40 : Rate40) (valid40 : Valid40) :
    (live29 = 0 ∧ Q29) ∧ (live40 = 0 ∧ Q40) :=
  ⟨ray_package horizon29 seven29 rate29 valid29,
   ray_package horizon40 seven40 rate40 valid40⟩

/-- Root-only form for both rays, with the numeric certificate:
rate hypotheses give both root values, and nothing about validity,
Q, Remaining, or closure follows from this statement alone. -/
theorem both_roots {Rate29 Rate40 : Prop} {live29 live40 : Nat}
    (horizon29 : Rate29 → live29 = 0)
    (horizon40 : Rate40 → live40 = 0)
    (rate29 : Rate29) (rate40 : Rate40) :
    13 ^ 47 * 2 ^ 18 < 17 ^ 47 ∧ live29 = 0 ∧ live40 = 0 :=
  ⟨numeric_certificate, horizon29 rate29, horizon40 rate40⟩

end HorizonSevenInterface
