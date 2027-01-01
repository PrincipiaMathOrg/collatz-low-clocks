import Mathlib

/-! Period 6 implication skeleton (delegate lean-c4eb6b915e70).

Abstract implication link: a certificate predicate `Cover6`
(either a valid 25-path s=5 sequence with template-covered
R5/Ri5 inputs, or a valid direct patch, endpoint `3x`, non-R5
ops `j ≥ 6`) whose simulation gives `f (3x) = f x` for
`x % 12 = 1`, together with `Period6` and the low-level
assembly hypothesis, yields both open steps. Coverage, the CRT
scan, template simulation, `PowerRayTernary.recover_iff` /
`low_iff` instantiation, and Period 6 itself are explicit
unproved hypotheses here, per the goal. Note the landed
`AffineCriterion.collatz_of_nat_affine_one_way`
(Collatz/Community/Ledger/AffineCriterion.lean) already gives
both open steps from a one-way affine tail implication; this
file only records the Cover6 route's exact owed inputs.
Nothing here proves Period 6, coverage, or Collatz. -/

namespace CollatzConjecture.PeriodSixImplication

/-- Certificate coverage at `x`: a valid s=6 certificate with
endpoint `3x` (25-path template-covered sequence or direct
patch). The concrete op semantics are the owed instantiation. -/
def Cover6 (ValidSeq DirectPatch : ℕ → Prop) (x : ℕ) : Prop :=
  ValidSeq x ∨ DirectPatch x

/-- Coverage gives the tripling invariance `f (3x) = f x` on
`x % 12 = 1`, given the template-simulation hypothesis. -/
theorem f_three_mul_of_cover {ValidSeq DirectPatch : ℕ → Prop}
    {f : ℕ → Prop}
    (hsim : ∀ x, x % 12 = 1 → Cover6 ValidSeq DirectPatch x
      → (f (3 * x) ↔ f x))
    (hcover : ∀ x, x % 12 = 1 → Cover6 ValidSeq DirectPatch x)
    {x : ℕ} (hx : x % 12 = 1) :
    f (3 * x) ↔ f x :=
  hsim x hx (hcover x hx)

/-- **Implication skeleton.** Coverage for all `x % 12 = 1`,
plus Period 6, plus the low-level assembly hypothesis
(recover_iff + no Return at s=6 + low_iff, packaged), gives
both open steps. -/
theorem both_steps_of_cover_period
    {ValidSeq DirectPatch : ℕ → Prop}
    {Period6 NoNontrivialCycle NoDivergentOrbit : Prop}
    (hcover : ∀ x, x % 12 = 1 → Cover6 ValidSeq DirectPatch x)
    (hperiod : Period6)
    (hlow : (∀ x, x % 12 = 1 → Cover6 ValidSeq DirectPatch x)
      → Period6 → NoNontrivialCycle ∧ NoDivergentOrbit) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  hlow hcover hperiod

/-- Contrapositive form: failure of either open step refutes
coverage or Period 6 (given the assembly hypothesis). -/
theorem not_cover_or_not_period_of_failure
    {ValidSeq DirectPatch : ℕ → Prop}
    {Period6 NoNontrivialCycle NoDivergentOrbit : Prop}
    (hlow : (∀ x, x % 12 = 1 → Cover6 ValidSeq DirectPatch x)
      → Period6 → NoNontrivialCycle ∧ NoDivergentOrbit)
    (hfail : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) :
    (¬ ∀ x, x % 12 = 1 → Cover6 ValidSeq DirectPatch x)
      ∨ ¬ Period6 := by
  by_contra h
  push_neg at h
  exact hfail (hlow h.1 h.2)

end CollatzConjecture.PeriodSixImplication
