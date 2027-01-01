import Mathlib

namespace CollatzConjecture.R100CertificateReduction

/-- R100 certificate format: records the RES prefix data and the
line-cover side condition.  The fields are explicit hypotheses;
the format itself asserts no cover. -/
structure R100Certificate (Candidate : Type*) where
  candidate : Candidate
  /-- Exact R100 RES prefix condition at this candidate. -/
  resPrefix : Prop
  /-- Line-cover side condition. -/
  lineCover : Prop
  resPrefix_proof : resPrefix
  lineCover_proof : lineCover

/-- Wider ticket effect, monotone form: if a ticket condition is
monotone in ticket width and holds at width `w`, it holds at every
wider width `w' ≥ w`. -/
theorem wider_ticket_effect {Ticket : ℕ → Prop}
    (mono : ∀ w w' : ℕ, w ≤ w' → Ticket w → Ticket w')
    {w w' : ℕ} (hle : w ≤ w') (hw : Ticket w) : Ticket w' :=
  mono w w' hle hw

/-- Prefix extension: a RES prefix condition stated as a bound
`prefixLength ≤ 100` is preserved under shortening the prefix, and
the exact R100 case is `prefixLength = 100`. -/
theorem res_prefix_shorten {prefixLength shorter : ℕ}
    (h : prefixLength ≤ 100) (hle : shorter ≤ prefixLength) :
    shorter ≤ 100 :=
  le_trans hle h

theorem res_prefix_exact {prefixLength : ℕ} (h : prefixLength = 100) :
    prefixLength ≤ 100 := by
  omega

/-- Conditional line-cover reduction from an R100 certificate:
under the explicit reduction hypothesis, a certificate yields the
RemainingOffRay conclusion for its candidate.  The reduction step
is a hypothesis, not claimed. -/
theorem remainingOffRay_of_r100 {Candidate : Type*}
    {RemainingOffRay : Candidate → Prop}
    (reduction : ∀ cert : R100Certificate Candidate,
      RemainingOffRay cert.candidate)
    (cert : R100Certificate Candidate) :
    RemainingOffRay cert.candidate :=
  reduction cert

/-- Predicate form: exact R100 RES prefix plus line cover implies
RemainingOffRay, under the explicit reduction hypothesis. -/
theorem remainingOffRay_of_res_lineCover {Candidate : Type*}
    {ResPrefix LineCover RemainingOffRay : Candidate → Prop}
    (reduction : ∀ b, ResPrefix b → LineCover b → RemainingOffRay b)
    {b : Candidate} (hres : ResPrefix b) (hline : LineCover b) :
    RemainingOffRay b :=
  reduction b hres hline

/-- Contrapositive: failing RemainingOffRay means the RES prefix
condition or the line cover fails, under the explicit reduction
hypothesis. -/
theorem not_remainingOffRay_imp {Candidate : Type*}
    {ResPrefix LineCover RemainingOffRay : Candidate → Prop}
    (reduction : ∀ b, ResPrefix b → LineCover b → RemainingOffRay b)
    {b : Candidate} (h : ¬ RemainingOffRay b) :
    ¬ ResPrefix b ∨ ¬ LineCover b := by
  by_cases hres : ResPrefix b
  · exact Or.inr (fun hline => h (reduction b hres hline))
  · exact Or.inl hres

end CollatzConjecture.R100CertificateReduction
