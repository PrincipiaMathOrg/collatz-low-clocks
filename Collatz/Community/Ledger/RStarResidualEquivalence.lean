import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- R* residual equivalence + subsumption phase-gate (abstract core).
-- StepOnR* iff StepOnS under the Root hypothesis, with transfer in
-- both directions; subsumption gate rho < 1/(9K) arithmetic.
-- The R* definition, decidability/properness, and DM-NEW statement
-- identification are caller hypotheses, NOT claimed here.
-- StepOnS itself and both open steps remain open. Collatz not proved.

namespace CollatzConjecture.RStarResidualEquivalence

/-- Residual equivalence interface: under Root, stepping on R* and
stepping on S (same V) are equivalent. -/
structure ResidualEquiv (Root StepOnRStar StepOnS : Prop) : Prop where
  forward : Root → StepOnRStar → StepOnS
  backward : Root → StepOnS → StepOnRStar

theorem stepOnS_of_stepOnRStar {Root StepOnRStar StepOnS : Prop}
    (h : ResidualEquiv Root StepOnRStar StepOnS)
    (hroot : Root) (hr : StepOnRStar) : StepOnS :=
  h.forward hroot hr

theorem stepOnRStar_of_stepOnS {Root StepOnRStar StepOnS : Prop}
    (h : ResidualEquiv Root StepOnRStar StepOnS)
    (hroot : Root) (hs : StepOnS) : StepOnRStar :=
  h.backward hroot hs

theorem stepOnRStar_iff_stepOnS {Root StepOnRStar StepOnS : Prop}
    (h : ResidualEquiv Root StepOnRStar StepOnS) (hroot : Root) :
    StepOnRStar ↔ StepOnS :=
  ⟨h.forward hroot, h.backward hroot⟩

/-- Without Root the equivalence is not asserted: failure of StepOnS
under Root blocks StepOnR*. -/
theorem not_stepOnRStar_of_not_stepOnS {Root StepOnRStar StepOnS : Prop}
    (h : ResidualEquiv Root StepOnRStar StepOnS)
    (hroot : Root) (hs : ¬ StepOnS) : ¬ StepOnRStar :=
  fun hr => hs (h.forward hroot hr)

/-- Subsumption phase-gate: rho < 1/(9K) with K > 0 gives 9K*rho < 1. -/
theorem subsumption_gate {rho K : ℚ} (hK : 0 < K)
    (hrho : rho < 1 / (9 * K)) : 9 * K * rho < 1 := by
  have h9K : (0 : ℚ) < 9 * K := by positivity
  rw [lt_div_iff₀ h9K] at hrho
  linarith

/-- Contrapositive gate: 9K*rho >= 1 blocks subsumption. -/
theorem not_subsumption_of_ge {rho K : ℚ} (hK : 0 < K)
    (hge : 1 ≤ 9 * K * rho) : ¬ rho < 1 / (9 * K) :=
  fun hrho => not_lt_of_ge hge (subsumption_gate hK hrho)

end CollatzConjecture.RStarResidualEquivalence
