import Collatz.Community.Ledger.PureUpperRankTransfer

namespace CollatzConjecture.PureLaterRankTransfer
open Function MixedLateSquare TriplingNineStackedThree
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 430000
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

def PaidExit (t x : ℕ) : Prop :=
  ∃ i, 0 < shortcutStep^[i] x ∧
    SuccessorExactEvenGate.rate * ExactEvenGatePrice.last (shortcutStep^[i] x) <
      ThreeHeightSixRank.W (source t)

/-- At the pure source, the original rank can afford every such successor endpoint. -/
theorem originalEndpoint {t x : ℕ}
    (paid : SuccessorExactEvenGate.rate*ExactEvenGatePrice.last x<ThreeHeightSixRank.W (source t)) :
    ExactEvenGatePrice.rate*ExactEvenGatePrice.last x<EvenCoverActualParent.W (source t) := by
  have fee : ExactEvenGatePrice.rate≤SuccessorExactEvenGate.rate := by decide +kernel
  have original : EvenCoverActualParent.W (source t)=81000*source t := by
    rw [PureCurrentIndices.shape t]
    exact HeightThreeNormalForm.price (PureCurrentIndices.centre t)
  have caller : ThreeHeightSixRank.W (source t)≤EvenCoverActualParent.W (source t) := by
    rw [original, PureCurrentIndices.shape t, SuccessorExactEvenGate.callerPrice]
    exact Nat.mul_le_mul_right _ (by decide : 4617≤81000)
  exact ((Nat.mul_le_mul_right (ExactEvenGatePrice.last x) fee).trans_lt paid).trans_le caller

private theorem originalWallet {t x : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (source t))
    (pos : 0<x)
    (paid : SuccessorExactEvenGate.rate*ExactEvenGatePrice.last x<ThreeHeightSixRank.W (source t)) :
    P x ↔ P 1 := by
  apply EvenCoverActualParent.wallet inv below pos
  exact (ExactEvenGatePrice.exact pos).mpr (originalEndpoint paid)

/-- For the pure lift, later payments transport to both ranks without a short-clock hypothesis. -/
theorem bothRanks {t : ℕ} {P : ℕ → Prop}
    (lower : PaidExit t (PureSuccessorLower5120.lowerExit t))
    (upper : PaidExit t (PureExitSandwich.U (grade t)))
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  obtain ⟨l, lpos, lfee⟩ := lower
  obtain ⟨u, upos, ufee⟩ := upper
  have exits := MixedLateMargins.exit (grade t)
  have le := exits.1
  have ue := exits.2
  change shortcutStep^[exponent t] (source t)=PureSuccessorLower5120.lowerExit t at le
  change shortcutStep^[exponent t] (9*source t-1)=PureExitSandwich.U (grade t) at ue
  have low := label inv (exponent t) (source t)
  have high := label inv (exponent t) (9*source t-1)
  rw [le] at low
  rw [ue] at high
  have lo := low.trans (label inv l (PureSuccessorLower5120.lowerExit t))
  have hi := high.trans (label inv u (PureExitSandwich.U (grade t)))
  constructor
  · intro below
    exact (lo.trans (originalWallet inv below lpos lfee)).trans
      (hi.trans (originalWallet inv below upos ufee)).symm
  · intro below
    exact (lo.trans (SuccessorExactEvenGate.wallet inv below lpos lfee)).trans
      (hi.trans (SuccessorExactEvenGate.wallet inv below upos ufee)).symm

def check (t j x : ℕ) : Bool :=
  let z := PureWideAffineEval.wide j x
  decide (0<z ∧ z≤ExactPureFirstHit.limit SuccessorExactEvenGate.rate (4617*source t))

theorem of_check (t j x : ℕ) (h : check t j x=true) : PaidExit t x := by
  unfold check at h
  obtain ⟨pos, fee⟩ := of_decide_eq_true h
  rw [PureWideAffineEval.wide_eq, PurePackedSteps.steps_eq] at pos fee
  exact ⟨8*j, pos, (ExactPureFirstHit.successor_iff (t:=t) pos).mpr fee⟩

theorem grade0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source 0) →
      (P (source 0) ↔ P (9*source 0-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source 0) →
      (P (source 0) ↔ P (9*source 0-1))) :=
  bothRanks
    (of_check 0 556 (PureSuccessorLower5120.lowerExit 0) (by decide +kernel))
    (of_check 0 311 (PureExitSandwich.U (grade 0)) (by decide +kernel)) inv

#print axioms originalEndpoint
#print axioms bothRanks
#print axioms grade0
end CollatzConjecture.PureLaterRankTransfer
