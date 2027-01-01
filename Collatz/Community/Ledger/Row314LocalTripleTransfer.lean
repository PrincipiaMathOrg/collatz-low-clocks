import Collatz.Community.Ledger.Row314FloorSourceJointFrontier

namespace CollatzConjecture.Row314LocalTripleTransfer

open AffineHelperChain (Chain)
open Row314CommonRank (parent)
open Row314CompFiveGraph (Used)
open Row314FloorSourceJointFrontier (Local)
open Row314OwnerFloorDiscount (Floor)
open ThreeHeightSixGateCertificates (value)

/-- Reuse the same chain and parameter when terminal use and Floor eligibility
both transfer to the new source triple. -/
theorem local_mono {h j v h' j' v' c : ℕ}
    (used : ∀ w, Used j v w → Used j' v' w)
    (floor : Floor (parent h) → Floor (parent h'))
    (hit : Local h j v c) : Local h' j' v' c := by
  obtain ⟨C, t, sameCaller, valid, small, admissible⟩ := hit
  refine ⟨C, t, sameCaller, valid, small, ?_⟩
  intro g member
  obtain ⟨terminal, eligible⟩ := admissible g member
  exact ⟨used _ terminal, eligible.elim (fun old => Or.inl (floor old)) Or.inr⟩

/-- A valid empty-hop chain has no helper eligibility or size obligations. -/
theorem local_of_no_hops {C : Chain} {t c : ℕ}
    (sameCaller : c = value C.caller t) (valid : C.Valid) (empty : C.hops = []) :
    ∀ h j v : ℕ, Local h j v c := by
  intro h j v
  have small : C.Small := by simp [Chain.Small, empty]
  refine ⟨C, t, sameCaller, valid, small, ?_⟩
  intro g member
  simp [empty] at member

#print axioms local_mono
#print axioms local_of_no_hops

end CollatzConjecture.Row314LocalTripleTransfer
