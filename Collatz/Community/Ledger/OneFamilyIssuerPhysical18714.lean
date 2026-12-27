import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer18714

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer18714

theorem physical18714 (j : ℕ) : Physical filing18714 j := by
  let B := buyer filing18714 j
  let N : ℕ := 1
  have up : 9*B-1=(247078527914969+133590662774784*j) := by dsimp[B,buyer,filing18714];omega

  have arm0_0 : Evidence B N (27453169768330+14843406974976*j) (132543251+71663616*j) := contact B N 27453169768330 14843406974976 24 132543251 71663616 j (by decide +kernel)

  have arm0_1 : Evidence B N (132543251+71663616*j) 1 := local_interval filing18714 132543251 71663616 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (247078527914969+133590662774784*j) (636925979+344373768*j) := contact B N 247078527914969 133590662774784 36 636925979 344373768 j (by decide +kernel)

  have arm1_1 : Evidence B N (198814875+107495424*j) (636925979+344373768*j) := contact B N 198814875 107495424 11 636925979 344373768 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original18714 (k : ℕ) (selected : ∃ c ∈ receipts18714, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing18714 k)) : Q P (buyer filing18714 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing18714 k (physical18714 k) c
    (List.all_eq_true.mp checked18714 c mem) h inv below

#print axioms original18714
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
