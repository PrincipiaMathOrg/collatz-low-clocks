import Collatz.Community.Ledger.OneFamilySparseReturnTotal

namespace CollatzConjecture.OneFamilySparseReturnTotalClient
open OneFamilySparseReturnTotal (modulus all_cofactors)
open OneFamilySparseReturnAlphabet (headers)
open HeightOneSparseJacobiOriginal (Accepts)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

def buyer (w : List (ℕ × ℕ)) (r t : ℕ) := 154+432*(r+modulus w*t)

/-- Take any finite word on the actual alphabet. Pay every cofactor from zero. -/
theorem entire_progression (w : List (ℕ × ℕ)) (mem : ∀ a ∈ w, a ∈ headers) :
    ∃ r : ℕ, r < modulus w ∧ ∀ (t : ℕ) (P : ℕ → Prop),
      (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (buyer w r t) → Q P (buyer w r t) := by
  obtain ⟨r,hr,step⟩ := all_cofactors w mem
  refine ⟨r,hr,?_⟩
  intro t P inv below
  apply step P inv _ _ below
  apply (HeightOneSparseJacobiOriginal.actual_membership _ _ _ _).mpr
  refine ⟨t,?_⟩
  unfold buyer modulus
  rw [pow_add (3 : ℕ) (91+14*w.length) 3]
  ring

#print axioms entire_progression
end CollatzConjecture.OneFamilySparseReturnTotalClient
