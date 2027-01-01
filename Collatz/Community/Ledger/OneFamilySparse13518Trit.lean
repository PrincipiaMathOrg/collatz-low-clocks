import Collatz.Community.Ledger.OneFamilySparse13518AllBinary
namespace CollatzConjecture.OneFamilySparse13518Trit
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparse13518Owner OneFamilySparse13518Rails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem degree_formula (j b : ℕ)
    (eq : b=(634290058+509607936*2188748821)+2^21*3^25*j) :
    b=buyer (2188748821+3486784401*j) := by dsimp [buyer]; omega

private theorem buy_at_degree {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (j b : ℕ) (eq : b=buyer (2188748821+3486784401*j))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  subst b
  exact all_binary inv j below

theorem jacobi_paid {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b (634290058+509607936*2188748821) (2^21*3^25))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨j,eq⟩ := (HeightOneSparseJacobiOriginal.actual_membership b
    (634290058+509607936*2188748821) 21 25).mp hit
  exact buy_at_degree inv j b (degree_formula j b eq) below

#print axioms strict_price
#print axioms phase
#print axioms reduced
#print axioms jacobi_paid
end CollatzConjecture.OneFamilySparse13518Trit
