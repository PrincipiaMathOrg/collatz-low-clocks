import Collatz.Community.Ledger.Row314BoardT31RootPrefix
import Collatz.Community.Ledger.OneFamilySparseLocalizedFailure

namespace CollatzConjecture.Row314BoardT31SparseDescent
open Row314M331MiddleDonor (issuer stock)
open Row314CommonRank (Paid)
open Row314BoardT31RootPrefix (warm)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

abbrev buyer (s : ℕ) := 1923211028885266+3043362286338048*s

/-- A first failure is at a strictly smaller physical Sparse rank. Its original
Below is retained and every established Sparse settlement is excluded. -/
theorem smaller_sparse (s : ℕ) (unpaid : ¬Paid stock (issuer s)) :
    ∃ c, 0<c ∧ TriplingMersenneSupport.S c ∧ Residual4 c ∧
      500*V c < 211*buyer s ∧ TriplingAgreementBelowWith V ReachesOne c ∧
      ¬Q ReachesOne c ∧ (∀ A : ℕ → Prop, StepOn A → ¬A c) := by
  obtain ⟨n,np,le,bad⟩ := Row314BoardT31RootPrefix.bad_smaller s unpaid
  have refute : ¬ReachesOne n := fun hits => bad ((reachesOne_iff_shortcut n).mp hits)
  obtain ⟨c,cp,sc,r4,lt,below,no,avoids⟩ :=
    OneFamilySparseLocalizedFailure.localized_of_missing_through ⟨n,np,le,refute⟩
  refine ⟨c,cp,sc,r4,?_,below,no,avoids⟩
  unfold warm at lt
  unfold buyer
  omega

theorem issuer_of_sparse_prefix (s : ℕ)
    (earlier : ∀ c, 0<c → TriplingMersenneSupport.S c → Residual4 c →
      500*V c < 211*buyer s → TriplingAgreementBelowWith V ReachesOne c → Q ReachesOne c) :
    Paid stock (issuer s) := by
  by_contra unpaid
  obtain ⟨c,cp,sc,r4,lt,below,no,_⟩ := smaller_sparse s unpaid
  exact no (earlier c cp sc r4 lt below)

#print axioms smaller_sparse
#print axioms issuer_of_sparse_prefix
end CollatzConjecture.Row314BoardT31SparseDescent
