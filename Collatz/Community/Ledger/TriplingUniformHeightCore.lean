import Collatz.Community.Ledger.TriplingThirtyFiveProfiles
import Collatz.Community.Ledger.TriplingUniformHeightReturn

namespace CollatzConjecture.TriplingUniformHeightCore
open TriplingAffineRoute TriplingChargedClassRank
open TriplingThirtyFiveProfiles (core)

private theorem helper_free : permit core (5176,5184)=true := by decide +kernel

/-- The universal high-height receiver at its intrinsic helper price for the
shared thirteen-profile core. The same original induction parent is retained. -/
theorem return_at_helper_price {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices core V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 5176+5184*j < V B) :
    P (54*(255+256*j)+31) ↔ P (127+128*j) := by
  have cheap := prices (5176,5184) j helper_free
  change V (5176+5184*j) ≤ 5176+5184*j at cheap
  exact TriplingUniformHeightReturn.return_at_rank_price hp below j (cheap.trans_lt budget)

/-- All binary heights at least eight, all ternary cofactors, and the original
38r wallet. No global interval theorem is assumed. -/
theorem return_of_height {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices core V)
    {B r : ℕ} (below : TriplingAgreementBelowWith V P B)
    (height : 256 ∣ r+1) (budget : 38*r ≤ V B) :
    P (54*r+31) ↔ P ((r-1)/2) := by
  obtain ⟨j, rfl⟩ : ∃ j, r=255+256*j := by
    obtain ⟨k, hk⟩ := height
    have kp : 0<k := by omega
    refine ⟨k-1, ?_⟩
    omega
  have fee : 5176+5184*j < V B := by omega
  have result := return_at_helper_price hp prices below j fee
  simpa only [show (255+256*j-1)/2=127+128*j by omega] using result

#print axioms return_at_helper_price
#print axioms return_of_height
end CollatzConjecture.TriplingUniformHeightCore
