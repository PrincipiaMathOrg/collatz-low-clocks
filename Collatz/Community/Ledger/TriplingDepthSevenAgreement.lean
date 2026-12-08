import Collatz.Community.Ledger.TriplingDepthSevenCover
import Collatz.Community.Ledger.TriplingDepthSevenIntervalBank
import Collatz.Community.Ledger.TriplingClockEightOneHigher

/-! Every positive multiple of 128 and its tripling comparison partner are
funded under the lower-rank hypothesis at the original parent. -/
namespace CollatzConjecture.TriplingDepthSevenAgreement
open TriplingAffinePriceBank (mask)
open TriplingDepthSevenPriceBank
open private masked_budget from Collatz.Community.Ledger.TriplingClockEightOneHigher
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
set_option maxHeartbeats 1400000

/-- The rank splits the last residue class of positive multiples of 128 by its
actual affordable affine helper budgets. No clock condition is required. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B : ℕ} (pos : 0<B) (div : 128∣B)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  have pay {b n : ℕ} (ih : TriplingAgreementBelowWith (rank base) P b)
      (pn : 0<n) (cost : 38*n<rank base b) : P n↔P 1 :=
    TriplingDepthSevenIntervalBank.initial_interval hp (prices hb) ih pn cost
  by_cases residue : B%512=384
  · let k:=B/512
    have form : B=384+512*k := by dsimp [k];omega
    have room:=budget base residue
    rw [form] at room below ⊢
    exact TriplingDepthSevenCover.comparison_at hp (prices hb) k room below (fun _ => pay below)
  · have mark : mask B := by
      rcases div with ⟨t,rfl⟩
      unfold mask
      omega
    exact large hp pay pos (((masked_budget base B mark).trans
      (TriplingClockSevenFourthPriceBank.extends_rank base B)).trans (extends_rank base B)) below

/-- The same hypothesis pays both individual labels on every such parent. -/
theorem funded {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B : ℕ} (pos : 0<B) (div : 128∣B)
    (below : TriplingAgreementBelowWith (rank base) P B) :
    (P B↔P 1) ∧ (P (9*B-1)↔P 1) := by
  have cmp := agreement hp hb pos div below
  obtain ⟨u,hu⟩:=div
  have raw : B≤rank base B := (extendedTriplingWeight_ge B).trans
    (((hb.1 _).trans (TriplingClockEightThirdPriceBank.bounds hb B).1).trans
      (((TriplingClockEightOnePriceBank.extends_rank base B).trans
        (TriplingClockSevenFourthPriceBank.extends_rank base B)).trans (extends_rank base B)))
  have belowU := TriplingDepthSevenIntervalBank.initial_interval hp (prices hb) below
    (show 0<u by omega) ((show 38*u<B by omega).trans_le raw)
  have h := labels hp (shortcutFork_halvings 7 u)
  change P (128*u)↔P u at h
  rw [←hu] at h
  exact ⟨h.trans belowU,cmp.symm.trans (h.trans belowU)⟩

#print axioms agreement
#print axioms funded
end CollatzConjecture.TriplingDepthSevenAgreement
