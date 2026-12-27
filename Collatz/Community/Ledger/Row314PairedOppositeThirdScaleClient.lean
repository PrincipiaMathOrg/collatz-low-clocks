import Collatz.Community.Ledger.Row314OriginalPriceWindow
import Collatz.Community.Ledger.Row314PairedOppositeWindowsClient

namespace CollatzConjecture.Row314PairedOppositeThirdScaleClient

open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open Row314OriginalPriceWindow (FirstOpposite scale)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (Q source parent drops)
open TriplingFullHorizonResidual (Residual4)
open private least finite_window from Collatz.Community.Ledger.Row314OriginalPriceWindow

/-- Physical disagreement and the source price cap suffice at the issued buyer. -/
theorem issued_scale {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {m d : ℕ} (first : FirstOpposite P m) (pd : 0 < d) (bad : ¬Q P d)
    (cap : d < 196609*m) :
    m ≤ 4*d-1 ∧ ∃ k : Fin 21, 2^Nat.log2 m = scale d k := by
  obtain ⟨n,leastN,_,upper⟩ := least inv pd bad
  have eq : n = m := Row314PairedOppositeWindows.first_unique leastN first
  subst n
  exact ⟨upper,finite_window (k:=18) pd first.1 upper
    (cap.trans_le (Nat.mul_le_mul_right m (by decide : 196609 ≤ 2^18)))⟩

/-- The two original payers and their common least opposite's actual separating
issued buyer have one and the same dyadic scale. Below is needed only at b and c. -/
theorem at_three_scales {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b c : ℕ}
    (pb : 0 < b) (floorB : b ≤ old b) (belowB : Row314CommonRank.Below old P b)
    (badB : ¬ThreeLowPairRank.Q P b) (pc : 0 < c) (keep : S c)
    (belowC : TriplingAgreementBelowWith V P c) (badC : ¬Q P c) :
    Residual4 c ∧ ∃ m, FirstOpposite P m ∧ m%2=1 ∧ old b < 2^1029*m ∧
      m ≤ 4*b-1 ∧ V c < 196609*m ∧ m ≤ 4*c-1 ∧ c%144=10 ∧ V c=c ∧
      ∃ r ∈ paperRequests, ∃ t, source r t=m ∧ (∀ h, drops m h m = false) ∧
      let d := parent r t
      0 < d ∧ S d ∧ Residual4 d ∧ V d=d ∧ old b ≤ old d ∧ c ≤ d ∧
      d < 196609*m ∧ d ≤ 196608*m+212362 ∧ ¬Q P d ∧ m ≤ 4*d-1 ∧
      ∃ i : Fin 1032, ∃ j : Fin 21, ∃ k : Fin 21,
        2^Nat.log2 m = scale b i ∧ scale b i = scale c j ∧ scale c j = scale d k := by
  obtain ⟨res,m,first,odd,pbnd,ub,pcnd,uc,resC,rankC,issued,i,j,ei,ebc⟩ :=
    Row314PairedOppositeWindowsClient.at_both_prices inv pb floorB belowB badB pc keep belowC badC
  obtain ⟨r,mem,t,src,live,pd,sd,rd,rank,lowB,lowC,cap,sharp,diff⟩ := issued
  obtain ⟨upper,k,ek⟩ := issued_scale inv first pd diff cap
  exact ⟨res,m,first,odd,pbnd,ub,pcnd,uc,resC,rankC,r,mem,t,src,live,
    pd,sd,rd,rank,lowB,lowC,cap,sharp,diff,upper,i,j,k,ei,ebc,(ei.trans ebc).symm.trans ek⟩

#print axioms at_three_scales

end CollatzConjecture.Row314PairedOppositeThirdScaleClient
