import Collatz.Community.Ledger.OneFamilySparse12206OddOriginal
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

namespace CollatzConjecture.OneFamilySparse12206TernaryInterval
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse12206OddPaths OneFamilySparse12206OddWallet OneFamilySparse12206RawCensus

private def coeff (a d h : ℕ) := (shortcutStep^[h] a,shortcutSlope h a*(d/2^h))
private theorem affine (a d h j : ℕ) (width : 2^h ∣ d) :
    shortcutStep^[h] (a+d*j)=(coeff a d h).1+(coeff a d h).2*j := by
  obtain ⟨k,rfl⟩ := width
  unfold coeff
  rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

private theorem contact {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (a d h c s k j : ℕ)
    (ok : 2^h ∣ d ∧ 2^k ∣ s ∧ coeff a d h=coeff c s k) : P (a+d*j) ↔ P (c+s*j) := by
  obtain ⟨w,v,matchHeads⟩ := ok
  have left := label_iterate inv h (a+d*j)
  have right := label_iterate inv k (c+s*j)
  rw [affine _ _ _ _ w,matchHeads] at left
  rw [affine _ _ _ _ v] at right
  exact left.trans right.symm

private theorem interval_at {P : ℕ → Prop} {b : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b) {a : ℕ} (pos : 0 < a) (fee : 196609*a≤b) : P a ↔ P 1 := by
  have cash : b≤V b := by unfold V rank;split <;> omega
  exact interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below pos (fee.trans cash)

/-- Both priced interval calls on the pure 13-trit class, for every remaining binary lift. -/
theorem original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (B (51+128*(1155578+1594323*j)))) :
    Q P (B (51+128*(1155578+1594323*j))) := by
  let t := 51+128*(1155578+1594323*j)
  have b : B t=226134500411962522+311992186885373952*j := by unfold B t;omega
  have e : E t=44668543291251850+61628086298345472*j := by unfold E t;omega
  have bh : 9*B t-1=2035210503707662697+2807929681968365568*j := by rw [b];omega
  have eh : 9*E t-1=402016889621266649+554652776685109248*j := by rw [e];omega
  have bp := contact inv 226134500411962522 311992186885373952 28 796935061503 1099511627776 40 j (by decide +kernel)
  have ep := contact inv 44668543291251850 61628086298345472 32 1008620937215 1391569403904 34 j (by decide +kernel)
  have hi := contact inv 2035210503707662697 2807929681968365568 21 402016889621266649 554652776685109248 25 j (by decide +kernel)
  rw [←b] at bp
  rw [←e] at ep
  rw [←bh,←eh] at hi
  obtain ⟨_,_,paidE⟩ := comparisons_of_table catalogue t (by dsimp [t];omega) below
  have low := interval_at (b:=B t) inv below (a:=796935061503+1099511627776*j) (by omega) (by rw [b];omega)
  have upper := interval_at (b:=B t) inv below (a:=1008620937215+1391569403904*j) (by omega) (by rw [b];omega)
  exact bp.trans (low.trans (upper.symm.trans (ep.symm.trans (paidE.trans hi.symm))))

#print axioms original
end CollatzConjecture.OneFamilySparse12206TernaryInterval
