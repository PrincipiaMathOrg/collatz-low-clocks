import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparse2828EarlierBuyer
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private move row from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxHeartbeats 3000000

def buyer (t : ℕ) : ℕ := (93078027781084522+182395784908505088*t)
def donor (t : ℕ) : ℕ := (9816823242536266+19237055439568896*t)
def wallet (t : ℕ) : ℕ := (239939158016+470184984576*t)

theorem raw (t : ℕ) : buyer t = 378082666+339738624*(273969519+536870912*t) := by
  unfold buyer
  omega

private theorem lowerB (t : ℕ) : shortcutStep^[26] (93078027781084522+182395784908505088*t) = 2211279280275439+4333224817852416*t := by
  exact row 93078027781084522 182395784908505088 26 2211279280275439 4333224817852416 t (by decide +kernel) (by decide +kernel)

private theorem lowerD (t : ℕ) : shortcutStep^[18] (9816823242536266+19237055439568896*t) = 2211279280275439+4333224817852416*t := by
  exact row 9816823242536266 19237055439568896 18 2211279280275439 4333224817852416 t (by decide +kernel) (by decide +kernel)

private theorem upperB (t : ℕ) : shortcutStep^[51] (837702250029760697+1641562064176545792*t) = 105067891358333+205891132094649*t := by
  exact row 837702250029760697 1641562064176545792 51 105067891358333 205891132094649 t (by decide +kernel) (by decide +kernel)

private theorem upperD (t : ℕ) : shortcutStep^[28] (88351409182826393+173133498956120064*t) = 239939158016+470184984576*t := by
  exact row 88351409182826393 173133498956120064 28 239939158016 470184984576 t (by decide +kernel) (by decide +kernel)

private theorem small (t : ℕ) : shortcutStep^[15] (239939158015+470184984576*t) = 105067891358333+205891132094649*t := by
  exact row 239939158015 470184984576 15 105067891358333 205891132094649 t (by decide +kernel) (by decide +kernel)

theorem paths (t : ℕ) :
    shortcutStep^[26] (buyer t) = shortcutStep^[18] (donor t) ∧
    shortcutStep^[28] (9*donor t-1) = wallet t ∧
    shortcutStep^[51] (9*buyer t-1) = shortcutStep^[15] (wallet t-1) := by
  refine ⟨(lowerB t).trans (lowerD t).symm, ?_, ?_⟩
  · rw [show 9*donor t-1 = (88351409182826393+173133498956120064*t) by unfold donor; omega]
    exact upperD t
  · rw [show 9*buyer t-1 = (837702250029760697+1641562064176545792*t) by unfold buyer; omega,
        show wallet t-1 = (239939158015+470184984576*t) by unfold wallet; omega]
    exact (upperB t).trans (small t).symm

theorem original_of_price (t : ℕ) (prior : V (donor t) < V (buyer t))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (buyer t) := by
  have old := below (donor t) (by unfold donor; omega) (by unfold donor; omega) prior
  change P (donor t) ↔ P (9*donor t-1) at old
  obtain ⟨lo,hiD,hiB⟩ := paths t
  have floor : buyer t ≤ V (buyer t) := by unfold V rank; split <;> omega
  have buy (a : ℕ) (ha : 0 < a) (cost : 196609*a ≤ buyer t) : P a ↔ P 1 :=
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below ha (cost.trans floor)
  have l := (OneFamilyChainEndToEnd.label_iterate inv 28 (9*donor t-1)).trans
    ((Iff.of_eq (congrArg P hiD)).trans
      (buy (wallet t) (by unfold wallet; omega) (by unfold wallet buyer; omega)))
  have r := (move inv hiB).trans (buy (wallet t-1) (by unfold wallet; omega)
    (by unfold wallet buyer; omega))
  exact ((move inv lo).trans (old.trans l)).trans r.symm

theorem original (t : ℕ) (live : S (donor t))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (buyer t) := by
  have full : V (donor t) = donor t := by
    change sparse Nat.size paperRequests (donor t)=true at live
    simp [V,rank,live]
  have minimum : buyer t ≤ V (buyer t) := by unfold V rank; split <;> omega
  apply original_of_price t _ inv below
  rw [full]
  exact Nat.lt_of_lt_of_le (by unfold donor buyer; omega) minimum

#print axioms raw
#print axioms paths
#print axioms original_of_price
#print axioms original
end CollatzConjecture.OneFamilySparse2828EarlierBuyer
