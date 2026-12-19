import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparse12217EarlierBuyer
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private move row from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxHeartbeats 3000000

def buyer (t : ℕ) : ℕ := (565884802813963867498+1196698744784701882368*t)
def donor (t : ℕ) : ℕ := (59683162796785251658+126214320739011526656*t)
def wallet (t : ℕ) : ℕ := (1458753761312768+3084883683803136*t)

theorem raw (t : ℕ) : buyer t = 2024540804458+2229025112064*(253870985+536870912*t) := by
  unfold buyer
  omega

private theorem lowerB (t : ℕ) : shortcutStep^[26] (565884802813963867498+1196698744784701882368*t) = 13443874664258469871+28430288029929701376*t := by
  exact row 565884802813963867498 1196698744784701882368 26 13443874664258469871 28430288029929701376 t (by decide +kernel) (by decide +kernel)

private theorem lowerD (t : ℕ) : shortcutStep^[18] (59683162796785251658+126214320739011526656*t) = 13443874664258469871+28430288029929701376*t := by
  exact row 59683162796785251658 126214320739011526656 18 13443874664258469871 28430288029929701376 t (by decide +kernel) (by decide +kernel)

private theorem upperB (t : ℕ) : shortcutStep^[51] (5092963225325674807481+10770288703062316941312*t) = 638779359648959531+1350851717672992089*t := by
  exact row 5092963225325674807481 10770288703062316941312 51 638779359648959531 1350851717672992089 t (by decide +kernel) (by decide +kernel)

private theorem upperD (t : ℕ) : shortcutStep^[28] (537148465171067264921+1135928886651103739904*t) = 1458753761312768+3084883683803136*t := by
  exact row 537148465171067264921 1135928886651103739904 28 1458753761312768 3084883683803136 t (by decide +kernel) (by decide +kernel)

private theorem small (t : ℕ) : shortcutStep^[15] (1458753761312767+3084883683803136*t) = 638779359648959531+1350851717672992089*t := by
  exact row 1458753761312767 3084883683803136 15 638779359648959531 1350851717672992089 t (by decide +kernel) (by decide +kernel)

theorem paths (t : ℕ) :
    shortcutStep^[26] (buyer t) = shortcutStep^[18] (donor t) ∧
    shortcutStep^[28] (9*donor t-1) = wallet t ∧
    shortcutStep^[51] (9*buyer t-1) = shortcutStep^[15] (wallet t-1) := by
  refine ⟨(lowerB t).trans (lowerD t).symm, ?_, ?_⟩
  · rw [show 9*donor t-1 = (537148465171067264921+1135928886651103739904*t) by unfold donor; omega]
    exact upperD t
  · rw [show 9*buyer t-1 = (5092963225325674807481+10770288703062316941312*t) by unfold buyer; omega,
        show wallet t-1 = (1458753761312767+3084883683803136*t) by unfold wallet; omega]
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
end CollatzConjecture.OneFamilySparse12217EarlierBuyer
