import Collatz.Community.Ledger.Row314RegisteredCarryCharts
import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53Whole37563
open Row314RegisteredCarryCharts (FootEntry UsedEntry Chart buyer)
open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)
set_option maxRecDepth 50000
set_option maxHeartbeats 1600000

private def foot_b243_27_0 : FootEntry :=
  ⟨⟨1245106,1119744⟩, Row314FootRank.b243_27[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_27, .b243_27, .of243_27, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_2059_1 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_2059[1]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_2059, .breplace2187_2059, List.getElem_mem (by decide +kernel)⟩⟩

private def c6 : Chart := ⟨foot_b243_27_0,unit_replace2187_2059_1,(3090610961708158615,1180591620717411303424),(30559019518842874,11673330234144325632),37563,14348907,89,false⟩

theorem chart6 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (37563+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (37563+14348907*k)) :=
  Row314RegisteredCarryCharts.original c6 (by decide +kernel) k inv below

private def foot_b243_172_0 : FootEntry :=
  ⟨⟨1913266,1119744⟩, Row314FootRank.b243_172[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_172, .b243_172, .of243_172, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_530_11 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_530[11]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_530, .breplace729_530, List.getElem_mem (by decide +kernel)⟩⟩

private def c7 : Chart := ⟨foot_b243_172_0,unit_replace729_530_11,(3172969209606762077958,9444732965739290427392),(3485928086726179038,10376293541461622784),4820532,14348907,86,false⟩

theorem chart7 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (4820532+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (4820532+14348907*k)) :=
  Row314RegisteredCarryCharts.original c7 (by decide +kernel) k inv below

theorem wallet8 (k : ℕ) : stock (1864201725007584624133949746 + 2785365088392105618523029504 * k) = (1864201725007584624133949746 + 2785365088392105618523029504 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_10468,.b41472_10468Path,Row314JointInterior.b41472_10468[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (1864201725007584624133949746 + 2785365088392105618523029504 * k) % 603979776 = 1360415026 % 603979776
  omega


theorem chart8 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (9603501+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (9603501+14348907*k)) :=
  Row314SignedFloorBuyer.original 9603501 14348907 (1864201725007584624133949746,2785365088392105618523029504) 88 false .zero wallet8 (by decide +kernel) k True.intro inv below

#print axioms chart6
#print axioms chart7
#print axioms chart8
end CollatzConjecture.Row314Raw53Whole37563
