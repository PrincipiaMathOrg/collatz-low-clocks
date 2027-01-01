import Collatz.Community.Ledger.Row314RegisteredCarryCharts
import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53Whole37563
open Row314RegisteredCarryCharts (FootEntry UsedEntry Chart buyer)
open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)
set_option maxRecDepth 50000
set_option maxHeartbeats 1600000

private def foot_b729_132_0 : FootEntry :=
  ⟨⟨3968434,3359232⟩, Row314FootRank.b729_132[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_132, .b729_132, .of729_132, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_135_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_135[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_135, .breplace729_135, List.getElem_mem (by decide +kernel)⟩⟩

private def c3 : Chart := ⟨foot_b729_132_0,unit_replace729_135_0,(101859572391705953749,147573952589676412928),(566525484264783021,820781032088272896),1100445,1594323,90,false⟩

theorem chart3 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1100445+1594323*k))) :
    ThreeLowPairRank.Q P (buyer (1100445+1594323*k)) :=
  Row314RegisteredCarryCharts.original c3 (by decide +kernel) k inv below

private def foot_b81_64_0 : FootEntry :=
  ⟨⟨669106,373248⟩, Row314FootRank.b81_64[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_64, .b81_64, .of81_64, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_530_11 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_530[11]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_530, .breplace729_530, List.getElem_mem (by decide +kernel)⟩⟩

private def c4 : Chart := ⟨foot_b81_64_0,unit_replace729_530_11,(3222418984994092615616,9444732965739290427392),(1180085077512485086,3458764513820540928),1631886,4782969,86,false⟩

theorem chart4 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1631886+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (1631886+4782969*k)) :=
  Row314RegisteredCarryCharts.original c4 (by decide +kernel) k inv below

private def foot_b81_37_0 : FootEntry :=
  ⟨⟨544690,373248⟩, Row314FootRank.b81_37[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_37, .b81_37, .of81_37, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def c5 : Chart := ⟨foot_b81_37_0,unit_replace729_530_11,(6370663306907189424747,9444732965739290427392),(2333006582119332062,3458764513820540928),3226209,4782969,86,false⟩

theorem chart5 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (3226209+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (3226209+4782969*k)) :=
  Row314RegisteredCarryCharts.original c5 (by decide +kernel) k inv below

#print axioms chart3
#print axioms chart4
#print axioms chart5
end CollatzConjecture.Row314Raw53Whole37563
