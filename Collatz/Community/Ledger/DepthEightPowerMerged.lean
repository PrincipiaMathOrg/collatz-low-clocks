import Collatz.Community.Ledger.DepthEightPowerCallback
import Collatz.Community.Ledger.Original54HeightOneBook
import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.DepthEightPowerMerged
open Function
open DepthEightPowerContacts (b)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

/-- The 132 cofactor classes `q mod 4096` (valuation `v2 (N q) = 54`) on which the two physical
arms of `b q` merge at the common clock 112. -/
def start : List ℕ := [4,18,68,70,82,132,164,224,260,262,324,338,370,390,402,518,530,564,580,594,608,614,644,658,736,754,836,840,850,886,896,902,1028,1042,1092,1106,1138,1156,1186,1188,1200,1248,1312,1316,1348,1362,1394,1398,1414,1542,1554,1604,1618,1632,1650,1668,1682,1712,1760,1824,1860,1874,1888,1926,1956,2052,2066,2100,2116,2118,2130,2180,2212,2272,2308,2310,2372,2386,2418,2438,2450,2468,2566,2578,2582,2612,2628,2642,2656,2692,2704,2706,2784,2822,2884,2898,2950,2962,3076,3090,3140,3154,3204,3234,3236,3248,3296,3326,3360,3396,3410,3424,3442,3446,3462,3590,3602,3652,3654,3666,3680,3698,3716,3730,3746,3808,3844,3908,3922,3936,3974,4004]

theorem table : ∀ q0 ∈ start, pair 112 112 (b q0) (9*b q0-1)
    (102679698618486581521232959635456*4096) (9*(102679698618486581521232959635456*4096)) := by
  decide +kernel

theorem merged {q0 : ℕ} (hit : q0 ∈ start) (n : ℕ) :
    shortcutStep^[112] (b (q0+4096*n))=shortcutStep^[112] (9*b (q0+4096*n)-1) := by
  have e1 : b (q0+4096*n)=b q0+102679698618486581521232959635456*4096*n := by unfold b;ring
  have e2 : 9*b (q0+4096*n)-1=(9*b q0-1)+9*(102679698618486581521232959635456*4096)*n := by
    unfold b;omega
  rw [e2,e1]
  exact lift (table q0 hit) n

theorem paid {q0 : ℕ} (hit : q0 ∈ start) (n : ℕ) (W : ℕ → ℕ) :
    Row314CommonRank.Paid W (DepthEightPowerCallback.h (q0+4096*n)) := by
  left
  have e : 82+288*DepthEightPowerCallback.h (q0+4096*n)=b (q0+4096*n) :=
    (DepthEightPowerCallback.demand (q0+4096*n)).1
  refine ⟨112,?_⟩
  show shortcutStep^[112] (82+288*DepthEightPowerCallback.h (q0+4096*n))=
    shortcutStep^[112] (9*(82+288*DepthEightPowerCallback.h (q0+4096*n))-1)
  rw [e]
  exact merged hit n

#print axioms paid
end CollatzConjecture.DepthEightPowerMerged
