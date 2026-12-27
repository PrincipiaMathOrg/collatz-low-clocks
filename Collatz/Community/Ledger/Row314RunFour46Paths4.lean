import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths4

open ThreeHeightSixGateCertificates (Form value upper)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Ticket cheap)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private unmarked_unshielded from Collatz.Community.Ledger.Row314CrossBranch3247Payment
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 90000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 8192


abbrev buyer32 (n : ℕ) : ℕ := 669872779800077677149586+13071141489701703760478208*n
private def b32 : Form := ⟨669872779800077677149586,13071141489701703760478208⟩
private def g32_0 : Form := ⟨598715976646500975383019257645362,11682667931703362164193616740745216⟩
private theorem g32_0_ticket (n : ℕ) : Ticket (value g32_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_1 : Form := ⟨18965138038694448760660079922994,370064301985047250503374330658816⟩
private theorem g32_1_ticket (n : ℕ) : Ticket (value g32_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_2 : Form := ⟨606884417238222360341084909467954,11842057663521512016107978581082112⟩
private theorem g32_2_ticket (n : ℕ) : Ticket (value g32_2 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_2) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_3 : Form := ⟨512058727044750116537790341934898,9991736153596275763591106927788032⟩
private theorem g32_3_ticket (n : ℕ) : Ticket (value g32_3 n) := by
  let r := Row314JointInterior.b13824_8882[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_3) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_4 : Form := ⟨113790828232166692563953409318706,2220385811910283503020245983952896⟩
private theorem g32_4_ticket (n : ℕ) : Ticket (value g32_4 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_4) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_5 : Form := ⟨63145825661935649747427883632946,1232156383421838978254795515625472⟩
private theorem g32_5_ticket (n : ℕ) : Ticket (value g32_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 32. -/
theorem pay32 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer32 n)) (budget : L*(buyer32 n) ≤ old (buyer32 n)) : Q P (buyer32 n) := by
  have paid0 : Q P (value g32_0 n) :=
    cheap (x:=buyer32 n) low (g32_0_ticket n)
      (by unfold buyer32 g32_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g32_0 ⟨8940212146328505536505890,174449211009120179071170507⟩ ⟨175970195676183974475045624626,3433683820292512484657849089281⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g32_1 n) :=
    cheap (x:=buyer32 n) low (g32_1_ticket n)
      (by unfold buyer32 g32_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g32_1 ⟨110372989460845747364270,2153693963075557766310747⟩ ⟨8940212146328505536505890,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g32_2 n) :=
    cheap (x:=buyer32 n) low (g32_2_ticket n)
      (by unfold buyer32 g32_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g32_2 ⟨8940212146328505536505316,174449211009120179071170507⟩ ⟨110372989460845747364270,2153693963075557766310747⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g32_3 n) :=
    cheap (x:=buyer32 n) low (g32_3_ticket n)
      (by unfold buyer32 g32_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g32_3 ⟨8940212146328505536505316,174449211009120179071170507⟩ ⟨26820636438985516609515949,523347633027360537213511521⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g32_4 n) :=
    cheap (x:=buyer32 n) low (g32_4_ticket n)
      (by unfold buyer32 g32_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g32_4 ⟨993356905147611726278434,19383245667680019896796723⟩ ⟨26820636438985516609515949,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g32_5 n) :=
    cheap (x:=buyer32 n) low (g32_5_ticket n)
      (by unfold buyer32 g32_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g32_5 ⟨14253585849770901932478695594665,278128389443693511257285776231761⟩ ⟨993356905147611726278434,19383245667680019896796723⟩
    102 102 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b32 ⟨14253585849770901932478695594665,278128389443693511257285776231761⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b32) ⟨175970195676183974475045624626,3433683820292512484657849089281⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b32 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer33 (n : ℕ) : ℕ := 874109365576666798407058+13071141489701703760478208*n
private def b33 : Form := ⟨874109365576666798407058,13071141489701703760478208⟩
private def g33_0 : Form := ⟨781257663079366009198544519219506,11682667931703362164193616740745216⟩
private theorem g33_0_ticket (n : ℕ) : Ticket (value g33_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_1 : Form := ⟨37121089135816218074663014762546,555096452977570875755061495988224⟩
private theorem g33_1_ticket (n : ℕ) : Ticket (value g33_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_2 : Form := ⟨250567351666759472003974995618610,3746901057598603411346665097920512⟩
private theorem g33_2_ticket (n : ℕ) : Ticket (value g33_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_3 : Form := ⟨602040671735452476495878884799026,9002716493739417840031299941695488⟩
private theorem g33_3_ticket (n : ℕ) : Ticket (value g33_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_4 : Form := ⟨111363267407448654223988874916402,1665289358932712627265184487964672⟩
private theorem g33_4_ticket (n : ℕ) : Ticket (value g33_4 n) := by
  let r := Row314JointInterior.b41472_6834[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_5 : Form := ⟨791916568230745985592791588557618,11842057663521512016107978581082112⟩
private theorem g33_5_ticket (n : ℕ) : Ticket (value g33_5 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_5) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_6 : Form := ⟨20880612638896622666997434192434,312241754799883617612222091493376⟩
private theorem g33_6_ticket (n : ℕ) : Ticket (value g33_6 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_6) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_7 : Form := ⟨59460807084982960641566936248882,889157184566856082966054315229184⟩
private theorem g33_7_ticket (n : ℕ) : Ticket (value g33_7 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_7) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_8 : Form := ⟨4640136141977027259332765167666,69387056622196359469382686998528⟩
private theorem g33_8_ticket (n : ℕ) : Ticket (value g33_8 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_8) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_9 : Form := ⟨82398269152901883782659063564594,1232156383421838978254795515625472⟩
private theorem g33_9_ticket (n : ℕ) : Ticket (value g33_9 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_9) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 33. -/
theorem pay33 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer33 n)) (budget : L*(buyer33 n) ≤ old (buyer33 n)) : Q P (buyer33 n) := by
  have paid0 : Q P (value g33_0 n) :=
    cheap (x:=buyer33 n) low (g33_0_ticket n)
      (by unfold buyer33 g33_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g33_0 ⟨34997943205038025003478786,523347633027360537213511521⟩ ⟨688864516104763446143473549937,10301051460877537453973547267843⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g33_1 n) :=
    cheap (x:=buyer33 n) low (g33_1_ticket n)
      (by unfold buyer33 g33_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g33_1 ⟨34997943205038025003478786,523347633027360537213511521⟩ ⟨11665981068346008334492939,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g33_2 n) :=
    cheap (x:=buyer33 n) low (g33_2_ticket n)
      (by unfold buyer33 g33_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g33_2 ⟨11665981068346008334492939,174449211009120179071170507⟩ ⟨2834833399608080025281777123,42391158275216203514294433201⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g33_3 n) :=
    cheap (x:=buyer33 n) low (g33_3_ticket n)
      (by unfold buyer33 g33_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g33_3 ⟨2834833399608080025281777123,42391158275216203514294433201⟩ ⟨11665981068346008334492910,174449211009120179071170507⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g33_4 n) :=
    cheap (x:=buyer33 n) low (g33_4_ticket n)
      (by unfold buyer33 g33_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g33_4 ⟨3888660356115336111497651,58149737003040059690390169⟩ ⟨11665981068346008334492910,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g33_5 n) :=
    cheap (x:=buyer33 n) low (g33_5_ticket n)
      (by unfold buyer33 g33_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g33_5 ⟨3888660356115336111497651,58149737003040059690390169⟩ ⟨314981488845342225031301306,4710128697246244834921603689⟩
    91 91 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g33_6 n) :=
    cheap (x:=buyer33 n) low (g33_6_ticket n)
      (by unfold buyer33 g33_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g33_6 ⟨1296220118705112037165850,19383245667680019896796723⟩ ⟨314981488845342225031301306,4710128697246244834921603689⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g33_7 n) :=
    cheap (x:=buyer33 n) low (g33_7_ticket n)
      (by unfold buyer33 g33_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g33_7 ⟨11665981068346008334492646,174449211009120179071170507⟩ ⟨1296220118705112037165850,19383245667680019896796723⟩
    73 73 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g33_8 n) :=
    cheap (x:=buyer33 n) low (g33_8_ticket n)
      (by unfold buyer33 g33_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g33_8 ⟨3888660356115336111497647,58149737003040059690390169⟩ ⟨11665981068346008334492646,174449211009120179071170507⟩
    82 82 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g33_9 n) :=
    cheap (x:=buyer33 n) low (g33_9_ticket n)
      (by unfold buyer33 g33_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g33_9 ⟨55798025804485839137621357544856,834385168331080533771857328695283⟩ ⟨3888660356115336111497647,58149737003040059690390169⟩
    102 102 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b33 ⟨55798025804485839137621357544856,834385168331080533771857328695283⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b33) ⟨688864516104763446143473549937,10301051460877537453973547267843⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b33 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer34 (n : ℕ) : ℕ := 2099528880236201525951890+13071141489701703760478208*n
private def b34 : Form := ⟨2099528880236201525951890,13071141489701703760478208⟩
private def g34_0 : Form := ⟨1876507781676556212091696088664370,11682667931703362164193616740745216⟩
private theorem g34_0_ticket (n : ℕ) : Ticket (value g34_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_1 : Form := ⟨89161381602463487676700030011442,555096452977570875755061495988224⟩
private theorem g34_1_ticket (n : ℕ) : Ticket (value g34_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_2 : Form := ⟨601839325816628541817724848548658,3746901057598603411346665097920512⟩
private theorem g34_2_ticket (n : ℕ) : Ticket (value g34_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_3 : Form := ⟨1446045343023522898998813254332978,9002716493739417840031299941695488⟩
private theorem g34_3_ticket (n : ℕ) : Ticket (value g34_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_4 : Form := ⟨802452434422171389090299647248178,4995868076798137881795553463894016⟩
private theorem g34_4_ticket (n : ℕ) : Ticket (value g34_4 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_4) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_5 : Form := ⟨482015114341174299666270993101362,3000905497913139280010433313898496⟩
private theorem g34_5_ticket (n : ℕ) : Ticket (value g34_5 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_6 : Form := ⟨507801931157780332158705243761458,3161447767348821628323748676370432⟩
private theorem g34_6_ticket (n : ℕ) : Ticket (value g34_6 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_7 : Form := ⟨197912930098699287994046143154482,1232156383421838978254795515625472⟩
private theorem g34_7_ticket (n : ℕ) : Ticket (value g34_7 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_7) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 34. -/
theorem pay34 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer34 n)) (budget : L*(buyer34 n) ≤ old (buyer34 n)) : Q P (buyer34 n) := by
  have paid0 : Q P (value g34_0 n) :=
    cheap (x:=buyer34 n) low (g34_0_ticket n)
      (by unfold buyer34 g34_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g34_0 ⟨9340198200150341707471721,58149737003040059690390169⟩ ⟨1654588090562032582453493606297,10301051460877537453973547267843⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g34_1 n) :=
    cheap (x:=buyer34 n) low (g34_1_ticket n)
      (by unfold buyer34 g34_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g34_1 ⟨9340198200150341707471721,58149737003040059690390169⟩ ⟨84061783801353075367245524,523347633027360537213511521⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g34_2 n) :=
    cheap (x:=buyer34 n) low (g34_2_ticket n)
      (by unfold buyer34 g34_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g34_2 ⟨84061783801353075367245524,523347633027360537213511521⟩ ⟨61281040391186391942721922114,381520424476945831628649898809⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g34_3 n) :=
    cheap (x:=buyer34 n) low (g34_3_ticket n)
      (by unfold buyer34 g34_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g34_3 ⟨61281040391186391942721922114,381520424476945831628649898809⟩ ⟨9340198200150341707471715,58149737003040059690390169⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g34_4 n) :=
    cheap (x:=buyer34 n) low (g34_4_ticket n)
      (by unfold buyer34 g34_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g34_4 ⟨9340198200150341707471715,58149737003040059690390169⟩ ⟨756556054212177678305208773,4710128697246244834921603689⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g34_5 n) :=
    cheap (x:=buyer34 n) low (g34_5_ticket n)
      (by unfold buyer34 g34_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g34_5 ⟨84061783801353075367245419,523347633027360537213511521⟩ ⟨756556054212177678305208773,4710128697246244834921603689⟩
    70 70 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g34_6 n) :=
    cheap (x:=buyer34 n) low (g34_6_ticket n)
      (by unfold buyer34 g34_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g34_6 ⟨1037799800016704634163525,6461081889226673298932241⟩ ⟨84061783801353075367245419,523347633027360537213511521⟩
    78 78 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g34_7 n) :=
    cheap (x:=buyer34 n) low (g34_7_ticket n)
      (by unfold buyer34 g34_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g34_7 ⟨14891292815058293242081442456672,92709463147897837085761925410587⟩ ⟨1037799800016704634163525,6461081889226673298932241⟩
    102 102 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b34 ⟨14891292815058293242081442456672,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b34) ⟨1654588090562032582453493606297,10301051460877537453973547267843⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b34 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer35 (n : ℕ) : ℕ := 3937658152225503617269138+13071141489701703760478208*n
private def b35 : Form := ⟨3937658152225503617269138,13071141489701703760478208⟩
private def g35_0 : Form := ⟨3519382959572341516431423442831666,11682667931703362164193616740745216⟩
private theorem g35_0_ticket (n : ℕ) : Ticket (value g35_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_1 : Form := ⟨111481213534956261386503662587698,370064301985047250503374330658816⟩
private theorem g35_1_ticket (n : ℕ) : Ticket (value g35_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_2 : Form := ⟨1504996382721909528717799799427634,4995868076798137881795553463894016⟩
private theorem g35_2_ticket (n : ℕ) : Ticket (value g35_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_3 : Form := ⟨3567398833118600364368118043731250,11842057663521512016107978581082112⟩
private theorem g35_3_ticket (n : ℕ) : Ticket (value g35_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_4 : Form := ⟨1003330921814606352478514637261106,3330578717865425254530368975929344⟩
private theorem g35_4_ticket (n : ℕ) : Ticket (value g35_4 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_4) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_5 : Form := ⟨79365043620100697803476255486514,263453980612401802360312389697536⟩
private theorem g35_5_ticket (n : ℕ) : Ticket (value g35_5 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_5) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_6 : Form := ⟨3483787922967383168328175864114,11564509437032726578230447833088⟩
private theorem g35_6_ticket (n : ℕ) : Ticket (value g35_6 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_6) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_7 : Form := ⟨3567398833118600364368079554738482,11842057663521512016107978581082112⟩
private theorem g35_7_ticket (n : ℕ) : Ticket (value g35_7 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_7) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_8 : Form := ⟨668887281209737568319014905306930,2220385811910283503020245983952896⟩
private theorem g35_8_ticket (n : ℕ) : Ticket (value g35_8 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_8) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_9 : Form := ⟨371184921517395394311126762539314,1232156383421838978254795515625472⟩
private theorem g35_9_ticket (n : ℕ) : Ticket (value g35_9 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_9) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 35. -/
theorem pay35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer35 n)) (budget : L*(buyer35 n) ≤ old (buyer35 n)) : Q P (buyer35 n) := by
  have paid0 : Q P (value g35_0 n) :=
    cheap (x:=buyer35 n) low (g35_0_ticket n)
      (by unfold buyer35 g35_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g35_0 ⟨157657544695825650912895550,523347633027360537213511521⟩ ⟨1034391150749312095639507896946,3433683820292512484657849089281⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g35_1 n) :=
    cheap (x:=buyer35 n) low (g35_1_ticket n)
      (by unfold buyer35 g35_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g35_1 ⟨5839168322067616700477612,19383245667680019896796723⟩ ⟨157657544695825650912895550,523347633027360537213511521⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g35_2 n) :=
    cheap (x:=buyer35 n) low (g35_2_ticket n)
      (by unfold buyer35 g35_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g35_2 ⟨5839168322067616700477612,19383245667680019896796723⟩ ⟨4256753706787292574648179147,14130386091738734504764811067⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g35_3 n) :=
    cheap (x:=buyer35 n) low (g35_3_ticket n)
      (by unfold buyer35 g35_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g35_3 ⟨52552514898608550304298527,174449211009120179071170507⟩ ⟨4256753706787292574648179147,14130386091738734504764811067⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g35_4 n) :=
    cheap (x:=buyer35 n) low (g35_4_ticket n)
      (by unfold buyer35 g35_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g35_4 ⟨5839168322067616700477506,19383245667680019896796723⟩ ⟨52552514898608550304298527,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g35_5 n) :=
    cheap (x:=buyer35 n) low (g35_5_ticket n)
      (by unfold buyer35 g35_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g35_5 ⟨52552514898608550304297544,174449211009120179071170507⟩ ⟨5839168322067616700477506,19383245667680019896796723⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g35_6 n) :=
    cheap (x:=buyer35 n) low (g35_6_ticket n)
      (by unfold buyer35 g35_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g35_6 ⟨216265493409911729647319,717897987691852588770249⟩ ⟨52552514898608550304297544,174449211009120179071170507⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g35_7 n) :=
    cheap (x:=buyer35 n) low (g35_7_ticket n)
      (by unfold buyer35 g35_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g35_7 ⟨52552514898608550304297943,174449211009120179071170507⟩ ⟨216265493409911729647319,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g35_8 n) :=
    cheap (x:=buyer35 n) low (g35_8_ticket n)
      (by unfold buyer35 g35_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g35_8 ⟨5839168322067616700477615,19383245667680019896796723⟩ ⟨52552514898608550304297943,174449211009120179071170507⟩
    87 87 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g35_9 n) :=
    cheap (x:=buyer35 n) low (g35_9_ticket n)
      (by unfold buyer35 g35_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g35_9 ⟨27928561070231426582266713217535,92709463147897837085761925410587⟩ ⟨5839168322067616700477615,19383245667680019896796723⟩
    102 102 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b35 ⟨27928561070231426582266713217535,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b35) ⟨1034391150749312095639507896946,3433683820292512484657849089281⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b35 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer36 (n : ℕ) : ℕ := 4958841081108449223556498+13071141489701703760478208*n
private def b36 : Form := ⟨4958841081108449223556498,13071141489701703760478208⟩
private def g36_0 : Form := ⟨415508567975312501766473314829362,1095250118597190202893151569444864⟩
private theorem g36_0_ticket (n : ℕ) : Ticket (value g36_0 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_0) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_1 : Form := ⟨1263532384147842700488718097879602,3330578717865425254530368975929344⟩
private theorem g36_1_ticket (n : ℕ) : Ticket (value g36_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_2 : Form := ⟨1895298576221764050733076967474994,4995868076798137881795553463894016⟩
private theorem g36_2_ticket (n : ℕ) : Ticket (value g36_2 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_3 : Form := ⟨1138463192009673517168553280516658,3000905497913139280010433313898496⟩
private theorem g36_3_ticket (n : ℕ) : Ticket (value g36_3 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_4 : Form := ⟨1199368630265335063354525266717490,3161447767348821628323748676370432⟩
private theorem g36_4_ticket (n : ℕ) : Ticket (value g36_4 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_5 : Form := ⟨467447138972226564487282662197554,1232156383421838978254795515625472⟩
private theorem g36_5_ticket (n : ℕ) : Ticket (value g36_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 36. -/
theorem pay36 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer36 n)) (budget : L*(buyer36 n) ≤ old (buyer36 n)) : Q P (buyer36 n) := by
  have paid0 : Q P (value g36_0 n) :=
    cheap (x:=buyer36 n) low (g36_0_ticket n)
      (by unfold buyer36 g36_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g36_0 ⟨11723829292886981701530621213413,30903154382632612361920641803529⟩ ⟨595632235578264578648103254,1570042899082081611640534563⟩
    105 105 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g36_1 n) :=
    cheap (x:=buyer36 n) low (g36_1_ticket n)
      (by unfold buyer36 g36_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g36_1 ⟨7353484389855118254914855,19383245667680019896796723⟩ ⟨595632235578264578648103254,1570042899082081611640534563⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g36_2 n) :=
    cheap (x:=buyer36 n) low (g36_2_ticket n)
      (by unfold buyer36 g36_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g36_2 ⟨7353484389855118254914855,19383245667680019896796723⟩ ⟨595632235578264578648103194,1570042899082081611640534563⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g36_3 n) :=
    cheap (x:=buyer36 n) low (g36_3_ticket n)
      (by unfold buyer36 g36_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g36_3 ⟨1786896706734793735944309578,4710128697246244834921603689⟩ ⟨595632235578264578648103194,1570042899082081611640534563⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g36_4 n) :=
    cheap (x:=buyer36 n) low (g36_4_ticket n)
      (by unfold buyer36 g36_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g36_4 ⟨66181359508696064294233724,174449211009120179071170507⟩ ⟨1786896706734793735944309578,4710128697246244834921603689⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g36_5 n) :=
    cheap (x:=buyer36 n) low (g36_5_ticket n)
      (by unfold buyer36 g36_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g36_5 ⟨35171487878660945104591863640237,92709463147897837085761925410587⟩ ⟨66181359508696064294233724,174449211009120179071170507⟩
    102 102 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b36 ⟨35171487878660945104591863640237,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b36) ⟨11723829292886981701530621213413,30903154382632612361920641803529⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b36 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer37 (n : ℕ) : ℕ := 5367314252661627466071442+13071141489701703760478208*n
private def b37 : Form := ⟨5367314252661627466071442,13071141489701703760478208⟩
private def g37_0 : Form := ⟨4797174764602396753140100273850674,11682667931703362164193616740745216⟩
private theorem g37_0_ticket (n : ℕ) : Ticket (value g37_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_1 : Form := ⟨227935494846856206615465404008498,555096452977570875755061495988224⟩
private theorem g37_1_ticket (n : ℕ) : Ticket (value g37_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_2 : Form := ⟨1823483958774849652923723462591538,4440771623820567006040491967905792⟩
private theorem g37_2_ticket (n : ℕ) : Ticket (value g37_2 n) := by
  let r := Row314JointInterior.b41472_31204[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_3 : Form := ⟨3646967917549699305847446925174066,8881543247641134012080983935811584⟩
private theorem g37_3_ticket (n : ℕ) : Ticket (value g37_3 n) := by
  let r := Row314JointInterior.b41472_31204[14]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_3) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_4 : Form := ⟨1823483958774849652923723462586930,4440771623820567006040491967905792⟩
private theorem g37_4_ticket (n : ℕ) : Ticket (value g37_4 n) := by
  let r := Row314JointInterior.b41472_31204[18]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_5 : Form := ⟨505952025954159032557745022060850,1232156383421838978254795515625472⟩
private theorem g37_5_ticket (n : ℕ) : Ticket (value g37_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 37. -/
theorem pay37 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer37 n)) (budget : L*(buyer37 n) ≤ old (buyer37 n)) : Q P (buyer37 n) := by
  have paid0 : Q P (value g37_0 n) :=
    cheap (x:=buyer37 n) low (g37_0_ticket n)
      (by unfold buyer37 g37_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g37_0 ⟨71632897352731069890207790,174449211009120179071170507⟩ ⟨38068658602032752513521923809321,92709463147897837085761925410587⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g37_1 n) :=
    cheap (x:=buyer37 n) low (g37_1_ticket n)
      (by unfold buyer37 g37_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g37_1 ⟨71632897352731069890207790,174449211009120179071170507⟩ ⟨23877632450910356630069267,58149737003040059690390169⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g37_2 n) :=
    cheap (x:=buyer37 n) low (g37_2_ticket n)
      (by unfold buyer37 g37_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g37_2 ⟨23877632450910356630069267,58149737003040059690390169⟩ ⟨1934088228523738887035610527,4710128697246244834921603689⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g37_3 n) :=
    cheap (x:=buyer37 n) low (g37_3_ticket n)
      (by unfold buyer37 g37_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g37_3 ⟨1934088228523738887035610527,4710128697246244834921603689⟩ ⟨214898692058193209670623392,523347633027360537213511521⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g37_4 n) :=
    cheap (x:=buyer37 n) low (g37_4_ticket n)
      (by unfold buyer37 g37_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g37_4 ⟨214898692058193209670623392,523347633027360537213511521⟩ ⟨7959210816970118876689756,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g37_5 n) :=
    cheap (x:=buyer37 n) low (g37_5_ticket n)
      (by unfold buyer37 g37_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g37_5 ⟨12689552867344250837840641269773,30903154382632612361920641803529⟩ ⟨7959210816970118876689756,19383245667680019896796723⟩
    102 102 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b37 ⟨12689552867344250837840641269773,30903154382632612361920641803529⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b37) ⟨38068658602032752513521923809321,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b37 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer38 (n : ℕ) : ℕ := 6388497181544573072358802+13071141489701703760478208*n
private def b38 : Form := ⟨6388497181544573072358802,13071141489701703760478208⟩
private def g38_0 : Form := ⟨1070603099393760360415823550089266,2190500237194380405786303138889728⟩
private theorem g38_0_ticket (n : ℕ) : Ticket (value g38_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_1 : Form := ⟨4635455939457337286857306204385842,9484343302046464884971246029111296⟩
private theorem g38_1_ticket (n : ℕ) : Ticket (value g38_1 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_1) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_2 : Form := ⟨1831291235341170286165849365393970,3746901057598603411346665097920512⟩
private theorem g38_2_ticket (n : ℕ) : Ticket (value g38_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_3 : Form := ⟨5787784645028883867388363465443634,11842057663521512016107978581082112⟩
private theorem g38_3_ticket (n : ℕ) : Ticket (value g38_3 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_3) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_4 : Form := ⟨542604810471457862567659129548850,1110192905955141751510122991976448⟩
private theorem g38_4_ticket (n : ℕ) : Ticket (value g38_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_5 : Form := ⟨2441721647121560381554466073907762,4995868076798137881795553463894016⟩
private theorem g38_5_ticket (n : ℕ) : Ticket (value g38_5 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_5) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_6 : Form := ⟨5787784645028883867388364027684146,11842057663521512016107978581082112⟩
private theorem g38_6_ticket (n : ℕ) : Ticket (value g38_6 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_6) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_7 : Form := ⟨542604810471457862567657846485810,1110192905955141751510122991976448⟩
private theorem g38_7_ticket (n : ℕ) : Ticket (value g38_7 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_7) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_8 : Form := ⟨271302405235728931283828923242802,555096452977570875755061495988224⟩
private theorem g38_8_ticket (n : ℕ) : Ticket (value g38_8 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_8) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_9 : Form := ⟨90434135078576310427942899550258,185032150992523625251687165329408⟩
private theorem g38_9_ticket (n : ℕ) : Ticket (value g38_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_10 : Form := ⟨5787784645028883867388325538691378,11842057663521512016107978581082112⟩
private theorem g38_10_ticket (n : ℕ) : Ticket (value g38_10 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_10) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_11 : Form := ⟨1085209620942915725135311027298098,2220385811910283503020245983952896⟩
private theorem g38_11_ticket (n : ℕ) : Ticket (value g38_11 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_11) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_12 : Form := ⟨602214243408990202733900921719090,1232156383421838978254795515625472⟩
private theorem g38_12_ticket (n : ℕ) : Ticket (value g38_12 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_12) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 38. -/
theorem pay38 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer38 n)) (budget : L*(buyer38 n) ≤ old (buyer38 n)) : Q P (buyer38 n) := by
  have paid0 : Q P (value g38_0 n) :=
    cheap (x:=buyer38 n) low (g38_0_ticket n)
      (by unfold buyer38 g38_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g38_0 ⟨85261741962818583880142972,174449211009120179071170507⟩ ⟨1678206867054158186512854601186,3433683820292512484657849089281⟩
    106 106 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g38_1 n) :=
    cheap (x:=buyer38 n) low (g38_1_ticket n)
      (by unfold buyer38 g38_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g38_1 ⟨767355677665367254921286723,1570042899082081611640534563⟩ ⟨85261741962818583880142972,174449211009120179071170507⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g38_2 n) :=
    cheap (x:=buyer38 n) low (g38_2_ticket n)
      (by unfold buyer38 g38_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g38_2 ⟨767355677665367254921286723,1570042899082081611640534563⟩ ⟨255785225888455751640428909,523347633027360537213511521⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g38_3 n) :=
    cheap (x:=buyer38 n) low (g38_3_ticket n)
      (by unfold buyer38 g38_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g38_3 ⟨767355677665367254921286969,1570042899082081611640534563⟩ ⟨255785225888455751640428909,523347633027360537213511521⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g38_4 n) :=
    cheap (x:=buyer38 n) low (g38_4_ticket n)
      (by unfold buyer38 g38_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g38_4 ⟨767355677665367254921286969,1570042899082081611640534563⟩ ⟨255785225888455751640428936,523347633027360537213511521⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g38_5 n) :=
    cheap (x:=buyer38 n) low (g38_5_ticket n)
      (by unfold buyer38 g38_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g38_5 ⟨255785225888455751640428936,523347633027360537213511521⟩ ⟨85261741962818583880142978,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g38_6 n) :=
    cheap (x:=buyer38 n) low (g38_6_ticket n)
      (by unfold buyer38 g38_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g38_6 ⟨28420580654272861293380999,58149737003040059690390169⟩ ⟨85261741962818583880142978,174449211009120179071170507⟩
    91 91 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g38_7 n) :=
    cheap (x:=buyer38 n) low (g38_7_ticket n)
      (by unfold buyer38 g38_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g38_7 ⟨28420580654272861293380999,58149737003040059690390169⟩ ⟨85261741962818583880142777,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g38_8 n) :=
    cheap (x:=buyer38 n) low (g38_8_ticket n)
      (by unfold buyer38 g38_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g38_8 ⟨85261741962818583880142777,174449211009120179071170507⟩ ⟨3157842294919206810375659,6461081889226673298932241⟩
    85 85 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g38_9 n) :=
    cheap (x:=buyer38 n) low (g38_9_ticket n)
      (by unfold buyer38 g38_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g38_9 ⟨3157842294919206810375659,6461081889226673298932241⟩ ⟨116957122034044696680580,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g38_10 n) :=
    cheap (x:=buyer38 n) low (g38_10_ticket n)
      (by unfold buyer38 g38_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g38_10 ⟨85261741962818583880142414,174449211009120179071170507⟩ ⟨116957122034044696680580,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g38_11 n) :=
    cheap (x:=buyer38 n) low (g38_11_ticket n)
      (by unfold buyer38 g38_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g38_11 ⟨9473526884757620431127000,19383245667680019896796723⟩ ⟨85261741962818583880142414,174449211009120179071170507⟩
    87 87 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g38_12 n) :=
    cheap (x:=buyer38 n) low (g38_12_ticket n)
      (by unfold buyer38 g38_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g38_12 ⟨45311585410462271035847074232021,92709463147897837085761925410587⟩ ⟨9473526884757620431127000,19383245667680019896796723⟩
    102 102 0 0 n (by decide +kernel) paid12
  have lo := Row314DyadicAnchor.contact inv b38 ⟨45311585410462271035847074232021,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b38) ⟨1678206867054158186512854601186,3433683820292512484657849089281⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b38 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8.trans (edge9.trans (edge10.symm.trans (edge11.symm.trans (edge12.symm))))))))))))).symm.trans hi.symm)


abbrev buyer39 (n : ℕ) : ℕ := 6796970353097751314873746+13071141489701703760478208*n
private def b39 : Form := ⟨6796970353097751314873746,13071141489701703760478208⟩
private def g39_0 : Form := ⟨6074966569632451989848777104869682,11682667931703362164193616740745216⟩
private theorem g39_0_ticket (n : ℕ) : Ticket (value g39_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_1 : Form := ⟨192432779594185347434116797419314,370064301985047250503374330658816⟩
private theorem g39_1_ticket (n : ℕ) : Ticket (value g39_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_2 : Form := ⟨72162292347819505287793783998514,138774113244392718938765373997056⟩
private theorem g39_2_ticket (n : ℕ) : Ticket (value g39_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_3 : Form := ⟨640719130390922670804363281582386,1232156383421838978254795515625472⟩
private theorem g39_3_ticket (n : ℕ) : Ticket (value g39_3 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_3) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 39. -/
theorem pay39 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer39 n)) (budget : L*(buyer39 n) ≤ old (buyer39 n)) : Q P (buyer39 n) := by
  have paid0 : Q P (value g39_0 n) :=
    cheap (x:=buyer39 n) low (g39_0_ticket n)
      (by unfold buyer39 g39_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g39_0 ⟨30237759935617863158705690,58149737003040059690390169⟩ ⟨5356528459314897604975237155680,10301051460877537453973547267843⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g39_1 n) :=
    cheap (x:=buyer39 n) low (g39_1_ticket n)
      (by unfold buyer39 g39_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g39_1 ⟨3359751103957540350967298,6461081889226673298932241⟩ ⟨30237759935617863158705690,58149737003040059690390169⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g39_2 n) :=
    cheap (x:=buyer39 n) low (g39_2_ticket n)
      (by unfold buyer39 g39_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g39_2 ⟨3359751103957540350967298,6461081889226673298932241⟩ ⟨373305678217504483440811,717897987691852588770249⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g39_3 n) :=
    cheap (x:=buyer39 n) low (g39_3_ticket n)
      (by unfold buyer39 g39_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g39_3 ⟨144626268401502235334331403203305,278128389443693511257285776231761⟩ ⟨373305678217504483440811,717897987691852588770249⟩
    102 102 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b39 ⟨144626268401502235334331403203305,278128389443693511257285776231761⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b39) ⟨5356528459314897604975237155680,10301051460877537453973547267843⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b39 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths4
