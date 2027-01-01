import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact24Paths1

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

private theorem transfer {b : ℕ} {P : ℕ → Prop} (inv : Inv P) (low : Below old P b)
    (own : Row314OwnTwoLift.OwnOne b) (phase : b%95551488=69597586)
    (fund : L*b ≤ old b → Q P b) : Q P b := by
  have nd : ¬Discounted b := by
    rintro ⟨_,h,_,_,_,terminal,_⟩
    exact Row314RunFiveNoTerminal.no_terminal phase h terminal
  by_cases held : Shield b
  · exact fund (Row314CriticalOriginal.at_shield own.1 held nd).ge
  · exact unmarked_unshielded (extra:=Extra) inv own held nd low


abbrev buyer8 (n : ℕ) : ℕ := 729889467730622866+1168651117953810432*n
private def b8 : Form := ⟨729889467730622866,1168651117953810432⟩
private def g8_0 : Form := ⟨34401661383790097680001842,55081682656191541772550144⟩
private theorem g8_0_ticket (n : ℕ) : Ticket (value g8_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_1 : Form := ⟨955601705105280490567474,1530046740449765049237504⟩
private theorem g8_1_ticket (n : ℕ) : Ticket (value g8_1 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_1) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_2 : Form := ⟨326178715342602407303858482,522255954073519803473068032⟩
private theorem g8_2_ticket (n : ℕ) : Ticket (value g8_2 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_2) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_3 : Form := ⟨348316821510874738657986610,557702036893939360447070208⟩
private theorem g8_3_ticket (n : ℕ) : Ticket (value g8_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_4 : Form := ⟨217452476895068271544984882,348170636049013202315378688⟩
private theorem g8_4_ticket (n : ℕ) : Ticket (value g8_4 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_4) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_5 : Form := ⟨81544678835650601817765682,130563988518379950868267008⟩
private theorem g8_5_ticket (n : ℕ) : Ticket (value g8_5 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_5) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_6 : Form := ⟨195928212099867040843812658,313707395752840890251476992⟩
private theorem g8_6_ticket (n : ℕ) : Ticket (value g8_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_7 : Form := ⟨434904953790136543844536882,696341272098026404630757376⟩
private theorem g8_7_ticket (n : ℕ) : Ticket (value g8_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:19:5. -/
theorem pay8 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer8 n)) : Q P (buyer8 n) := by
  apply transfer inv low (by constructor <;> unfold buyer8 <;> omega) (by unfold buyer8; omega)
  intro budget
  have paid0 : Q P (value g8_0 n) :=
    cheap (x:=buyer8 n) low (g8_0_ticket n)
      (by unfold buyer8 g8_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g8_0 ⟨7593157473973139540,12157665459056928801⟩ ⟨2531052491324379859,4052555153018976267⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g8_1 n) :=
    cheap (x:=buyer8 n) low (g8_1_ticket n)
      (by unfold buyer8 g8_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g8_1 ⟨7593157473973139540,12157665459056928801⟩ ⟨2531052491324379845,4052555153018976267⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g8_2 n) :=
    cheap (x:=buyer8 n) low (g8_2_ticket n)
      (by unfold buyer8 g8_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g8_2 ⟨2531052491324379845,4052555153018976267⟩ ⟨7593157473973139533,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g8_3 n) :=
    cheap (x:=buyer8 n) low (g8_3_ticket n)
      (by unfold buyer8 g8_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g8_3 ⟨7593157473973139533,12157665459056928801⟩ ⟨68338417265758255787,109418989131512359209⟩
    73 73 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g8_4 n) :=
    cheap (x:=buyer8 n) low (g8_4_ticket n)
      (by unfold buyer8 g8_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g8_4 ⟨68338417265758255787,109418989131512359209⟩ ⟨2531052491324379844,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g8_5 n) :=
    cheap (x:=buyer8 n) low (g8_5_ticket n)
      (by unfold buyer8 g8_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g8_5 ⟨281228054591597761,450283905890997363⟩ ⟨2531052491324379844,4052555153018976267⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g8_6 n) :=
    cheap (x:=buyer8 n) low (g8_6_ticket n)
      (by unfold buyer8 g8_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g8_6 ⟨5535411798526418728304,8862938119652501095929⟩ ⟨281228054591597761,450283905890997363⟩
    69 69 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g8_7 n) :=
    cheap (x:=buyer8 n) low (g8_7_ticket n)
      (by unfold buyer8 g8_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g8_7 ⟨615045755391824305736,984770902183611232881⟩ ⟨5535411798526418728304,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b8 ⟨615045755391824305736,984770902183611232881⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b8) ⟨2531052491324379859,4052555153018976267⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b8 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer9 (n : ℕ) : ℕ := 949011552346962322+1168651117953810432*n
private def b9 : Form := ⟨949011552346962322,1168651117953810432⟩
private def g9_0 : Form := ⟨931864101704708578382386,1147535055337323786928128⟩
private theorem g9_0_ticket (n : ℕ) : Ticket (value g9_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_1 : Form := ⟨848203413462774741883195954,1044511908147039606946136064⟩
private theorem g9_1_ticket (n : ℕ) : Ticket (value g9_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_2 : Form := ⟨536753722581912141347721778,660980191874298501270601728⟩
private theorem g9_2_ticket (n : ℕ) : Ticket (value g9_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_3 : Form := ⟨254748348803524707765964594,313707395752840890251476992⟩
private theorem g9_3_ticket (n : ℕ) : Ticket (value g9_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_4 : Form := ⟨565468942308516494712803890,696341272098026404630757376⟩
private theorem g9_4_ticket (n : ℕ) : Ticket (value g9_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:25:5. -/
theorem pay9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer9 n)) : Q P (buyer9 n) := by
  apply transfer inv low (by constructor <;> unfold buyer9 <;> omega) (by unfold buyer9; omega)
  intro budget
  have paid0 : Q P (value g9_0 n) :=
    cheap (x:=buyer9 n) low (g9_0_ticket n)
      (by unfold buyer9 g9_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g9_0 ⟨3290906582515437898,4052555153018976267⟩ ⟨1096968860838479303,1350851717672992089⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g9_1 n) :=
    cheap (x:=buyer9 n) low (g9_1_ticket n)
      (by unfold buyer9 g9_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g9_1 ⟨3290906582515437898,4052555153018976267⟩ ⟨88854477727916823239,109418989131512359209⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g9_2 n) :=
    cheap (x:=buyer9 n) low (g9_2_ticket n)
      (by unfold buyer9 g9_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g9_2 ⟨365656286946159767,450283905890997363⟩ ⟨88854477727916823239,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g9_3 n) :=
    cheap (x:=buyer9 n) low (g9_3_ticket n)
      (by unfold buyer9 g9_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g9_3 ⟨266563433183750469770,328256967394537077627⟩ ⟨365656286946159767,450283905890997363⟩
    69 69 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g9_4 n) :=
    cheap (x:=buyer9 n) low (g9_4_ticket n)
      (by unfold buyer9 g9_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g9_4 ⟨88854477727916823545,109418989131512359209⟩ ⟨266563433183750469770,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b9 ⟨88854477727916823545,109418989131512359209⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b9) ⟨1096968860838479303,1350851717672992089⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b9 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer10 (n : ℕ) : ℕ := 1314215026707528082+2337302235907620864*n
private def b10 : Form := ⟨1314215026707528082,2337302235907620864⟩
private def g10_0 : Form := ⟨1290468806497622261797426,2295070110674647573856256⟩
private theorem g10_0_ticket (n : ℕ) : Ticket (value g10_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_1 : Form := ⟨440480019284521732151218738,783383931110279705209602048⟩
private theorem g10_1_ticket (n : ℕ) : Ticket (value g10_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_2 : Form := ⟨1174613384758724619053863474,2089023816294079213892272128⟩
private theorem g10_2_ticket (n : ℕ) : Ticket (value g10_2 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_2) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_3 : Form := ⟨743310032542630422994784818,1321960383748597002541203456⟩
private theorem g10_3_ticket (n : ℕ) : Ticket (value g10_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_4 : Form := ⟨352781909976287485969551154,627414791505681780502953984⟩
private theorem g10_4_ticket (n : ℕ) : Ticket (value g10_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_5 : Form := ⟨783075589839149746159915570,1392682544196052809261514752⟩
private theorem g10_5_ticket (n : ℕ) : Ticket (value g10_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:35:6. -/
theorem pay10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer10 n)) : Q P (buyer10 n) := by
  apply transfer inv low (by constructor <;> unfold buyer10 <;> omega) (by unfold buyer10; omega)
  intro budget
  have paid0 : Q P (value g10_0 n) :=
    cheap (x:=buyer10 n) low (g10_0_ticket n)
      (by unfold buyer10 g10_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g10_0 ⟨2278665033916933991,4052555153018976267⟩ ⟨6835995101750801989,12157665459056928801⟩
    73 73 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g10_1 n) :=
    cheap (x:=buyer10 n) low (g10_1_ticket n)
      (by unfold buyer10 g10_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g10_1 ⟨2278665033916933991,4052555153018976267⟩ ⟨6835995101750801972,12157665459056928801⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g10_2 n) :=
    cheap (x:=buyer10 n) low (g10_2_ticket n)
      (by unfold buyer10 g10_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g10_2 ⟨6835995101750801972,12157665459056928801⟩ ⟨61523955915757217747,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g10_3 n) :=
    cheap (x:=buyer10 n) low (g10_3_ticket n)
      (by unfold buyer10 g10_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g10_3 ⟨759555011305644664,1350851717672992089⟩ ⟨61523955915757217747,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g10_4 n) :=
    cheap (x:=buyer10 n) low (g10_4_ticket n)
      (by unfold buyer10 g10_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g10_4 ⟨1661146809725444879378,2954312706550833698643⟩ ⟨759555011305644664,1350851717672992089⟩
    70 70 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g10_5 n) :=
    cheap (x:=buyer10 n) low (g10_5_ticket n)
      (by unfold buyer10 g10_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g10_5 ⟨184571867747271653696,328256967394537077627⟩ ⟨1661146809725444879378,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b10 ⟨184571867747271653696,328256967394537077627⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b10) ⟨6835995101750801989,12157665459056928801⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b10 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer11 (n : ℕ) : ℕ := 145563908753717650+4674604471815241728*n
private def b11 : Form := ⟨145563908753717650,4674604471815241728⟩
private def g11_0 : Form := ⟨142933751160298474869298,4590140221349295147712512⟩
private theorem g11_0_ticket (n : ℕ) : Ticket (value g11_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_1 : Form := ⟨36591040297036409617909810,1175075896665419557814403072⟩
private theorem g11_1_ticket (n : ℕ) : Ticket (value g11_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_2 : Form := ⟨1715205013923579460471090,55081682656191541772550144⟩
private theorem g11_2_ticket (n : ℕ) : Ticket (value g11_2 n) := by
  let r := Row314JointInterior.b124416_6322[19]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_2) (r:=r) .b124416_6322Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_3 : Form := ⟨12197013432345453944500786,391691965555139852604801024⟩
private theorem g11_3_ticket (n : ℕ) : Ticket (value g11_3 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_3) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_4 : Form := ⟨12197013432345454359794482,391691965555139852604801024⟩
private theorem g11_4_ticket (n : ℕ) : Ticket (value g11_4 n) := by
  let r := Row314JointInterior.b41472_10468[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_5 : Form := ⟨5293842635566603454770,170005193383307227693056⟩
private theorem g11_5_ticket (n : ℕ) : Ticket (value g11_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_6 : Form := ⟨32525369152921252792516402,1044511908147039606946136064⟩
private theorem g11_6_ticket (n : ℕ) : Ticket (value g11_6 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_7 : Form := ⟨13721640111388653521842738,440653461249532334180401152⟩
private theorem g11_7_ticket (n : ℕ) : Ticket (value g11_7 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_8 : Form := ⟨69465803063905058434451506,2230808147575757441788280832⟩
private theorem g11_8_ticket (n : ℕ) : Ticket (value g11_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_9 : Form := ⟨43367158870561670387295538,1392682544196052809261514752⟩
private theorem g11_9_ticket (n : ℕ) : Ticket (value g11_9 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_9) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_10 : Form := ⟨16262684576460626383632178,522255954073519803473068032⟩
private theorem g11_10_ticket (n : ℕ) : Ticket (value g11_10 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_10) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_11 : Form := ⟨39074514223446595718074162,1254829583011363561005907968⟩
private theorem g11_11_ticket (n : ℕ) : Ticket (value g11_11 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_11) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_12 : Form := ⟨86734317741123341529158194,2785365088392105618523029504⟩
private theorem g11_12_ticket (n : ℕ) : Ticket (value g11_12 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_12) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:3:7. -/
theorem pay11 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer11 n)) : Q P (buyer11 n) := by
  apply transfer inv low (by constructor <;> unfold buyer11 <;> omega) (by unfold buyer11; omega)
  intro budget
  have paid0 : Q P (value g11_0 n) :=
    cheap (x:=buyer11 n) low (g11_0_ticket n)
      (by unfold buyer11 g11_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g11_0 ⟨126193728703722929,4052555153018976267⟩ ⟨1135743558333506383,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g11_1 n) :=
    cheap (x:=buyer11 n) low (g11_1_ticket n)
      (by unfold buyer11 g11_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g11_1 ⟨126193728703722929,4052555153018976267⟩ ⟨42064576234574312,1350851717672992089⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g11_2 n) :=
    cheap (x:=buyer11 n) low (g11_2_ticket n)
      (by unfold buyer11 g11_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g11_2 ⟨42064576234574312,1350851717672992089⟩ ⟨1135743558333504875,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g11_3 n) :=
    cheap (x:=buyer11 n) low (g11_3_ticket n)
      (by unfold buyer11 g11_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g11_3 ⟨1557947267947196,50031545098999707⟩ ⟨1135743558333504875,36472996377170786403⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g11_4 n) :=
    cheap (x:=buyer11 n) low (g11_4_ticket n)
      (by unfold buyer11 g11_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g11_4 ⟨1557947267947196,50031545098999707⟩ ⟨30665076075004632623,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g11_5 n) :=
    cheap (x:=buyer11 n) low (g11_5_ticket n)
      (by unfold buyer11 g11_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g11_5 ⟨4673841803841590,150094635296999121⟩ ⟨30665076075004632623,984770902183611232881⟩
    74 74 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g11_6 n) :=
    cheap (x:=buyer11 n) low (g11_6_ticket n)
      (by unfold buyer11 g11_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g11_6 ⟨4673841803841590,150094635296999121⟩ ⟨67064521376035216376039,2153693963075557766310747⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g11_7 n) :=
    cheap (x:=buyer11 n) low (g11_7_ticket n)
      (by unfold buyer11 g11_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g11_7 ⟨67064521376035216376039,2153693963075557766310747⟩ ⟨3407230675000519049,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g11_8 n) :=
    cheap (x:=buyer11 n) low (g11_8_ticket n)
      (by unfold buyer11 g11_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g11_8 ⟨3407230675000519049,109418989131512359209⟩ ⟨3407230675000519046,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g11_9 n) :=
    cheap (x:=buyer11 n) low (g11_9_ticket n)
      (by unfold buyer11 g11_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g11_9 ⟨3407230675000519046,109418989131512359209⟩ ⟨378581186111168783,12157665459056928801⟩
    87 87 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g11_10 n) :=
    cheap (x:=buyer11 n) low (g11_10_ticket n)
      (by unfold buyer11 g11_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g11_10 ⟨378581186111168789,12157665459056928801⟩ ⟨378581186111168783,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g11_11 n) :=
    cheap (x:=buyer11 n) low (g11_11_ticket n)
      (by unfold buyer11 g11_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g11_11 ⟨275985684675042045085,8862938119652501095929⟩ ⟨378581186111168789,12157665459056928801⟩
    71 71 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g11_12 n) :=
    cheap (x:=buyer11 n) low (g11_12_ticket n)
      (by unfold buyer11 g11_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g11_12 ⟨30665076075004672324,984770902183611232881⟩ ⟨275985684675042045085,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid12
  have lo := Row314DyadicAnchor.contact inv b11 ⟨30665076075004672324,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b11) ⟨1135743558333506383,36472996377170786403⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b11 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.trans (edge7.trans (edge8.trans (edge9.trans (edge10.symm.trans (edge11.symm.trans (edge12.symm))))))))))))).symm.trans hi.symm)


abbrev buyer12 (n : ℕ) : ℕ := 2482866144661338514+4674604471815241728*n
private def b12 : Form := ⟨2482866144661338514,4674604471815241728⟩
private def g12_0 : Form := ⟨2438003861834946048725554,4590140221349295147712512⟩
private theorem g12_0_ticket (n : ℕ) : Ticket (value g12_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_1 : Form := ⟨624128988629746188525111346,1175075896665419557814403072⟩
private theorem g12_1_ticket (n : ℕ) : Ticket (value g12_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_2 : Form := ⟨554781323226441056265584434,1044511908147039606946136064⟩
private theorem g12_2_ticket (n : ℕ) : Ticket (value g12_2 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_3 : Form := ⟨234048370736154820612043314,440653461249532334180401152⟩
private theorem g12_3_ticket (n : ℕ) : Ticket (value g12_3 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_4 : Form := ⟨277390661613220528120166194,522255954073519803473068032⟩
private theorem g12_4_ticket (n : ℕ) : Ticket (value g12_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_5 : Form := ⟨666489305729128376221028146,1254829583011363561005907968⟩
private theorem g12_5_ticket (n : ℕ) : Ticket (value g12_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_6 : Form := ⟨1479416861937176150790672946,2785365088392105618523029504⟩
private theorem g12_6_ticket (n : ℕ) : Ticket (value g12_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:67:7. -/
theorem pay12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer12 n)) : Q P (buyer12 n) := by
  apply transfer inv low (by constructor <;> unfold buyer12 <;> omega) (by unfold buyer12; omega)
  intro budget
  have paid0 : Q P (value g12_0 n) :=
    cheap (x:=buyer12 n) low (g12_0_ticket n)
      (by unfold buyer12 g12_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g12_0 ⟨717490435071070354,1350851717672992089⟩ ⟨58116725240756698754,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g12_1 n) :=
    cheap (x:=buyer12 n) low (g12_1_ticket n)
      (by unfold buyer12 g12_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g12_1 ⟨717490435071070354,1350851717672992089⟩ ⟨239163478357023452,450283905890997363⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g12_2 n) :=
    cheap (x:=buyer12 n) low (g12_2_ticket n)
      (by unfold buyer12 g12_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g12_2 ⟨239163478357023452,450283905890997363⟩ ⟨381303834304604699843804,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g12_3 n) :=
    cheap (x:=buyer12 n) low (g12_3_ticket n)
      (by unfold buyer12 g12_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g12_3 ⟨381303834304604699843804,717897987691852588770249⟩ ⟨19372241746918899551,36472996377170786403⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g12_4 n) :=
    cheap (x:=buyer12 n) low (g12_4_ticket n)
      (by unfold buyer12 g12_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g12_4 ⟨2152471305213211063,4052555153018976267⟩ ⟨19372241746918899551,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g12_5 n) :=
    cheap (x:=buyer12 n) low (g12_5_ticket n)
      (by unfold buyer12 g12_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g12_5 ⟨14122364233503877779149,26588814358957503287787⟩ ⟨2152471305213211063,4052555153018976267⟩
    71 71 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g12_6 n) :=
    cheap (x:=buyer12 n) low (g12_6_ticket n)
      (by unfold buyer12 g12_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g12_6 ⟨1569151581500430866294,2954312706550833698643⟩ ⟨14122364233503877779149,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b12 ⟨1569151581500430866294,2954312706550833698643⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b12) ⟨58116725240756698754,109418989131512359209⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b12 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact24Paths1
