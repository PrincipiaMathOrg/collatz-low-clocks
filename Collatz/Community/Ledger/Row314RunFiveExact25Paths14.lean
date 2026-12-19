import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths14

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


abbrev buyer112 (n : ℕ) : ℕ := 34639032062109153682+37396835774521933824*n
private def b112 : Form := ⟨34639032062109153682,37396835774521933824⟩
private def g112_0 : Form := ⟨34013148118850995873419826,36721121770794361181700096⟩
private theorem g112_0_ticket (n : ℕ) : Ticket (value g112_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g112_1 : Form := ⟨15479761632757075454952098098,16712190530352633711138177024⟩
private theorem g112_1_ticket (n : ℕ) : Ticket (value g112_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g112_2 : Form := ⟨1934970204094634431914338098,2089023816294079213892272128⟩
private theorem g112_2_ticket (n : ℕ) : Ticket (value g112_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g112_3 : Form := ⟨4897893329114543405783168050,5287841534994388010164813824⟩
private theorem g112_3_ticket (n : ℕ) : Ticket (value g112_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g112_4 : Form := ⟨967485102047317215957168946,1044511908147039606946136064⟩
private theorem g112_4_ticket (n : ℕ) : Ticket (value g112_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:474:9. -/
theorem pay112 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer112 n)) : Q P (buyer112 n) := by
  apply transfer inv low (by constructor <;> unfold buyer112 <;> omega) (by unfold buyer112; omega)
  intro budget
  have paid0 : Q P (value g112_0 n) :=
    cheap (x:=buyer112 n) low (g112_0_ticket n)
      (by unfold buyer112 g112_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g112_0 ⟨11261106853419432478,12157665459056928801⟩ ⟨304049885042324676926,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g112_1 n) :=
    cheap (x:=buyer112 n) low (g112_1_ticket n)
      (by unfold buyer112 g112_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g112_1 ⟨33783320560258297433,36472996377170786403⟩ ⟨11261106853419432478,12157665459056928801⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g112_2 n) :=
    cheap (x:=buyer112 n) low (g112_2_ticket n)
      (by unfold buyer112 g112_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g112_2 ⟨33783320560258297433,36472996377170786403⟩ ⟨1994871295762692205099754,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g112_3 n) :=
    cheap (x:=buyer112 n) low (g112_3_ticket n)
      (by unfold buyer112 g112_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g112_3 ⟨1994871295762692205099754,2153693963075557766310747⟩ ⟨17953841661864229845897767,19383245667680019896796723⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g112_4 n) :=
    cheap (x:=buyer112 n) low (g112_4_ticket n)
      (by unfold buyer112 g112_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g112_4 ⟨73884122065284896492774,79766443076872509863361⟩ ⟨17953841661864229845897767,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b112 ⟨73884122065284896492774,79766443076872509863361⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b112) ⟨304049885042324676926,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b112 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer113 (n : ℕ) : ℕ := 382946167088085394+74793671549043867648*n
private def b113 : Form := ⟨382946167088085394,74793671549043867648⟩
private def g113_0 : Form := ⟨376026809275692369089074,73442243541588722363400192⟩
private theorem g113_0_ticket (n : ℕ) : Ticket (value g113_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_1 : Form := ⟨96262863174577246538172466,18801214346646712925030449152⟩
private theorem g113_1_ticket (n : ℕ) : Ticket (value g113_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_2 : Form := ⟨846060320870307708982066,165245047968574625317650432⟩
private theorem g113_2_ticket (n : ℕ) : Ticket (value g113_2 n) := by
  let donor := Row314JointCheap.book729_87[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g113_2) (g:=donor) (e:=origin)
    .of729_87 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨2801618049112649,547187354725515264⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g113_3 : Form := ⟨48131431587288616122763570,9400607173323356462515224576⟩
private theorem g113_3_ticket (n : ℕ) : Ticket (value g113_3 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_3) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_4 : Form := ⟨1903635721958192485012018,371801357929292906964713472⟩
private theorem g113_4_ticket (n : ℕ) : Ticket (value g113_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_5 : Form := ⟨171133978977026204497071922,33424381060705267422276354048⟩
private theorem g113_5_ticket (n : ℕ) : Ticket (value g113_5 n) :=
  Row314FloorTable.direct (a:=⟨31129325362,19327352832⟩) (x:=g113_5)
    (fun u => Row314DirectSupport.Donors.gate0 u) ⟨8854496550281955,1729382256910270464⟩
    (by decide +kernel) (by decide +kernel) n

private def g113_6 : Form := ⟨3565291228688046152208178,696341272098026404630757376⟩
private theorem g113_6_ticket (n : ℕ) : Ticket (value g113_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_7 : Form := ⟨182749029307986491025262642,35692930361212119068612493312⟩
private theorem g113_7_ticket (n : ℕ) : Ticket (value g113_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_8 : Form := ⟨42783494744256553903748914,8356095265176316855569088512⟩
private theorem g113_8_ticket (n : ℕ) : Ticket (value g113_8 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_8) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_9 : Form := ⟨121832686205324328374051122,23795286907474746045741662208⟩
private theorem g113_9_ticket (n : ℕ) : Ticket (value g113_9 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_9) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_10 : Form := ⟨216591442142798806503989554,42302732279955104081318510592⟩
private theorem g113_10_ticket (n : ℕ) : Ticket (value g113_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_11 : Form := ⟨42783494744256554375186482,8356095265176316855569088512⟩
private theorem g113_11_ticket (n : ℕ) : Ticket (value g113_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:5:10. -/
theorem pay113 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer113 n)) : Q P (buyer113 n) := by
  apply transfer inv low (by constructor <;> unfold buyer113 <;> omega) (by unfold buyer113; omega)
  intro budget
  have paid0 : Q P (value g113_0 n) :=
    cheap (x:=buyer113 n) low (g113_0_ticket n)
      (by unfold buyer113 g113_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g113_0 ⟨1680686946906587075,328256967394537077627⟩ ⟨45378547566477851396,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g113_1 n) :=
    cheap (x:=buyer113 n) low (g113_1_ticket n)
      (by unfold buyer113 g113_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g113_1 ⟨1680686946906587075,328256967394537077627⟩ ⟨62247664700243968,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g113_2 n) :=
    cheap (x:=buyer113 n) low (g113_2_ticket n)
      (by unfold buyer113 g113_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g113_2 ⟨62247664700243968,12157665459056928801⟩ ⟨62247664700243957,12157665459056928801⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g113_3 n) :=
    cheap (x:=buyer113 n) low (g113_3_ticket n)
      (by unfold buyer113 g113_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g113_3 ⟨62247664700243957,12157665459056928801⟩ ⟨85387743073037,16677181699666569⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g113_4 n) :=
    cheap (x:=buyer113 n) low (g113_4_ticket n)
      (by unfold buyer113 g113_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g113_4 ⟨186742994100731885,36472996377170786403⟩ ⟨85387743073037,16677181699666569⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g113_5 n) :=
    cheap (x:=buyer113 n) low (g113_5_ticket n)
      (by unfold buyer113 g113_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g113_5 ⟨62247664700243972,12157665459056928801⟩ ⟨186742994100731885,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g113_6 n) :=
    cheap (x:=buyer113 n) low (g113_6_ticket n)
      (by unfold buyer113 g113_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g113_6 ⟨62247664700243972,12157665459056928801⟩ ⟨186742994100731897,36472996377170786403⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g113_7 n) :=
    cheap (x:=buyer113 n) low (g113_7_ticket n)
      (by unfold buyer113 g113_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g113_7 ⟨186742994100731897,36472996377170786403⟩ ⟨560228982302195690,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g113_8 n) :=
    cheap (x:=buyer113 n) low (g113_8_ticket n)
      (by unfold buyer113 g113_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g113_8 ⟨560228982302195696,109418989131512359209⟩ ⟨560228982302195690,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g113_9 n) :=
    cheap (x:=buyer113 n) low (g113_9_ticket n)
      (by unfold buyer113 g113_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g113_9 ⟨560228982302195696,109418989131512359209⟩ ⟨20749221566747990,4052555153018976267⟩
    80 80 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g113_10 n) :=
    cheap (x:=buyer113 n) low (g113_10_ticket n)
      (by unfold buyer113 g113_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g113_10 ⟨20749221566747990,4052555153018976267⟩ ⟨136135642699433554087,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g113_11 n) :=
    cheap (x:=buyer113 n) low (g113_11_ticket n)
      (by unfold buyer113 g113_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g113_11 ⟨136135642699433554087,26588814358957503287787⟩ ⟨45378547566477851387,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b113 ⟨45378547566477851387,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b113) ⟨45378547566477851396,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b113 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer114 (n : ℕ) : ℕ := 2428085623507253650+74793671549043867648*n
private def b114 : Form := ⟨2428085623507253650,74793671549043867648⟩
private def g114_0 : Form := ⟨2384213156116008996213298,73442243541588722363400192⟩
private theorem g114_0_ticket (n : ℕ) : Ticket (value g114_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_1 : Form := ⟨610358567965698303081973810,18801214346646712925030449152⟩
private theorem g114_1_ticket (n : ℕ) : Ticket (value g114_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_2 : Form := ⟨406905711977132180690438962,12534142897764475283353632768⟩
private theorem g114_2_ticket (n : ℕ) : Ticket (value g114_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_3 : Form := ⟨34371436195189015585014322,1058762460665838004598734848⟩
private theorem g114_3_ticket (n : ℕ) : Ticket (value g114_3 n) := by
  let r := Row314JointInterior.b124416_44722[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_3) (r:=r) .b124416_44722Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_4 : Form := ⟨361693966201895271720063538,11141460353568422474092118016⟩
private theorem g114_4_ticket (n : ℕ) : Ticket (value g114_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_5 : Form := ⟨15276193864528451363538994,470561093629261335377215488⟩
private theorem g114_5_ticket (n : ℕ) : Ticket (value g114_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_6 : Form := ⟨22605872887618454470293298,696341272098026404630757376⟩
private theorem g114_6_ticket (n : ℕ) : Ticket (value g114_6 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_6) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_7 : Form := ⟨579363796936190154751695154,17846465180606059534306246656⟩
private theorem g114_7_ticket (n : ℕ) : Ticket (value g114_7 n) := by
  let r := Row314JointInterior.b124416_8370[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_7) (r:=r) .b124416_8370Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_8 : Form := ⟨135635237325710726475690802,4178047632588158427784544256⟩
private theorem g114_8_ticket (n : ℕ) : Ticket (value g114_8 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_8) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_9 : Form := ⟨8477202332856920461578802,261127977036759901736534016⟩
private theorem g114_9_ticket (n : ℕ) : Ticket (value g114_9 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_9) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_10 : Form := ⟨76294820995712287562156338,2350151793330839115628806144⟩
private theorem g114_10_ticket (n : ℕ) : Ticket (value g114_10 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_10) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_11 : Form := ⟨1955352814659641869903549234,60231819984545450928283582464⟩
private theorem g114_11_ticket (n : ℕ) : Ticket (value g114_11 n) := by
  let r := Row314JointInterior.b124416_103090[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_11) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_12 : Form := ⟨4526279663563985833414450,139425509223484840111767552⟩
private theorem g114_12_ticket (n : ℕ) : Ticket (value g114_12 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_12) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_13 : Form := ⟨152589641991424575916303666,4700303586661678231257612288⟩
private theorem g114_13_ticket (n : ℕ) : Ticket (value g114_13 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_13) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_14 : Form := ⟨772485062581586915562299698,23795286907474746045741662208⟩
private theorem g114_14_ticket (n : ℕ) : Ticket (value g114_14 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_14) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_15 : Form := ⟨1373306777922821183727542578,42302732279955104081318510592⟩
private theorem g114_15_ticket (n : ℕ) : Ticket (value g114_15 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_15) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_16 : Form := ⟨271270474651421468394653746,8356095265176316855569088512⟩
private theorem g114_16_ticket (n : ℕ) : Ticket (value g114_16 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_16) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:33:10. -/
theorem pay114 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer114 n)) : Q P (buyer114 n) := by
  apply transfer inv low (by constructor <;> unfold buyer114 <;> omega) (by unfold buyer114; omega)
  intro budget
  have paid0 : Q P (value g114_0 n) :=
    cheap (x:=buyer114 n) low (g114_0_ticket n)
      (by unfold buyer114 g114_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g114_0 ⟨95908170591908642618,2954312706550833698643⟩ ⟨3552154466366986769,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g114_1 n) :=
    cheap (x:=buyer114 n) low (g114_1_ticket n)
      (by unfold buyer114 g114_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g114_1 ⟨95908170591908642618,2954312706550833698643⟩ ⟨1184051488788995597,36472996377170786403⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g114_2 n) :=
    cheap (x:=buyer114 n) low (g114_2_ticket n)
      (by unfold buyer114 g114_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g114_2 ⟨1184051488788995597,36472996377170786403⟩ ⟨10656463399100959733,328256967394537077627⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g114_3 n) :=
    cheap (x:=buyer114 n) low (g114_3_ticket n)
      (by unfold buyer114 g114_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g114_3 ⟨31969390197302879201,984770902183611232881⟩ ⟨10656463399100959733,328256967394537077627⟩
    66 66 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g114_4 n) :=
    cheap (x:=buyer114 n) low (g114_4_ticket n)
      (by unfold buyer114 g114_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g114_4 ⟨1184051488788995527,36472996377170786403⟩ ⟨31969390197302879201,984770902183611232881⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g114_5 n) :=
    cheap (x:=buyer114 n) low (g114_5_ticket n)
      (by unfold buyer114 g114_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g114_5 ⟨95908170591908637524,2954312706550833698643⟩ ⟨1184051488788995527,36472996377170786403⟩
    68 68 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g114_6 n) :=
    cheap (x:=buyer114 n) low (g114_6_ticket n)
      (by unfold buyer114 g114_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g114_6 ⟨14617919614678958,450283905890997363⟩ ⟨95908170591908637524,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g114_7 n) :=
    cheap (x:=buyer114 n) low (g114_7_ticket n)
      (by unfold buyer114 g114_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g114_7 ⟨131561276532110614,4052555153018976267⟩ ⟨14617919614678958,450283905890997363⟩
    78 78 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g114_8 n) :=
    cheap (x:=buyer114 n) low (g114_8_ticket n)
      (by unfold buyer114 g114_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g114_8 ⟨131561276532110615,4052555153018976267⟩ ⟨131561276532110614,4052555153018976267⟩
    87 87 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g114_9 n) :=
    cheap (x:=buyer114 n) low (g114_9_ticket n)
      (by unfold buyer114 g114_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g114_9 ⟨131561276532110624,4052555153018976267⟩ ⟨131561276532110615,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g114_10 n) :=
    cheap (x:=buyer114 n) low (g114_10_ticket n)
      (by unfold buyer114 g114_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g114_10 ⟨131561276532110624,4052555153018976267⟩ ⟨287724511775725926605,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g114_11 n) :=
    cheap (x:=buyer114 n) low (g114_11_ticket n)
      (by unfold buyer114 g114_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g114_11 ⟨131561276532110621,4052555153018976267⟩ ⟨287724511775725926605,8862938119652501095929⟩
    75 75 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g114_12 n) :=
    cheap (x:=buyer114 n) low (g114_12_ticket n)
      (by unfold buyer114 g114_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g114_12 ⟨131561276532110621,4052555153018976267⟩ ⟨95908170591908642702,2954312706550833698643⟩
    71 71 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g114_13 n) :=
    cheap (x:=buyer114 n) low (g114_13_ticket n)
      (by unfold buyer114 g114_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g114_13 ⟨95908170591908642708,2954312706550833698643⟩ ⟨95908170591908642702,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid13
  have paid14 : Q P (value g114_14 n) :=
    cheap (x:=buyer114 n) low (g114_14_ticket n)
      (by unfold buyer114 g114_14 value; norm_num <;> omega) budget
  have edge14 := Row314DyadicAnchor.align inv g114_14 ⟨95908170591908642708,2954312706550833698643⟩ ⟨1184051488788995591,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid14
  have paid15 : Q P (value g114_15 n) :=
    cheap (x:=buyer114 n) low (g114_15_ticket n)
      (by unfold buyer114 g114_15 value; norm_num <;> omega) budget
  have edge15 := Row314DyadicAnchor.align inv g114_15 ⟨1184051488788995591,36472996377170786403⟩ ⟨3552154466366986768,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid15
  have paid16 : Q P (value g114_16 n) :=
    cheap (x:=buyer114 n) low (g114_16_ticket n)
      (by unfold buyer114 g114_16 value; norm_num <;> omega) budget
  have edge16 := Row314DyadicAnchor.align inv g114_16 ⟨3552154466366986768,109418989131512359209⟩ ⟨2589520605981533354060,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid16
  have lo := Row314DyadicAnchor.contact inv b114 ⟨2589520605981533354060,79766443076872509863361⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b114) ⟨3552154466366986769,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b114 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm.trans (edge10.trans (edge11.symm.trans (edge12.trans (edge13.symm.trans (edge14.trans (edge15.trans (edge16))))))))))))))))).symm.trans hi.symm)


abbrev buyer115 (n : ℕ) : ℕ := 3596736741461064082+74793671549043867648*n
private def b115 : Form := ⟨3596736741461064082,74793671549043867648⟩
private def g115_0 : Form := ⟨63571467806159989208027698,1321960383748597002541203456⟩
private theorem g115_0_ticket (n : ℕ) : Ticket (value g115_0 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_0) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_1 : Form := ⟨1287322223074739780162756914,26769697770909089301459369984⟩
private theorem g115_1_ticket (n : ℕ) : Ticket (value g115_1 n) := by
  let r := Row314JointInterior.b41472_9394[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_1) (r:=r) .b41472_9394Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_2 : Form := ⟨429107407691579925440831794,8923232590303029767153123328⟩
private theorem g115_2_ticket (n : ℕ) : Ticket (value g115_2 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_3 : Form := ⟨1569665871757036764303922,32640997129594987717066752⟩
private theorem g115_3_ticket (n : ℕ) : Ticket (value g115_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_4 : Form := ⟨17879475320482497081152050,371801357929292906964713472⟩
private theorem g115_4_ticket (n : ℕ) : Ticket (value g115_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_5 : Form := ⟨42380978537439993051610930,881306922499064668360802304⟩
private theorem g115_5_ticket (n : ℕ) : Ticket (value g115_5 n) := by
  let r := Row314JointInterior.b41472_29874[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_5) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_6 : Form := ⟨40228819471085618404458802,836553055340909040670605312⟩
private theorem g115_6_ticket (n : ℕ) : Ticket (value g115_6 n) := by
  let r := Row314JointInterior.b41472_29874[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_6) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_7 : Form := ⟨4469868830120624267161906,92950339482323226741178368⟩
private theorem g115_7_ticket (n : ℕ) : Ticket (value g115_7 n) := by
  let r := Row314JointInterior.b41472_29874[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_7) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_8 : Form := ⟨301375847377351063792030258,6267071448882237641676816384⟩
private theorem g115_8_ticket (n : ℕ) : Ticket (value g115_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_9 : Form := ⟨2234934415060312148160562,46475169741161613370589184⟩
private theorem g115_9_ticket (n : ℕ) : Ticket (value g115_9 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_9) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_10 : Form := ⟨11314355476242830250062386,235280546814630667688607744⟩
private theorem g115_10_ticket (n : ℕ) : Ticket (value g115_10 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_10) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_11 : Form := ⟨2034286969797119684998144306,42302732279955104081318510592⟩
private theorem g115_11_ticket (n : ℕ) : Ticket (value g115_11 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_11) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_12 : Form := ⟨401834463169801419262920754,8356095265176316855569088512⟩
private theorem g115_12_ticket (n : ℕ) : Ticket (value g115_12 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_12) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:49:10. -/
theorem pay115 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer115 n)) : Q P (buyer115 n) := by
  apply transfer inv low (by constructor <;> unfold buyer115 <;> omega) (by unfold buyer115; omega)
  intro budget
  have paid0 : Q P (value g115_0 n) :=
    cheap (x:=buyer115 n) low (g115_0_ticket n)
      (by unfold buyer115 g115_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g115_0 ⟨15785478514640602145,328256967394537077627⟩ ⟨194882450798032123,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g115_1 n) :=
    cheap (x:=buyer115 n) low (g115_1_ticket n)
      (by unfold buyer115 g115_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g115_1 ⟨1753942057182289099,36472996377170786403⟩ ⟨194882450798032123,4052555153018976267⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g115_2 n) :=
    cheap (x:=buyer115 n) low (g115_2_ticket n)
      (by unfold buyer115 g115_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g115_2 ⟨1753942057182289097,36472996377170786403⟩ ⟨1753942057182289099,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g115_3 n) :=
    cheap (x:=buyer115 n) low (g115_3_ticket n)
      (by unfold buyer115 g115_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g115_3 ⟨7217868548075264,150094635296999121⟩ ⟨1753942057182289097,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g115_4 n) :=
    cheap (x:=buyer115 n) low (g115_4_ticket n)
      (by unfold buyer115 g115_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g115_4 ⟨1753942057182289115,36472996377170786403⟩ ⟨7217868548075264,150094635296999121⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g115_5 n) :=
    cheap (x:=buyer115 n) low (g115_5_ticket n)
      (by unfold buyer115 g115_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g115_5 ⟨1753942057182289115,36472996377170786403⟩ ⟨1278623759685888761824,26588814358957503287787⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g115_6 n) :=
    cheap (x:=buyer115 n) low (g115_6_ticket n)
      (by unfold buyer115 g115_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g115_6 ⟨47356435543921805996,984770902183611232881⟩ ⟨1278623759685888761824,26588814358957503287787⟩
    72 72 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g115_7 n) :=
    cheap (x:=buyer115 n) low (g115_7_ticket n)
      (by unfold buyer115 g115_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g115_7 ⟨47356435543921805996,984770902183611232881⟩ ⟨64960816932677375,1350851717672992089⟩
    72 72 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g115_8 n) :=
    cheap (x:=buyer115 n) low (g115_8_ticket n)
      (by unfold buyer115 g115_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g115_8 ⟨5261826171546867370,109418989131512359209⟩ ⟨64960816932677375,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g115_9 n) :=
    cheap (x:=buyer115 n) low (g115_9_ticket n)
      (by unfold buyer115 g115_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g115_9 ⟨5261826171546867370,109418989131512359209⟩ ⟨11507613837172998931487,239299329230617529590083⟩
    71 71 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g115_10 n) :=
    cheap (x:=buyer115 n) low (g115_10_ticket n)
      (by unfold buyer115 g115_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g115_10 ⟨11507613837172998931487,239299329230617529590083⟩ ⟨584647352394096376,12157665459056928801⟩
    67 67 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g115_11 n) :=
    cheap (x:=buyer115 n) low (g115_11_ticket n)
      (by unfold buyer115 g115_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g115_11 ⟨584647352394096376,12157665459056928801⟩ ⟨142069306631765419277,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g115_12 n) :=
    cheap (x:=buyer115 n) low (g115_12_ticket n)
      (by unfold buyer115 g115_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g115_12 ⟨142069306631765419277,2954312706550833698643⟩ ⟨1278623759685888773558,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid12
  have lo := Row314DyadicAnchor.contact inv b115 ⟨1278623759685888773558,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b115) ⟨15785478514640602145,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b115 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10.trans (edge11.trans (edge12))))))))))))).symm.trans hi.symm)


abbrev buyer116 (n : ℕ) : ℕ := 3888899520949516690+74793671549043867648*n
private def b116 : Form := ⟨3888899520949516690,74793671549043867648⟩
private def g116_0 : Form := ⟨3818631975287663729873458,73442243541588722363400192⟩
private theorem g116_0_ticket (n : ℕ) : Ticket (value g116_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_1 : Form := ⟨977569785673641914898974770,18801214346646712925030449152⟩
private theorem g116_1_ticket (n : ℕ) : Ticket (value g116_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_2 : Form := ⟨260979629061066268127076658,5019318332045454244023631872⟩
private theorem g116_2_ticket (n : ℕ) : Ticket (value g116_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_3 : Form := ⟨206206126665533841483122482,3965881151245791007623610368⟩
private theorem g116_3_ticket (n : ℕ) : Ticket (value g116_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_4 : Form := ⟨1237236759993203049268191538,23795286907474746045741662208⟩
private theorem g116_4_ticket (n : ℕ) : Ticket (value g116_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_5 : Form := ⟨2199532017765694310315794738,42302732279955104081318510592⟩
private theorem g116_5_ticket (n : ℕ) : Ticket (value g116_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_6 : Form := ⟨434475460299396406979987506,8356095265176316855569088512⟩
private theorem g116_6_ticket (n : ℕ) : Ticket (value g116_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:53:10. -/
theorem pay116 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer116 n)) : Q P (buyer116 n) := by
  apply transfer inv low (by constructor <;> unfold buyer116 <;> omega) (by unfold buyer116; omega)
  intro budget
  have paid0 : Q P (value g116_0 n) :=
    cheap (x:=buyer116 n) low (g116_0_ticket n)
      (by unfold buyer116 g116_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g116_0 ⟨17067732293525512589,328256967394537077627⟩ ⟨17067732293525512603,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g116_1 n) :=
    cheap (x:=buyer116 n) low (g116_1_ticket n)
      (by unfold buyer116 g116_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g116_1 ⟨17067732293525512589,328256967394537077627⟩ ⟨210712744364512502,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g116_2 n) :=
    cheap (x:=buyer116 n) low (g116_2_ticket n)
      (by unfold buyer116 g116_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g116_2 ⟨460828771925188839986,8862938119652501095929⟩ ⟨210712744364512502,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g116_3 n) :=
    cheap (x:=buyer116 n) low (g116_3_ticket n)
      (by unfold buyer116 g116_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g116_3 ⟨1896414699280612511,36472996377170786403⟩ ⟨460828771925188839986,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g116_4 n) :=
    cheap (x:=buyer116 n) low (g116_4_ticket n)
      (by unfold buyer116 g116_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g116_4 ⟨1896414699280612511,36472996377170786403⟩ ⟨1896414699280612513,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g116_5 n) :=
    cheap (x:=buyer116 n) low (g116_5_ticket n)
      (by unfold buyer116 g116_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g116_5 ⟨1896414699280612513,36472996377170786403⟩ ⟨1382486315775566520701,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g116_6 n) :=
    cheap (x:=buyer116 n) low (g116_6_ticket n)
      (by unfold buyer116 g116_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g116_6 ⟨1382486315775566520701,26588814358957503287787⟩ ⟨12442376841980098686979,239299329230617529590083⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b116 ⟨12442376841980098686979,239299329230617529590083⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b116) ⟨17067732293525512603,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b116 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer117 (n : ℕ) : ℕ := 4108021605565856146+74793671549043867648*n
private def b117 : Form := ⟨4108021605565856146,74793671549043867648⟩
private def g117_0 : Form := ⟨4130605873319333829733552690,75204857386586851700121796608⟩
private theorem g117_0_ticket (n : ℕ) : Ticket (value g117_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g117_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:56:10. -/
theorem pay117 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer117 n)) : Q P (buyer117 n) := by
  apply transfer inv low (by constructor <;> unfold buyer117 <;> omega) (by unfold buyer117; omega)
  intro budget
  have paid0 : Q P (value g117_0 n) :=
    cheap (x:=buyer117 n) low (g117_0_ticket n)
      (by unfold buyer117 g117_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g117_0 ⟨486794410947608277068,8862938119652501095929⟩ ⟨6009807542563065149,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b117 ⟨486794410947608277068,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b117) ⟨6009807542563065149,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b117 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer118 (n : ℕ) : ℕ := 6080120367112911250+74793671549043867648*n
private def b118 : Form := ⟨6080120367112911250,74793671549043867648⟩
private def g118_0 : Form := ⟨5970260204045145830363698,73442243541588722363400192⟩
private theorem g118_0_ticket (n : ℕ) : Ticket (value g118_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g118_1 : Form := ⟨1528386612235557332624476210,18801214346646712925030449152⟩
private theorem g118_1_ticket (n : ℕ) : Ticket (value g118_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g118_2 : Form := ⟨13433085459101577996849970,165245047968574625317650432⟩
private theorem g118_2_ticket (n : ℕ) : Ticket (value g118_2 n) := by
  let donor := Row314JointCheap.book729_87[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g118_2) (g:=donor) (e:=origin)
    .of729_87 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨44481904834845257,547187354725515264⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g118_3 : Form := ⟨2176159844374455635875275058,26769697770909089301459369984⟩
private theorem g118_3_ticket (n : ℕ) : Ticket (value g118_3 n) := by
  let r := Row314JointInterior.b41472_9394[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_3) (r:=r) .b41472_9394Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g118_4 : Form := ⟨559711894129232414187826,6885210332023942721568768⟩
private theorem g118_4_ticket (n : ℕ) : Ticket (value g118_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g118_5 : Form := ⟨84910367346419850850112050,1044511908147039606946136064⟩
private theorem g118_5_ticket (n : ℕ) : Ticket (value g118_5 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_5) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g118_6 : Form := ⟨3438869877530004000198172978,42302732279955104081318510592⟩
private theorem g118_6_ticket (n : ℕ) : Ticket (value g118_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g118_7 : Form := ⟨679282938771358814857988146,8356095265176316855569088512⟩
private theorem g118_7_ticket (n : ℕ) : Ticket (value g118_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:83:10. -/
theorem pay118 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer118 n)) : Q P (buyer118 n) := by
  apply transfer inv low (by constructor <;> unfold buyer118 <;> omega) (by unfold buyer118; omega)
  intro budget
  have paid0 : Q P (value g118_0 n) :=
    cheap (x:=buyer118 n) low (g118_0_ticket n)
      (by unfold buyer118 g118_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g118_0 ⟨8894878545054113680,109418989131512359209⟩ ⟨8894878545054113683,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g118_1 n) :=
    cheap (x:=buyer118 n) low (g118_1_ticket n)
      (by unfold buyer118 g118_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g118_1 ⟨8894878545054113680,109418989131512359209⟩ ⟨329439946113115325,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g118_2 n) :=
    cheap (x:=buyer118 n) low (g118_2_ticket n)
      (by unfold buyer118 g118_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g118_2 ⟨329439946113115325,4052555153018976267⟩ ⟨26684635635162340798,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g118_3 n) :=
    cheap (x:=buyer118 n) low (g118_3_ticket n)
      (by unfold buyer118 g118_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g118_3 ⟨26684635635162340798,328256967394537077627⟩ ⟨12201479485670938,150094635296999121⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g118_4 n) :=
    cheap (x:=buyer118 n) low (g118_4_ticket n)
      (by unfold buyer118 g118_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g118_4 ⟨12201479485670938,150094635296999121⟩ ⟨988319838339345953,12157665459056928801⟩
    73 73 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g118_5 n) :=
    cheap (x:=buyer118 n) low (g118_5_ticket n)
      (by unfold buyer118 g118_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g118_5 ⟨2964959515018037897,36472996377170786403⟩ ⟨988319838339345953,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g118_6 n) :=
    cheap (x:=buyer118 n) low (g118_6_ticket n)
      (by unfold buyer118 g118_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g118_6 ⟨2964959515018037897,36472996377170786403⟩ ⟨240161720716461069427,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g118_7 n) :=
    cheap (x:=buyer118 n) low (g118_7_ticket n)
      (by unfold buyer118 g118_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g118_7 ⟨240161720716461069427,2954312706550833698643⟩ ⟨720485162149383208304,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b118 ⟨720485162149383208304,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b118) ⟨8894878545054113683,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b118 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer119 (n : ℕ) : ℕ := 6445323841473477010+74793671549043867648*n
private def b119 : Form := ⟨6445323841473477010,74793671549043867648⟩
private def g119_0 : Form := ⟨1822713093745361140908072754,21151366139977552040659255296⟩
private theorem g119_0_ticket (n : ℕ) : Ticket (value g119_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_1 : Form := ⟨1920224493822273465326593330,22282920707136844948184236032⟩
private theorem g119_1_ticket (n : ℕ) : Ticket (value g119_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_2 : Form := ⟨4320505111100115296881658674,50136571591057901133414531072⟩
private theorem g119_2_ticket (n : ℕ) : Ticket (value g119_2 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_3 : Form := ⟨3840448987644546930557006386,44565841414273689896368472064⟩
private theorem g119_3_ticket (n : ℕ) : Ticket (value g119_3 n) := by
  let r := Row314JointInterior.b124416_37554[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_3) (r:=r) .b124416_37554Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_4 : Form := ⟨6480757666650172945362358834,75204857386586851700121796608⟩
private theorem g119_4_ticket (n : ℕ) : Ticket (value g119_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:88:10. -/
theorem pay119 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer119 n)) : Q P (buyer119 n) := by
  apply transfer inv low (by constructor <;> unfold buyer119 <;> omega) (by unfold buyer119; omega)
  intro budget
  have paid0 : Q P (value g119_0 n) :=
    cheap (x:=buyer119 n) low (g119_0_ticket n)
      (by unfold buyer119 g119_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g119_0 ⟨84862358576305437368,984770902183611232881⟩ ⟨28287452858768479124,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g119_1 n) :=
    cheap (x:=buyer119 n) low (g119_1_ticket n)
      (by unfold buyer119 g119_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g119_1 ⟨9429150952922826377,109418989131512359209⟩ ⟨84862358576305437368,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g119_2 n) :=
    cheap (x:=buyer119 n) low (g119_2_ticket n)
      (by unfold buyer119 g119_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g119_2 ⟨9429150952922826377,109418989131512359209⟩ ⟨2291283681560246808776,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g119_3 n) :=
    cheap (x:=buyer119 n) low (g119_3_ticket n)
      (by unfold buyer119 g119_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g119_3 ⟨84862358576305437365,984770902183611232881⟩ ⟨2291283681560246808776,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g119_4 n) :=
    cheap (x:=buyer119 n) low (g119_4_ticket n)
      (by unfold buyer119 g119_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g119_4 ⟨763761227186748936314,8862938119652501095929⟩ ⟨84862358576305437365,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b119 ⟨763761227186748936314,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b119) ⟨28287452858768479124,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b119 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths14
