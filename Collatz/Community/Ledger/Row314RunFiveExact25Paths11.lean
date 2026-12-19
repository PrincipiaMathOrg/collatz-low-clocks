import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths11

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


abbrev buyer88 (n : ℕ) : ℕ := 7394852874810947986+37396835774521933824*n
private def b88 : Form := ⟨7394852874810947986,37396835774521933824⟩
private def g88_0 : Form := ⟨7261237141299635090657842,36721121770794361181700096⟩
private theorem g88_0_ticket (n : ℕ) : Ticket (value g88_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_1 : Form := ⟨68847285487878021586341682,348170636049013202315378688⟩
private theorem g88_1_ticket (n : ℕ) : Ticket (value g88_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_2 : Form := ⟨550778283903024172428954418,2785365088392105618523029504⟩
private theorem g88_2_ticket (n : ℕ) : Ticket (value g88_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_3 : Form := ⟨619625569390902194033431090,3133535724441118820838408192⟩
private theorem g88_3_ticket (n : ℕ) : Ticket (value g88_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_4 : Form := ⟨4595001628478675327135794,23237584870580806685294592⟩
private theorem g88_4_ticket (n : ℕ) : Ticket (value g88_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_5 : Form := ⟨23262195744173293843624498,117640273407315333844303872⟩
private theorem g88_5_ticket (n : ℕ) : Ticket (value g88_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_6 : Form := ⟨4182472593388589814127599922,21151366139977552040659255296⟩
private theorem g88_6_ticket (n : ℕ) : Ticket (value g88_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_7 : Form := ⟨826167425854536259584788530,4178047632588158427784544256⟩
private theorem g88_7_ticket (n : ℕ) : Ticket (value g88_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:101:9. -/
theorem pay88 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer88 n)) : Q P (buyer88 n) := by
  apply transfer inv low (by constructor <;> unfold buyer88 <;> omega) (by unfold buyer88; omega)
  intro budget
  have paid0 : Q P (value g88_0 n) :=
    cheap (x:=buyer88 n) low (g88_0_ticket n)
      (by unfold buyer88 g88_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g88_0 ⟨7212172808920986245,36472996377170786403⟩ ⟨194728665840866628698,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g88_1 n) :=
    cheap (x:=buyer88 n) low (g88_1_ticket n)
      (by unfold buyer88 g88_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g88_1 ⟨9893241164500667,50031545098999707⟩ ⟨7212172808920986245,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g88_2 n) :=
    cheap (x:=buyer88 n) low (g88_2_ticket n)
      (by unfold buyer88 g88_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g88_2 ⟨64909555280288876186,328256967394537077627⟩ ⟨9893241164500667,50031545098999707⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g88_3 n) :=
    cheap (x:=buyer88 n) low (g88_3_ticket n)
      (by unfold buyer88 g88_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g88_3 ⟨21636518426762958722,109418989131512359209⟩ ⟨64909555280288876186,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g88_4 n) :=
    cheap (x:=buyer88 n) low (g88_4_ticket n)
      (by unfold buyer88 g88_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g88_4 ⟨21636518426762958722,109418989131512359209⟩ ⟨15773021933110196903990,79766443076872509863361⟩
    70 70 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g88_5 n) :=
    cheap (x:=buyer88 n) low (g88_5_ticket n)
      (by unfold buyer88 g88_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g88_5 ⟨15773021933110196903990,79766443076872509863361⟩ ⟨801352534324554028,4052555153018976267⟩
    66 66 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g88_6 n) :=
    cheap (x:=buyer88 n) low (g88_6_ticket n)
      (by unfold buyer88 g88_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g88_6 ⟨801352534324554028,4052555153018976267⟩ ⟨64909555280288876230,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g88_7 n) :=
    cheap (x:=buyer88 n) low (g88_7_ticket n)
      (by unfold buyer88 g88_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g88_7 ⟨64909555280288876230,328256967394537077627⟩ ⟨5257673977703398974782,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b88 ⟨5257673977703398974782,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b88) ⟨194728665840866628698,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b88 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer89 (n : ℕ) : ℕ := 9293910941485889938+37396835774521933824*n
private def b89 : Form := ⟨9293910941485889938,37396835774521933824⟩
private def g89_0 : Form := ⟨692222604797935786157445682,2785365088392105618523029504⟩
private theorem g89_0_ticket (n : ℕ) : Ticket (value g89_0 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_0) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_1 : Form := ⟨369602255052022842854048818,1487205431717171627858853888⟩
private theorem g89_1_ticket (n : ℕ) : Ticket (value g89_1 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_1) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_2 : Form := ⟨4435227060624274114248585778,17846465180606059534306246656⟩
private theorem g89_2_ticket (n : ℕ) : Ticket (value g89_2 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_2) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_3 : Form := ⟨86527825599741973266419506,348170636049013202315378688⟩
private theorem g89_3_ticket (n : ℕ) : Ticket (value g89_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_4 : Form := ⟨164267668912010152206534706,660980191874298501270601728⟩
private theorem g89_4_ticket (n : ℕ) : Ticket (value g89_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_5 : Form := ⟨2956818040416182743979991346,11897643453737373022870831104⟩
private theorem g89_5_ticket (n : ℕ) : Ticket (value g89_5 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_5) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_6 : Form := ⟨5256565405184324878692327730,21151366139977552040659255296⟩
private theorem g89_6_ticket (n : ℕ) : Ticket (value g89_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_7 : Form := ⟨1038333907196903679745722418,4178047632588158427784544256⟩
private theorem g89_7_ticket (n : ℕ) : Ticket (value g89_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:127:9. -/
theorem pay89 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer89 n)) : Q P (buyer89 n) := by
  apply transfer inv low (by constructor <;> unfold buyer89 <;> omega) (by unfold buyer89; omega)
  intro budget
  have paid0 : Q P (value g89_0 n) :=
    cheap (x:=buyer89 n) low (g89_0_ticket n)
      (by unfold buyer89 g89_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g89_0 ⟨9064317156199190246,36472996377170786403⟩ ⟨81578854405792712164,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g89_1 n) :=
    cheap (x:=buyer89 n) low (g89_1_ticket n)
      (by unfold buyer89 g89_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g89_1 ⟨81578854405792712164,328256967394537077627⟩ ⟨19823661620607629055686,79766443076872509863361⟩
    76 76 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g89_2 n) :=
    cheap (x:=buyer89 n) low (g89_2_ticket n)
      (by unfold buyer89 g89_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g89_2 ⟨3021439052066396747,12157665459056928801⟩ ⟨19823661620607629055686,79766443076872509863361⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g89_3 n) :=
    cheap (x:=buyer89 n) low (g89_3_ticket n)
      (by unfold buyer89 g89_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g89_3 ⟨9064317156199190243,36472996377170786403⟩ ⟨3021439052066396747,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g89_4 n) :=
    cheap (x:=buyer89 n) low (g89_4_ticket n)
      (by unfold buyer89 g89_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g89_4 ⟨9064317156199190243,36472996377170786403⟩ ⟨1007146350688798916,4052555153018976267⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g89_5 n) :=
    cheap (x:=buyer89 n) low (g89_5_ticket n)
      (by unfold buyer89 g89_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g89_5 ⟨1007146350688798916,4052555153018976267⟩ ⟨3021439052066396750,12157665459056928801⟩
    79 79 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g89_6 n) :=
    cheap (x:=buyer89 n) low (g89_6_ticket n)
      (by unfold buyer89 g89_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g89_6 ⟨3021439052066396750,12157665459056928801⟩ ⟨81578854405792712204,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g89_7 n) :=
    cheap (x:=buyer89 n) low (g89_7_ticket n)
      (by unfold buyer89 g89_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g89_7 ⟨81578854405792712204,328256967394537077627⟩ ⟨734209689652134409847,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b89 ⟨734209689652134409847,2954312706550833698643⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b89) ⟨9064317156199190246,36472996377170786403⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b89 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer90 (n : ℕ) : ℕ := 12945945685091547538+37396835774521933824*n
private def b90 : Form := ⟨12945945685091547538,37396835774521933824⟩
private def g90_0 : Form := ⟨12712028654151923078566450,36721121770794361181700096⟩
private theorem g90_0_ticket (n : ℕ) : Ticket (value g90_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_1 : Form := ⟨4881419003194338462225175090,14100910759985034693772836864⟩
private theorem g90_1_ticket (n : ℕ) : Ticket (value g90_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_2 : Form := ⟨723173185658420512918234930,2089023816294079213892272128⟩
private theorem g90_2_ticket (n : ℕ) : Ticket (value g90_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_3 : Form := ⟨361586592829210256459117362,1044511908147039606946136064⟩
private theorem g90_3_ticket (n : ℕ) : Ticket (value g90_3 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:177:9. -/
theorem pay90 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer90 n)) : Q P (buyer90 n) := by
  apply transfer inv low (by constructor <;> unfold buyer90 <;> omega) (by unfold buyer90; omega)
  intro budget
  have paid0 : Q P (value g90_0 n) :=
    cheap (x:=buyer90 n) low (g90_0_ticket n)
      (by unfold buyer90 g90_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g90_0 ⟨340905596633746420994,984770902183611232881⟩ ⟨12626133208657274855,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g90_1 n) :=
    cheap (x:=buyer90 n) low (g90_1_ticket n)
      (by unfold buyer90 g90_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g90_1 ⟨1022716789901239262957,2954312706550833698643⟩ ⟨340905596633746420994,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g90_2 n) :=
    cheap (x:=buyer90 n) low (g90_2_ticket n)
      (by unfold buyer90 g90_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g90_2 ⟨1022716789901239262957,2954312706550833698643⟩ ⟨82840059982000380298781,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g90_3 n) :=
    cheap (x:=buyer90 n) low (g90_3_ticket n)
      (by unfold buyer90 g90_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g90_3 ⟨9204451109111153369062,26588814358957503287787⟩ ⟨82840059982000380298781,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b90 ⟨9204451109111153369062,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b90) ⟨12626133208657274855,36472996377170786403⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b90 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer91 (n : ℕ) : ℕ := 13457230549196339602+37396835774521933824*n
private def b91 : Form := ⟨13457230549196339602,37396835774521933824⟩
private def g91_0 : Form := ⟨13214075240862002235347506,36721121770794361181700096⟩
private theorem g91_0_ticket (n : ℕ) : Ticket (value g91_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g91_1 : Form := ⟨3382803261660672572300331058,9400607173323356462515224576⟩
private theorem g91_1_ticket (n : ℕ) : Ticket (value g91_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g91_2 : Form := ⟨4281360378039288725041783090,11897643453737373022870831104⟩
private theorem g91_2_ticket (n : ℕ) : Ticket (value g91_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g91_3 : Form := ⟨187933514536704031829657650,522255954073519803473068032⟩
private theorem g91_3_ticket (n : ℕ) : Ticket (value g91_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:184:9. -/
theorem pay91 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer91 n)) : Q P (buyer91 n) := by
  apply transfer inv low (by constructor <;> unfold buyer91 <;> omega) (by unfold buyer91; omega)
  intro budget
  have paid0 : Q P (value g91_0 n) :=
    cheap (x:=buyer91 n) low (g91_0_ticket n)
      (by unfold buyer91 g91_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g91_0 ⟨486103239111163211,1350851717672992089⟩ ⟨118123087104012660301,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g91_1 n) :=
    cheap (x:=buyer91 n) low (g91_1_ticket n)
      (by unfold buyer91 g91_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g91_1 ⟨486103239111163211,1350851717672992089⟩ ⟨1458309717333489635,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g91_2 n) :=
    cheap (x:=buyer91 n) low (g91_2_ticket n)
      (by unfold buyer91 g91_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g91_2 ⟨118123087104012660293,328256967394537077627⟩ ⟨1458309717333489635,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g91_3 n) :=
    cheap (x:=buyer91 n) low (g91_3_ticket n)
      (by unfold buyer91 g91_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g91_3 ⟨118123087104012660293,328256967394537077627⟩ ⟨354369261312037980902,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b91 ⟨354369261312037980902,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b91) ⟨118123087104012660301,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b91 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer92 (n : ℕ) : ℕ := 14114596803045357970+37396835774521933824*n
private def b92 : Form := ⟨14114596803045357970,37396835774521933824⟩
private def g92_0 : Form := ⟨9461462159011325862319672114,25068285795528950566707265536⟩
private theorem g92_0_ticket (n : ℕ) : Ticket (value g92_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_1 : Form := ⟨4730731079505662931159835954,12534142897764475283353632768⟩
private theorem g92_1_ticket (n : ℕ) : Ticket (value g92_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_2 : Form := ⟨7983108696665806196433559858,21151366139977552040659255296⟩
private theorem g92_2_ticket (n : ℕ) : Ticket (value g92_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_3 : Form := ⟨1576910359835220977077323826,4178047632588158427784544256⟩
private theorem g92_3_ticket (n : ℕ) : Ticket (value g92_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:193:9. -/
theorem pay92 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer92 n)) : Q P (buyer92 n) := by
  apply transfer inv low (by constructor <;> unfold buyer92 <;> omega) (by unfold buyer92; omega)
  intro budget
  have paid0 : Q P (value g92_0 n) :=
    cheap (x:=buyer92 n) low (g92_0_ticket n)
      (by unfold buyer92 g92_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g92_0 ⟨13765914345443861930,36472996377170786403⟩ ⟨270954492061371534355310,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g92_1 n) :=
    cheap (x:=buyer92 n) low (g92_1_ticket n)
      (by unfold buyer92 g92_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g92_1 ⟨270954492061371534355310,717897987691852588770249⟩ ⟨4588638115147953977,12157665459056928801⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g92_2 n) :=
    cheap (x:=buyer92 n) low (g92_2_ticket n)
      (by unfold buyer92 g92_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g92_2 ⟨4588638115147953977,12157665459056928801⟩ ⟨371679687326984272100,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g92_3 n) :=
    cheap (x:=buyer92 n) low (g92_3_ticket n)
      (by unfold buyer92 g92_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g92_3 ⟨371679687326984272100,984770902183611232881⟩ ⟨10035351557828575346807,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b92 ⟨10035351557828575346807,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b92) ⟨13765914345443861930,36472996377170786403⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b92 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer93 (n : ℕ) : ℕ := 14260678192789584274+37396835774521933824*n
private def b93 : Form := ⟨14260678192789584274,37396835774521933824⟩
private def g93_0 : Form := ⟨14003005591406412338860594,36721121770794361181700096⟩
private theorem g93_0_ticket (n : ℕ) : Ticket (value g93_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_1 : Form := ⟨3186461716800036940954091314,8356095265176316855569088512⟩
private theorem g93_1_ticket (n : ℕ) : Ticket (value g93_1 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_1) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_2 : Form := ⟨1344288536775015584465007154,3525227689996258673443209216⟩
private theorem g93_2_ticket (n : ℕ) : Ticket (value g93_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_3 : Form := ⟨6372923433600073881890474290,16712190530352633711138177024⟩
private theorem g93_3_ticket (n : ℕ) : Ticket (value g93_3 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_3) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_4 : Form := ⟨1194923143800013852546732594,3133535724441118820838408192⟩
private theorem g93_4_ticket (n : ℕ) : Ticket (value g93_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_5 : Form := ⟨567121726451959699531253554,1487205431717171627858853888⟩
private theorem g93_5_ticket (n : ℕ) : Ticket (value g93_5 n) := by
  let r := Row314JointInterior.b41472_19684[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_5) (r:=r) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_6 : Form := ⟨8065731220650093509092385074,21151366139977552040659255296⟩
private theorem g93_6_ticket (n : ℕ) : Ticket (value g93_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_7 : Form := ⟨1593230858400018470935857202,4178047632588158427784544256⟩
private theorem g93_7_ticket (n : ℕ) : Ticket (value g93_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:195:9. -/
theorem pay93 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer93 n)) : Q P (buyer93 n) := by
  apply transfer inv low (by constructor <;> unfold buyer93 <;> omega) (by unfold buyer93; omega)
  intro budget
  have paid0 : Q P (value g93_0 n) :=
    cheap (x:=buyer93 n) low (g93_0_ticket n)
      (by unfold buyer93 g93_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g93_0 ⟨4636128995847395104,12157665459056928801⟩ ⟨41725160962626555944,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g93_1 n) :=
    cheap (x:=buyer93 n) low (g93_1_ticket n)
      (by unfold buyer93 g93_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g93_1 ⟨4636128995847395104,12157665459056928801⟩ ⟨821276343227378500366442,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g93_2 n) :=
    cheap (x:=buyer93 n) low (g93_2_ticket n)
      (by unfold buyer93 g93_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g93_2 ⟨821276343227378500366442,2153693963075557766310747⟩ ⟨125175482887879667791,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g93_3 n) :=
    cheap (x:=buyer93 n) low (g93_3_ticket n)
      (by unfold buyer93 g93_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g93_3 ⟨515125443983043901,1350851717672992089⟩ ⟨125175482887879667791,328256967394537077627⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g93_4 n) :=
    cheap (x:=buyer93 n) low (g93_4_ticket n)
      (by unfold buyer93 g93_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g93_4 ⟨41725160962626555920,109418989131512359209⟩ ⟨515125443983043901,1350851717672992089⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g93_5 n) :=
    cheap (x:=buyer93 n) low (g93_5_ticket n)
      (by unfold buyer93 g93_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g93_5 ⟨1545376331949131702,4052555153018976267⟩ ⟨41725160962626555920,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g93_6 n) :=
    cheap (x:=buyer93 n) low (g93_6_ticket n)
      (by unfold buyer93 g93_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g93_6 ⟨1545376331949131702,4052555153018976267⟩ ⟨1126579345990917010433,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g93_7 n) :=
    cheap (x:=buyer93 n) low (g93_7_ticket n)
      (by unfold buyer93 g93_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g93_7 ⟨1126579345990917010433,2954312706550833698643⟩ ⟨3379738037972751031342,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b93 ⟨3379738037972751031342,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b93) ⟨41725160962626555944,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b93 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer94 (n : ℕ) : ℕ := 15429329310743394706+37396835774521933824*n
private def b94 : Form := ⟨15429329310743394706,37396835774521933824⟩
private def g94_0 : Form := ⟨10342769081510390530680474418,25068285795528950566707265536⟩
private theorem g94_0_ticket (n : ℕ) : Ticket (value g94_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_1 : Form := ⟨5171384540755195265340237106,12534142897764475283353632768⟩
private theorem g94_1_ticket (n : ℕ) : Ticket (value g94_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_2 : Form := ⟨4908775169544970505544737074,11897643453737373022870831104⟩
private theorem g94_2_ticket (n : ℕ) : Ticket (value g94_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_3 : Form := ⟨8726711412524392010362986802,21151366139977552040659255296⟩
private theorem g94_3_ticket (n : ℕ) : Ticket (value g94_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_4 : Form := ⟨1723794846918398421804124210,4178047632588158427784544256⟩
private theorem g94_4_ticket (n : ℕ) : Ticket (value g94_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:211:9. -/
theorem pay94 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer94 n)) : Q P (buyer94 n) := by
  apply transfer inv low (by constructor <;> unfold buyer94 <;> omega) (by unfold buyer94; omega)
  intro budget
  have paid0 : Q P (value g94_0 n) :=
    cheap (x:=buyer94 n) low (g94_0_ticket n)
      (by unfold buyer94 g94_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g94_0 ⟨135433513118958951505,328256967394537077627⟩ ⟨10970114562635675071454,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g94_1 n) :=
    cheap (x:=buyer94 n) low (g94_1_ticket n)
      (by unfold buyer94 g94_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g94_1 ⟨10970114562635675071454,26588814358957503287787⟩ ⟨15048168124328772389,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g94_2 n) :=
    cheap (x:=buyer94 n) low (g94_2_ticket n)
      (by unfold buyer94 g94_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g94_2 ⟨15048168124328772389,36472996377170786403⟩ ⟨5016056041442924131,12157665459056928801⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g94_3 n) :=
    cheap (x:=buyer94 n) low (g94_3_ticket n)
      (by unfold buyer94 g94_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g94_3 ⟨5016056041442924131,12157665459056928801⟩ ⟨406300539356876854505,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g94_4 n) :=
    cheap (x:=buyer94 n) low (g94_4_ticket n)
      (by unfold buyer94 g94_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g94_4 ⟨406300539356876854505,984770902183611232881⟩ ⟨10970114562635675071769,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b94 ⟨10970114562635675071769,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b94) ⟨135433513118958951505,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b94 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer95 (n : ℕ) : ℕ := 18789201274860599698+37396835774521933824*n
private def b95 : Form := ⟨18789201274860599698,37396835774521933824⟩
private def g95_0 : Form := ⟨885585788680250016633940786,1762613844998129336721604608⟩
private theorem g95_0_ticket (n : ℕ) : Ticket (value g95_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g95_1 : Form := ⟨8396665255634963120348612914,16712190530352633711138177024⟩
private theorem g95_1_ticket (n : ℕ) : Ticket (value g95_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g95_2 : Form := ⟨1771171577360500033202270770,3525227689996258673443209216⟩
private theorem g95_2_ticket (n : ℕ) : Ticket (value g95_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g95_3 : Form := ⟨4198332627817481560183160626,8356095265176316855569088512⟩
private theorem g95_3_ticket (n : ℕ) : Ticket (value g95_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g95_4 : Form := ⟨262395789238592597550057778,522255954073519803473068032⟩
private theorem g95_4_ticket (n : ℕ) : Ticket (value g95_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:257:9. -/
theorem pay95 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer95 n)) : Q P (buyer95 n) := by
  apply transfer inv low (by constructor <;> unfold buyer95 <;> omega) (by unfold buyer95; omega)
  intro budget
  have paid0 : Q P (value g95_0 n) :=
    cheap (x:=buyer95 n) low (g95_0_ticket n)
      (by unfold buyer95 g95_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g95_0 ⟨18325038892590210227,36472996377170786403⟩ ⟨54975116677770630692,109418989131512359209⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g95_1 n) :=
    cheap (x:=buyer95 n) low (g95_1_ticket n)
      (by unfold buyer95 g95_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g95_1 ⟨18325038892590210227,36472996377170786403⟩ ⟨54975116677770630679,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g95_2 n) :=
    cheap (x:=buyer95 n) low (g95_2_ticket n)
      (by unfold buyer95 g95_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g95_2 ⟨360691740522853107876878,717897987691852588770249⟩ ⟨54975116677770630679,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g95_3 n) :=
    cheap (x:=buyer95 n) low (g95_3_ticket n)
      (by unfold buyer95 g95_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g95_3 ⟨54975116677770630686,109418989131512359209⟩ ⟨360691740522853107876878,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g95_4 n) :=
    cheap (x:=buyer95 n) low (g95_4_ticket n)
      (by unfold buyer95 g95_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g95_4 ⟨494776050099935676214,984770902183611232881⟩ ⟨54975116677770630686,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b95 ⟨494776050099935676214,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b95) ⟨54975116677770630692,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b95 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths11
