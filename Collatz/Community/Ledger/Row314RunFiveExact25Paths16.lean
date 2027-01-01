import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths16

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


abbrev buyer128 (n : ℕ) : ℕ := 22295154628722030994+74793671549043867648*n
private def b128 : Form := ⟨22295154628722030994,74793671549043867648⟩
private def g128_0 : Form := ⟨6304985019892947852649340722,21151366139977552040659255296⟩
private theorem g128_0_ticket (n : ℕ) : Ticket (value g128_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_1 : Form := ⟨5604431128793731424607572530,18801214346646712925030449152⟩
private theorem g128_1_ticket (n : ℕ) : Ticket (value g128_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_2 : Form := ⟨15959493331604024252110246450,53539395541818178602918739968⟩
private theorem g128_2_ticket (n : ℕ) : Ticket (value g128_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_3 : Form := ⟨2490858279463880633155192882,8356095265176316855569088512⟩
private theorem g128_3_ticket (n : ℕ) : Ticket (value g128_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:305:10. -/
theorem pay128 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer128 n)) : Q P (buyer128 n) := by
  apply transfer inv low (by constructor <;> unfold buyer128 <;> omega) (by unfold buyer128; omega)
  intro budget
  have paid0 : Q P (value g128_0 n) :=
    cheap (x:=buyer128 n) low (g128_0_ticket n)
      (by unfold buyer128 g128_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g128_0 ⟨2641942449808421531822,8862938119652501095929⟩ ⟨293549161089824614655,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g128_1 n) :=
    cheap (x:=buyer128 n) low (g128_1_ticket n)
      (by unfold buyer128 g128_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g128_1 ⟨880647483269473843940,2954312706550833698643⟩ ⟨2641942449808421531822,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g128_2 n) :=
    cheap (x:=buyer128 n) low (g128_2_ticket n)
      (by unfold buyer128 g128_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g128_2 ⟨880647483269473843940,2954312706550833698643⟩ ⟨2641942449808421531813,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g128_3 n) :=
    cheap (x:=buyer128 n) low (g128_3_ticket n)
      (by unfold buyer128 g128_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g128_3 ⟨2641942449808421531813,8862938119652501095929⟩ ⟨23777482048275793786514,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b128 ⟨23777482048275793786514,79766443076872509863361⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b128) ⟨293549161089824614655,984770902183611232881⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b128 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer129 (n : ℕ) : ℕ := 22587317408210483602+74793671549043867648*n
private def b129 : Form := ⟨22587317408210483602,74793671549043867648⟩
private def g129_0 : Form := ⟨22179192860684844320723506,73442243541588722363400192⟩
private theorem g129_0_ticket (n : ℕ) : Ticket (value g129_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_1 : Form := ⟨5677873372335320146156587058,18801214346646712925030449152⟩
private theorem g129_1_ticket (n : ℕ) : Ticket (value g129_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_2 : Form := ⟨20187994212747804960648803890,66848762121410534844552708096⟩
private theorem g129_2_ticket (n : ℕ) : Ticket (value g129_2 n) := by
  let r := Row314JointInterior.b41472_23218[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_2) (r:=r) .b41472_23218Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_3 : Form := ⟨5115856090744450672193511730,16940199370653408073579757568⟩
private theorem g129_3_ticket (n : ℕ) : Ticket (value g129_3 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_4 : Form := ⟨12126473696579438630389680946,40154546656363633952189054976⟩
private theorem g129_4_ticket (n : ℕ) : Ticket (value g129_4 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_4) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_5 : Form := ⟨14035270482152128043036722,46475169741161613370589184⟩
private theorem g129_5_ticket (n : ℕ) : Ticket (value g129_5 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_6 : Form := ⟨71053556815895148217872946,235280546814630667688607744⟩
private theorem g129_6_ticket (n : ℕ) : Ticket (value g129_6 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_6) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_7 : Form := ⟨12775215087754470330645422386,42302732279955104081318510592⟩
private theorem g129_7_ticket (n : ℕ) : Ticket (value g129_7 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_7) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_8 : Form := ⟨2523499276593475620872259634,8356095265176316855569088512⟩
private theorem g129_8_ticket (n : ℕ) : Ticket (value g129_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:309:10. -/
theorem pay129 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer129 n)) : Q P (buyer129 n) := by
  apply transfer inv low (by constructor <;> unfold buyer129 <;> omega) (by unfold buyer129; omega)
  intro budget
  have paid0 : Q P (value g129_0 n) :=
    cheap (x:=buyer129 n) low (g129_0_ticket n)
      (by unfold buyer129 g129_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g129_0 ⟨297395922426479345987,984770902183611232881⟩ ⟨99131974142159782010,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g129_1 n) :=
    cheap (x:=buyer129 n) low (g129_1_ticket n)
      (by unfold buyer129 g129_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g129_1 ⟨297395922426479345987,984770902183611232881⟩ ⟨11014663793573309120,36472996377170786403⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g129_2 n) :=
    cheap (x:=buyer129 n) low (g129_2_ticket n)
      (by unfold buyer129 g129_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g129_2 ⟨8029689905514942340127,26588814358957503287787⟩ ⟨11014663793573309120,36472996377170786403⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g129_3 n) :=
    cheap (x:=buyer129 n) low (g129_3_ticket n)
      (by unfold buyer129 g129_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g129_3 ⟨99131974142159781977,328256967394537077627⟩ ⟨8029689905514942340127,26588814358957503287787⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g129_4 n) :=
    cheap (x:=buyer129 n) low (g129_4_ticket n)
      (by unfold buyer129 g129_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g129_4 ⟨33043991380719927326,109418989131512359209⟩ ⟨99131974142159781977,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g129_5 n) :=
    cheap (x:=buyer129 n) low (g129_5_ticket n)
      (by unfold buyer129 g129_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g129_5 ⟨33043991380719927326,109418989131512359209⟩ ⟨2676563301838314113110,8862938119652501095929⟩
    71 71 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g129_6 n) :=
    cheap (x:=buyer129 n) low (g129_6_ticket n)
      (by unfold buyer129 g129_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g129_6 ⟨2676563301838314113110,8862938119652501095929⟩ ⟨11014663793573309114,36472996377170786403⟩
    67 67 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g129_7 n) :=
    cheap (x:=buyer129 n) low (g129_7_ticket n)
      (by unfold buyer129 g129_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g129_7 ⟨11014663793573309114,36472996377170786403⟩ ⟨72267209149634481083831,239299329230617529590083⟩
    84 84 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g129_8 n) :=
    cheap (x:=buyer129 n) low (g129_8_ticket n)
      (by unfold buyer129 g129_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g129_8 ⟨72267209149634481083831,239299329230617529590083⟩ ⟨72267209149634481084500,239299329230617529590083⟩
    88 88 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b129 ⟨72267209149634481084500,239299329230617529590083⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b129) ⟨99131974142159782010,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b129 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.trans (edge8))))))))).symm.trans hi.symm)


abbrev buyer130 (n : ℕ) : ℕ := 24632456864629651858+74793671549043867648*n
private def b130 : Form := ⟨24632456864629651858,74793671549043867648⟩
private def g130_0 : Form := ⟨1031994846187740200534411314,3133535724441118820838408192⟩
private theorem g130_0_ticket (n : ℕ) : Ticket (value g130_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_1 : Form := ⟨8816299721142921166307758642,26769697770909089301459369984⟩
private theorem g130_1_ticket (n : ℕ) : Ticket (value g130_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_2 : Form := ⟨12383938154252882406506941234,37602428693293425850060898304⟩
private theorem g130_2_ticket (n : ℕ) : Ticket (value g130_2 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_3 : Form := ⟨11007945026002562139131360050,33424381060705267422276354048⟩
private theorem g130_3_ticket (n : ℕ) : Ticket (value g130_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_4 : Form := ⟨7836710863238152147891855666,23795286907474746045741662208⟩
private theorem g130_4_ticket (n : ℕ) : Ticket (value g130_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_5 : Form := ⟨13931930423534492707868975410,42302732279955104081318510592⟩
private theorem g130_5_ticket (n : ℕ) : Ticket (value g130_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_6 : Form := ⟨2751986256500640534891726898,8356095265176316855569088512⟩
private theorem g130_6_ticket (n : ℕ) : Ticket (value g130_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:337:10. -/
theorem pay130 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer130 n)) : Q P (buyer130 n) := by
  apply transfer inv low (by constructor <;> unfold buyer130 <;> omega) (by unfold buyer130; omega)
  intro budget
  have paid0 : Q P (value g130_0 n) :=
    cheap (x:=buyer130 n) low (g130_0_ticket n)
      (by unfold buyer130 g130_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g130_0 ⟨108107750594354155220,328256967394537077627⟩ ⟨4003990762753857601,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g130_1 n) :=
    cheap (x:=buyer130 n) low (g130_1_ticket n)
      (by unfold buyer130 g130_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g130_1 ⟨8756727798142686572819,26588814358957503287787⟩ ⟨108107750594354155220,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g130_2 n) :=
    cheap (x:=buyer130 n) low (g130_2_ticket n)
      (by unfold buyer130 g130_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g130_2 ⟨8756727798142686572840,26588814358957503287787⟩ ⟨8756727798142686572819,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g130_3 n) :=
    cheap (x:=buyer130 n) low (g130_3_ticket n)
      (by unfold buyer130 g130_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g130_3 ⟨36035916864784718407,109418989131512359209⟩ ⟨8756727798142686572840,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g130_4 n) :=
    cheap (x:=buyer130 n) low (g130_4_ticket n)
      (by unfold buyer130 g130_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g130_4 ⟨36035916864784718407,109418989131512359209⟩ ⟨36035916864784718410,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g130_5 n) :=
    cheap (x:=buyer130 n) low (g130_5_ticket n)
      (by unfold buyer130 g130_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g130_5 ⟨36035916864784718410,109418989131512359209⟩ ⟨324323251783062465674,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g130_6 n) :=
    cheap (x:=buyer130 n) low (g130_6_ticket n)
      (by unfold buyer130 g130_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g130_6 ⟨324323251783062465674,984770902183611232881⟩ ⟨2918909266047562191083,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b130 ⟨2918909266047562191083,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b130) ⟨4003990762753857601,12157665459056928801⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b130 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer131 (n : ℕ) : ℕ := 24705497559501765010+74793671549043867648*n
private def b131 : Form := ⟨24705497559501765010,74793671549043867648⟩
private def g131_0 : Form := ⟨24259100148483743684530738,73442243541588722363400192⟩
private theorem g131_0_ticket (n : ℕ) : Ticket (value g131_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g131_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g131_1 : Form := ⟨6631831503091743429909270322,20077273328181816976094527488⟩
private theorem g131_1_ticket (n : ℕ) : Ticket (value g131_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g131_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g131_2 : Form := ⟨14720781364176209501347418674,44565841414273689896368472064⟩
private theorem g131_2_ticket (n : ℕ) : Ticket (value g131_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g131_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:338:10. -/
theorem pay131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer131 n)) : Q P (buyer131 n) := by
  apply transfer inv low (by constructor <;> unfold buyer131 <;> omega) (by unfold buyer131; omega)
  intro budget
  have paid0 : Q P (value g131_0 n) :=
    cheap (x:=buyer131 n) low (g131_0_ticket n)
      (by unfold buyer131 g131_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g131_0 ⟨12047590448786153648,36472996377170786403⟩ ⟨975854826351678445568,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g131_1 n) :=
    cheap (x:=buyer131 n) low (g131_1_ticket n)
      (by unfold buyer131 g131_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g131_1 ⟨237132722803457862241919,717897987691852588770249⟩ ⟨12047590448786153648,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g131_2 n) :=
    cheap (x:=buyer131 n) low (g131_2_ticket n)
      (by unfold buyer131 g131_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g131_2 ⟨8782693437165106010053,26588814358957503287787⟩ ⟨237132722803457862241919,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b131 ⟨8782693437165106010053,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b131) ⟨975854826351678445568,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b131 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer132 (n : ℕ) : ℕ := 25143741728734443922+74793671549043867648*n
private def b132 : Form := ⟨25143741728734443922,74793671549043867648⟩
private def g132_0 : Form := ⟨24689425794235240104628786,73442243541588722363400192⟩
private theorem g132_0_ticket (n : ℕ) : Ticket (value g132_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g132_1 : Form := ⟨234092333456452646903992114,696341272098026404630757376⟩
private theorem g132_1_ticket (n : ℕ) : Ticket (value g132_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g132_2 : Form := ⟨1404554000738715881512003378,4178047632588158427784544256⟩
private theorem g132_2_ticket (n : ℕ) : Ticket (value g132_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g132_3 : Form := ⟨3555277314369874575077258290,10575683069988776020329627648⟩
private theorem g132_3_ticket (n : ℕ) : Ticket (value g132_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g132_4 : Form := ⟨702277000369357940756001586,2089023816294079213892272128⟩
private theorem g132_4_ticket (n : ℕ) : Ticket (value g132_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:344:10. -/
theorem pay132 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer132 n)) : Q P (buyer132 n) := by
  apply transfer inv low (by constructor <;> unfold buyer132 <;> omega) (by unfold buyer132; omega)
  intro budget
  have paid0 : Q P (value g132_0 n) :=
    cheap (x:=buyer132 n) low (g132_0_ticket n)
      (by unfold buyer132 g132_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g132_0 ⟨4087099803977879575,12157665459056928801⟩ ⟨36783898235800916177,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g132_1 n) :=
    cheap (x:=buyer132 n) low (g132_1_ticket n)
      (by unfold buyer132 g132_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g132_1 ⟨4087099803977879575,12157665459056928801⟩ ⟨12261299411933638724,36472996377170786403⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g132_2 n) :=
    cheap (x:=buyer132 n) low (g132_2_ticket n)
      (by unfold buyer132 g132_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g132_2 ⟨12261299411933638724,36472996377170786403⟩ ⟨724017468975269432998709,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g132_3 n) :=
    cheap (x:=buyer132 n) low (g132_3_ticket n)
      (by unfold buyer132 g132_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g132_3 ⟨724017468975269432998709,2153693963075557766310747⟩ ⟨241339156325089810999571,717897987691852588770249⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g132_4 n) :=
    cheap (x:=buyer132 n) low (g132_4_ticket n)
      (by unfold buyer132 g132_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g132_4 ⟨2979495757099874210296,8862938119652501095929⟩ ⟨241339156325089810999571,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b132 ⟨2979495757099874210296,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b132) ⟨36783898235800916177,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b132 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer133 (n : ℕ) : ℕ := 28795776472340101522+74793671549043867648*n
private def b133 : Form := ⟨28795776472340101522,74793671549043867648⟩
private def g133_0 : Form := ⟨28275472842164376938779186,73442243541588722363400192⟩
private theorem g133_0_ticket (n : ℕ) : Ticket (value g133_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_1 : Form := ⟨7238521047594080496378841138,18801214346646712925030449152⟩
private theorem g133_1_ticket (n : ℕ) : Ticket (value g133_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_2 : Form := ⟨9161253200861258128953647410,23795286907474746045741662208⟩
private theorem g133_2_ticket (n : ℕ) : Ticket (value g133_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_3 : Form := ⟨12868481862389476439004164914,33424381060705267422276354048⟩
private theorem g133_3_ticket (n : ℕ) : Ticket (value g133_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_4 : Form := ⟨402140058199671138722908210,1044511908147039606946136064⟩
private theorem g133_4_ticket (n : ℕ) : Ticket (value g133_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:394:10. -/
theorem pay133 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer133 n)) : Q P (buyer133 n) := by
  apply transfer inv low (by constructor <;> unfold buyer133 <;> omega) (by unfold buyer133; omega)
  intro budget
  have paid0 : Q P (value g133_0 n) :=
    cheap (x:=buyer133 n) low (g133_0_ticket n)
      (by unfold buyer133 g133_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g133_0 ⟨1560245270906964559,4052555153018976267⟩ ⟨42126622314488043091,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g133_1 n) :=
    cheap (x:=buyer133 n) low (g133_1_ticket n)
      (by unfold buyer133 g133_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g133_1 ⟨1560245270906964559,4052555153018976267⟩ ⟨520081756968988187,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g133_2 n) :=
    cheap (x:=buyer133 n) low (g133_2_ticket n)
      (by unfold buyer133 g133_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g133_2 ⟨379139600830392387805,984770902183611232881⟩ ⟨520081756968988187,1350851717672992089⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g133_3 n) :=
    cheap (x:=buyer133 n) low (g133_3_ticket n)
      (by unfold buyer133 g133_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g133_3 ⟨379139600830392387805,984770902183611232881⟩ ⟨126379866943464129269,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g133_4 n) :=
    cheap (x:=buyer133 n) low (g133_4_ticket n)
      (by unfold buyer133 g133_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g133_4 ⟨126379866943464129269,328256967394537077627⟩ ⟨3412256407473531490370,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b133 ⟨3412256407473531490370,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b133) ⟨42126622314488043091,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b133 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer134 (n : ℕ) : ℕ := 33251258859539003794+74793671549043867648*n
private def b134 : Form := ⟨33251258859539003794,74793671549043867648⟩
private def g134_0 : Form := ⟨32650450240637923876442674,73442243541588722363400192⟩
private theorem g134_0_ticket (n : ℕ) : Ticket (value g134_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_1 : Form := ⟨8358515261603308512420694066,18801214346646712925030449152⟩
private theorem g134_1_ticket (n : ℕ) : Ticket (value g134_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_2 : Form := ⟨5572343507735538986916252466,12534142897764475283353632768⟩
private theorem g134_2_ticket (n : ℕ) : Ticket (value g134_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_3 : Form := ⟨470697372133649599511446066,1058762460665838004598734848⟩
private theorem g134_3_ticket (n : ℕ) : Ticket (value g134_3 n) := by
  let r := Row314JointInterior.b124416_44722[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_3) (r:=r) .b124416_44722Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_4 : Form := ⟨4953194229098256877254119986,11141460353568422474092118016⟩
private theorem g134_4_ticket (n : ℕ) : Ticket (value g134_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_5 : Form := ⟨29022622436122598470569778,65281994259189975434133504⟩
private theorem g134_5_ticket (n : ℕ) : Ticket (value g134_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_6 : Form := ⟨154787319659320526126548018,348170636049013202315378688⟩
private theorem g134_6_ticket (n : ℕ) : Ticket (value g134_6 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_6) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_7 : Form := ⟨5572343507735538940555726642,12534142897764475283353632768⟩
private theorem g134_7_ticket (n : ℕ) : Ticket (value g134_7 n) := by
  let r := Row314JointInterior.b13824_11442[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_7) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_8 : Form := ⟨116090489744490394383323698,261127977036759901736534016⟩
private theorem g134_8_ticket (n : ℕ) : Ticket (value g134_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_9 : Form := ⟨1393085876933884732641522226,3133535724441118820838408192⟩
private theorem g134_9_ticket (n : ℕ) : Ticket (value g134_9 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_9) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_10 : Form := ⟨2350832417325930478496944690,5287841534994388010164813824⟩
private theorem g134_10_ticket (n : ℕ) : Ticket (value g134_10 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_10) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_11 : Form := ⟨309574639318641050666177074,696341272098026404630757376⟩
private theorem g134_11_ticket (n : ℕ) : Ticket (value g134_11 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_11) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_12 : Form := ⟨7429791343647385216884298546,16712190530352633711138177024⟩
private theorem g134_12_ticket (n : ℕ) : Ticket (value g134_12 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_12) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_13 : Form := ⟨522407203850206772859594034,1175075896665419557814403072⟩
private theorem g134_13_ticket (n : ℕ) : Ticket (value g134_13 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_13) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_14 : Form := ⟨174135734616735590087012914,391691965555139852604801024⟩
private theorem g134_14_ticket (n : ℕ) : Ticket (value g134_14 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_14) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_15 : Form := ⟨14511311218061299173917746,32640997129594987717066752⟩
private theorem g134_15_ticket (n : ℕ) : Ticket (value g134_15 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_15) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_16 : Form := ⟨18806659338607444154739663154,42302732279955104081318510592⟩
private theorem g134_16_ticket (n : ℕ) : Ticket (value g134_16 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_16) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_17 : Form := ⟨3714895671823692672545196082,8356095265176316855569088512⟩
private theorem g134_17_ticket (n : ℕ) : Ticket (value g134_17 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_17) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:455:10. -/
theorem pay134 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer134 n)) : Q P (buyer134 n) := by
  apply transfer inv low (by constructor <;> unfold buyer134 <;> omega) (by unfold buyer134; omega)
  intro budget
  have paid0 : Q P (value g134_0 n) :=
    cheap (x:=buyer134 n) low (g134_0_ticket n)
      (by unfold buyer134 g134_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g134_0 ⟨16214915230162112641,36472996377170786403⟩ ⟨48644745690486337928,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g134_1 n) :=
    cheap (x:=buyer134 n) low (g134_1_ticket n)
      (by unfold buyer134 g134_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g134_1 ⟨16214915230162112641,36472996377170786403⟩ ⟨600552415931930099,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g134_2 n) :=
    cheap (x:=buyer134 n) low (g134_2_ticket n)
      (by unfold buyer134 g134_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g134_2 ⟨600552415931930099,1350851717672992089⟩ ⟨3940224400929393356561,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g134_3 n) :=
    cheap (x:=buyer134 n) low (g134_3_ticket n)
      (by unfold buyer134 g134_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g134_3 ⟨3940224400929393356575,8862938119652501095929⟩ ⟨3940224400929393356561,8862938119652501095929⟩
    66 66 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g134_4 n) :=
    cheap (x:=buyer134 n) low (g134_4_ticket n)
      (by unfold buyer134 g134_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g134_4 ⟨66728046214658900,150094635296999121⟩ ⟨3940224400929393356575,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g134_5 n) :=
    cheap (x:=buyer134 n) low (g134_5_ticket n)
      (by unfold buyer134 g134_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g134_5 ⟨66728046214658900,150094635296999121⟩ ⟨274601013229049,617673396283947⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g134_6 n) :=
    cheap (x:=buyer134 n) low (g134_6_ticket n)
      (by unfold buyer134 g134_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g134_6 ⟨274601013229049,617673396283947⟩ ⟨145934237071459011995,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g134_7 n) :=
    cheap (x:=buyer134 n) low (g134_7_ticket n)
      (by unfold buyer134 g134_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g134_7 ⟨145934237071459011995,328256967394537077627⟩ ⟨1801657247795790272,4052555153018976267⟩
    87 87 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g134_8 n) :=
    cheap (x:=buyer134 n) low (g134_8_ticket n)
      (by unfold buyer134 g134_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g134_8 ⟨1801657247795790272,4052555153018976267⟩ ⟨16214915230162112416,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g134_9 n) :=
    cheap (x:=buyer134 n) low (g134_9_ticket n)
      (by unfold buyer134 g134_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g134_9 ⟨66728046214658899,150094635296999121⟩ ⟨16214915230162112416,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g134_10 n) :=
    cheap (x:=buyer134 n) low (g134_10_ticket n)
      (by unfold buyer134 g134_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g134_10 ⟨66728046214658899,150094635296999121⟩ ⟨145934237071459011248,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g134_11 n) :=
    cheap (x:=buyer134 n) low (g134_11_ticket n)
      (by unfold buyer134 g134_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g134_11 ⟨16214915230162112366,36472996377170786403⟩ ⟨145934237071459011248,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g134_12 n) :=
    cheap (x:=buyer134 n) low (g134_12_ticket n)
      (by unfold buyer134 g134_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g134_12 ⟨16214915230162112366,36472996377170786403⟩ ⟨1801657247795790263,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g134_13 n) :=
    cheap (x:=buyer134 n) low (g134_13_ticket n)
      (by unfold buyer134 g134_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g134_13 ⟨200184138643976696,450283905890997363⟩ ⟨1801657247795790263,4052555153018976267⟩
    82 82 0 0 n (by decide +kernel) paid13
  have paid14 : Q P (value g134_14 n) :=
    cheap (x:=buyer134 n) low (g134_14_ticket n)
      (by unfold buyer134 g134_14 value; norm_num <;> omega) budget
  have edge14 := Row314DyadicAnchor.align inv g134_14 ⟨200184138643976696,450283905890997363⟩ ⟨1801657247795790254,4052555153018976267⟩
    82 82 0 0 n (by decide +kernel) paid14
  have paid15 : Q P (value g134_15 n) :=
    cheap (x:=buyer134 n) low (g134_15_ticket n)
      (by unfold buyer134 g134_15 value; norm_num <;> omega) budget
  have edge15 := Row314DyadicAnchor.align inv g134_15 ⟨16214915230162112645,36472996377170786403⟩ ⟨1801657247795790254,4052555153018976267⟩
    80 80 0 0 n (by decide +kernel) paid15
  have paid16 : Q P (value g134_16 n) :=
    cheap (x:=buyer134 n) low (g134_16_ticket n)
      (by unfold buyer134 g134_16 value; norm_num <;> omega) budget
  have edge16 := Row314DyadicAnchor.align inv g134_16 ⟨16214915230162112645,36472996377170786403⟩ ⟨145934237071459013780,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid16
  have paid17 : Q P (value g134_17 n) :=
    cheap (x:=buyer134 n) low (g134_17_ticket n)
      (by unfold buyer134 g134_17 value; norm_num <;> omega) budget
  have edge17 := Row314DyadicAnchor.align inv g134_17 ⟨145934237071459013780,328256967394537077627⟩ ⟨11820673202788180116179,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid17
  have lo := Row314DyadicAnchor.contact inv b134 ⟨11820673202788180116179,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b134) ⟨48644745690486337928,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b134 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.trans (edge8.trans (edge9.symm.trans (edge10.trans (edge11.symm.trans (edge12.trans (edge13.symm.trans (edge14.trans (edge15.symm.trans (edge16.trans (edge17)))))))))))))))))).symm.trans hi.symm)


abbrev buyer135 (n : ℕ) : ℕ := 33470380944155343250+74793671549043867648*n
private def b135 : Form := ⟨33470380944155343250,74793671549043867648⟩
private def g135_0 : Form := ⟨32865613063513672086491698,73442243541588722363400192⟩
private theorem g135_0_ticket (n : ℕ) : Ticket (value g135_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_1 : Form := ⟨12620395416389250081268470322,28201821519970069387545673728⟩
private theorem g135_1_ticket (n : ℕ) : Ticket (value g135_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_2 : Form := ⟨20215433185285612740040101682,45173864988409088196212686848⟩
private theorem g135_2_ticket (n : ℕ) : Ticket (value g135_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g135_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨178508698368828497462,398899581594900627456⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g135_3 : Form := ⟨28395889686875812682993013298,63454098419932656121977765888⟩
private theorem g135_3_ticket (n : ℕ) : Ticket (value g135_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_4 : Form := ⟨1869688209835444456480204594,4178047632588158427784544256⟩
private theorem g135_4_ticket (n : ℕ) : Ticket (value g135_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_5 : Form := ⟨4732648281145968780465517618,10575683069988776020329627648⟩
private theorem g135_5_ticket (n : ℕ) : Ticket (value g135_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_6 : Form := ⟨934844104917722228240102194,2089023816294079213892272128⟩
private theorem g135_6_ticket (n : ℕ) : Ticket (value g135_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:458:10. -/
theorem pay135 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer135 n)) : Q P (buyer135 n) := by
  apply transfer inv low (by constructor <;> unfold buyer135 <;> omega) (by unfold buyer135; omega)
  intro budget
  have paid0 : Q P (value g135_0 n) :=
    cheap (x:=buyer135 n) low (g135_0_ticket n)
      (by unfold buyer135 g135_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g135_0 ⟨5440589903911951727,12157665459056928801⟩ ⟨1322063346650604269624,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g135_1 n) :=
    cheap (x:=buyer135 n) low (g135_1_ticket n)
      (by unfold buyer135 g135_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g135_1 ⟨3966190039951812808451,8862938119652501095929⟩ ⟨5440589903911951727,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g135_2 n) :=
    cheap (x:=buyer135 n) low (g135_2_ticket n)
      (by unfold buyer135 g135_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g135_2 ⟨146895927405622696610,328256967394537077627⟩ ⟨3966190039951812808451,8862938119652501095929⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g135_3 n) :=
    cheap (x:=buyer135 n) low (g135_3_ticket n)
      (by unfold buyer135 g135_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g135_3 ⟨146895927405622696610,328256967394537077627⟩ ⟨440687782216868089832,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g135_4 n) :=
    cheap (x:=buyer135 n) low (g135_4_ticket n)
      (by unfold buyer135 g135_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g135_4 ⟨440687782216868089832,984770902183611232881⟩ ⟨35695710359566315275973,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g135_5 n) :=
    cheap (x:=buyer135 n) low (g135_5_ticket n)
      (by unfold buyer135 g135_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g135_5 ⟨35695710359566315275973,79766443076872509863361⟩ ⟨8674057617374614612061438,19383245667680019896796723⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g135_6 n) :=
    cheap (x:=buyer135 n) low (g135_6_ticket n)
      (by unfold buyer135 g135_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g135_6 ⟨3966190039951812808865,8862938119652501095929⟩ ⟨8674057617374614612061438,19383245667680019896796723⟩
    86 86 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b135 ⟨3966190039951812808865,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b135) ⟨1322063346650604269624,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b135 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths16
