import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths15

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


abbrev buyer120 (n : ℕ) : ℕ := 7102690095322495378+74793671549043867648*n
private def b120 : Form := ⟨7102690095322495378,74793671549043867648⟩
private def g120_0 : Form := ⟨4761158572349647631062059826,50136571591057901133414531072⟩
private theorem g120_0_ticket (n : ℕ) : Ticket (value g120_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_1 : Form := ⟨2380579286174823815531029810,25068285795528950566707265536⟩
private theorem g120_1_ticket (n : ℕ) : Ticket (value g120_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_2 : Form := ⟨793526428724941271867721778,8356095265176316855569088512⟩
private theorem g120_2_ticket (n : ℕ) : Ticket (value g120_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:97:10. -/
theorem pay120 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer120 n)) : Q P (buyer120 n) := by
  apply transfer inv low (by constructor <;> unfold buyer120 <;> omega) (by unfold buyer120; omega)
  intro budget
  have paid0 : Q P (value g120_0 n) :=
    cheap (x:=buyer120 n) low (g120_0_ticket n)
      (by unfold buyer120 g120_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g120_0 ⟨93517571583778582973,984770902183611232881⟩ ⟨7574923298286065220050,79766443076872509863361⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g120_1 n) :=
    cheap (x:=buyer120 n) low (g120_1_ticket n)
      (by unfold buyer120 g120_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g120_1 ⟨7574923298286065220050,79766443076872509863361⟩ ⟨10390841287086509219,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g120_2 n) :=
    cheap (x:=buyer120 n) low (g120_2_ticket n)
      (by unfold buyer120 g120_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g120_2 ⟨10390841287086509219,109418989131512359209⟩ ⟨2524974432762021740173,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b120 ⟨2524974432762021740173,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b120) ⟨93517571583778582973,984770902183611232881⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b120 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer121 (n : ℕ) : ℕ := 9586073720974342546+74793671549043867648*n
private def b121 : Form := ⟨9586073720974342546,74793671549043867648⟩
private def g121_0 : Form := ⟨9412865370057117191148082,73442243541588722363400192⟩
private theorem g121_0_ticket (n : ℕ) : Ticket (value g121_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_1 : Form := ⟨1016589459966168656700543538,7931762302491582015247220736⟩
private theorem g121_1_ticket (n : ℕ) : Ticket (value g121_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_2 : Form := ⟨2141949808652997334007955250,16712190530352633711138177024⟩
private theorem g121_2_ticket (n : ℕ) : Ticket (value g121_2 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_3 : Form := ⟨903635075525483250284606002,7050455379992517346886418432⟩
private theorem g121_3_ticket (n : ℕ) : Ticket (value g121_3 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_4 : Form := ⟨4283899617305994667998202162,33424381060705267422276354048⟩
private theorem g121_4_ticket (n : ℕ) : Ticket (value g121_4 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_4) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_5 : Form := ⟨713983269550999111014288178,5570730176784211237046059008⟩
private theorem g121_5_ticket (n : ℕ) : Ticket (value g121_5 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_5) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_6 : Form := ⟨5421810453152899501942223410,42302732279955104081318510592⟩
private theorem g121_6_ticket (n : ℕ) : Ticket (value g121_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_7 : Form := ⟨5421810453152899504009978162,42302732279955104081318510592⟩
private theorem g121_7_ticket (n : ℕ) : Ticket (value g121_7 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_7) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_8 : Form := ⟨1070974904326498667462789170,8356095265176316855569088512⟩
private theorem g121_8_ticket (n : ℕ) : Ticket (value g121_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:131:10. -/
theorem pay121 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer121 n)) : Q P (buyer121 n) := by
  apply transfer inv low (by constructor <;> unfold buyer121 <;> omega) (by unfold buyer121; omega)
  intro budget
  have paid0 : Q P (value g121_0 n) :=
    cheap (x:=buyer121 n) low (g121_0_ticket n)
      (by unfold buyer121 g121_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g121_0 ⟨42071680981781266553,328256967394537077627⟩ ⟨4674631220197918507,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g121_1 n) :=
    cheap (x:=buyer121 n) low (g121_1_ticket n)
      (by unfold buyer121 g121_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g121_1 ⟨126215042945343799661,984770902183611232881⟩ ⟨42071680981781266553,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g121_2 n) :=
    cheap (x:=buyer121 n) low (g121_2_ticket n)
      (by unfold buyer121 g121_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g121_2 ⟨126215042945343799661,984770902183611232881⟩ ⟨828096896764400669366399,6461081889226673298932241⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g121_3 n) :=
    cheap (x:=buyer121 n) low (g121_3_ticket n)
      (by unfold buyer121 g121_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g121_3 ⟨828096896764400669366399,6461081889226673298932241⟩ ⟨378645128836031398895,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g121_4 n) :=
    cheap (x:=buyer121 n) low (g121_4_ticket n)
      (by unfold buyer121 g121_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g121_4 ⟨57711496545653315,450283905890997363⟩ ⟨378645128836031398895,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g121_5 n) :=
    cheap (x:=buyer121 n) low (g121_5_ticket n)
      (by unfold buyer121 g121_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g121_5 ⟨4674631220197918505,36472996377170786403⟩ ⟨57711496545653315,450283905890997363⟩
    89 89 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g121_6 n) :=
    cheap (x:=buyer121 n) low (g121_6_ticket n)
      (by unfold buyer121 g121_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g121_6 ⟨4674631220197918505,36472996377170786403⟩ ⟨1558210406732639504,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g121_7 n) :=
    cheap (x:=buyer121 n) low (g121_7_ticket n)
      (by unfold buyer121 g121_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g121_7 ⟨1558210406732639504,12157665459056928801⟩ ⟨126215042945343799684,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g121_8 n) :=
    cheap (x:=buyer121 n) low (g121_8_ticket n)
      (by unfold buyer121 g121_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g121_8 ⟨126215042945343799684,984770902183611232881⟩ ⟨1135935386508094197176,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b121 ⟨1135935386508094197176,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b121) ⟨4674631220197918507,36472996377170786403⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b121 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7.trans (edge8))))))))).symm.trans hi.symm)


abbrev buyer122 (n : ℕ) : ℕ := 13238108464580000146+74793671549043867648*n
private def b122 : Form := ⟨13238108464580000146,74793671549043867648⟩
private def g122_0 : Form := ⟨3743686776380041160225759026,21151366139977552040659255296⟩
private theorem g122_0_ticket (n : ℕ) : Ticket (value g122_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_1 : Form := ⟨4211647623427546304985899314,23795286907474746045741662208⟩
private theorem g122_1_ticket (n : ℕ) : Ticket (value g122_1 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_1) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_2 : Form := ⟨7487373552760082320480608562,42302732279955104081318510592⟩
private theorem g122_2_ticket (n : ℕ) : Ticket (value g122_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_3 : Form := ⟨1478987368446436013926123570,8356095265176316855569088512⟩
private theorem g122_3_ticket (n : ℕ) : Ticket (value g122_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:181:10. -/
theorem pay122 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer122 n)) : Q P (buyer122 n) := by
  apply transfer inv low (by constructor <;> unfold buyer122 <;> omega) (by unfold buyer122; omega)
  intro budget
  have paid0 : Q P (value g122_0 n) :=
    cheap (x:=buyer122 n) low (g122_0_ticket n)
      (by unfold buyer122 g122_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g122_0 ⟨19366617739280882435,109418989131512359209⟩ ⟨58099853217842647307,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g122_1 n) :=
    cheap (x:=buyer122 n) low (g122_1_ticket n)
      (by unfold buyer122 g122_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g122_1 ⟨19366617739280882435,109418989131512359209⟩ ⟨6455539246426960814,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g122_2 n) :=
    cheap (x:=buyer122 n) low (g122_2_ticket n)
      (by unfold buyer122 g122_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g122_2 ⟨6455539246426960814,36472996377170786403⟩ ⟨14118264331935763295024,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g122_3 n) :=
    cheap (x:=buyer122 n) low (g122_3_ticket n)
      (by unfold buyer122 g122_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g122_3 ⟨14118264331935763295024,79766443076872509863361⟩ ⟨42354792995807289885740,239299329230617529590083⟩
    88 88 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b122 ⟨42354792995807289885740,239299329230617529590083⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b122) ⟨58099853217842647307,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b122 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer123 (n : ℕ) : ℕ := 14552840972278036882+74793671549043867648*n
private def b123 : Form := ⟨14552840972278036882,74793671549043867648⟩
private def g123_0 : Form := ⟨257218008394333378252149298,1321960383748597002541203456⟩
private theorem g123_0_ticket (n : ℕ) : Ticket (value g123_0 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_0) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_1 : Form := ⟨309010135450785148788613426,1588143690998757006898102272⟩
private theorem g123_1_ticket (n : ℕ) : Ticket (value g123_1 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_2 : Form := ⟨203233981941201681324479026,1044511908147039606946136064⟩
private theorem g123_2_ticket (n : ℕ) : Ticket (value g123_2 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_2) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_3 : Form := ⟨8230976268618668134410035506,42302732279955104081318510592⟩
private theorem g123_3_ticket (n : ℕ) : Ticket (value g123_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_4 : Form := ⟨1625871855529613458652923954,8356095265176316855569088512⟩
private theorem g123_4_ticket (n : ℕ) : Ticket (value g123_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:199:10. -/
theorem pay123 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer123 n)) : Q P (buyer123 n) := by
  apply transfer inv low (by constructor <;> unfold buyer123 <;> omega) (by unfold buyer123; omega)
  intro budget
  have paid0 : Q P (value g123_0 n) :=
    cheap (x:=buyer123 n) low (g123_0_ticket n)
      (by unfold buyer123 g123_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g123_0 ⟨63869995222824744377,328256967394537077627⟩ ⟨262839486513682075,1350851717672992089⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g123_1 n) :=
    cheap (x:=buyer123 n) low (g123_1_ticket n)
      (by unfold buyer123 g123_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g123_1 ⟨574829957005422696506,2954312706550833698643⟩ ⟨262839486513682075,1350851717672992089⟩
    65 65 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g123_2 n) :=
    cheap (x:=buyer123 n) low (g123_2_ticket n)
      (by unfold buyer123 g123_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g123_2 ⟨788518459541046227,4052555153018976267⟩ ⟨574829957005422696506,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g123_3 n) :=
    cheap (x:=buyer123 n) low (g123_3_ticket n)
      (by unfold buyer123 g123_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g123_3 ⟨788518459541046227,4052555153018976267⟩ ⟨63869995222824744373,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g123_4 n) :=
    cheap (x:=buyer123 n) low (g123_4_ticket n)
      (by unfold buyer123 g123_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g123_4 ⟨63869995222824744373,328256967394537077627⟩ ⟨574829957005422699359,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b123 ⟨574829957005422699359,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b123) ⟨63869995222824744377,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b123 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer124 (n : ℕ) : ℕ := 14771963056894376338+74793671549043867648*n
private def b124 : Form := ⟨14771963056894376338,74793671549043867648⟩
private def g124_0 : Form := ⟨14505052178116491495641650,73442243541588722363400192⟩
private theorem g124_0_ticket (n : ℕ) : Ticket (value g124_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g124_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g124_1 : Form := ⟨3713293357597821822935631922,18801214346646712925030449152⟩
private theorem g124_1_ticket (n : ℕ) : Ticket (value g124_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g124_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g124_2 : Form := ⟨991329659798148965743796530,5019318332045454244023631872⟩
private theorem g124_2_ticket (n : ℕ) : Ticket (value g124_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g124_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g124_3 : Form := ⟨3300705206753619398417844274,16712190530352633711138177024⟩
private theorem g124_3_ticket (n : ℕ) : Ticket (value g124_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g124_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:202:10. -/
theorem pay124 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer124 n)) : Q P (buyer124 n) := by
  apply transfer inv low (by constructor <;> unfold buyer124 <;> omega) (by unfold buyer124; omega)
  intro budget
  have paid0 : Q P (value g124_0 n) :=
    cheap (x:=buyer124 n) low (g124_0_ticket n)
      (by unfold buyer124 g124_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g124_0 ⟨7203520617443158580,36472996377170786403⟩ ⟨64831685556988427218,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g124_1 n) :=
    cheap (x:=buyer124 n) low (g124_1_ticket n)
      (by unfold buyer124 g124_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g124_1 ⟨7203520617443158580,36472996377170786403⟩ ⟨88932353301767390,450283905890997363⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g124_2 n) :=
    cheap (x:=buyer124 n) low (g124_2_ticket n)
      (by unfold buyer124 g124_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g124_2 ⟨1750455510038687534609,8862938119652501095929⟩ ⟨88932353301767390,450283905890997363⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g124_3 n) :=
    cheap (x:=buyer124 n) low (g124_3_ticket n)
      (by unfold buyer124 g124_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g124_3 ⟨1750455510038687534609,8862938119652501095929⟩ ⟨583485170012895844961,2954312706550833698643⟩
    89 89 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b124 ⟨583485170012895844961,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b124) ⟨64831685556988427218,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b124 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer125 (n : ℕ) : ℕ := 15794532785103960466+74793671549043867648*n
private def b125 : Form := ⟨15794532785103960466,74793671549043867648⟩
private def g125_0 : Form := ⟨15509145351536649809203762,73442243541588722363400192⟩
private theorem g125_0_ticket (n : ℕ) : Ticket (value g125_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_1 : Form := ⟨1674987697965958179450556978,7931762302491582015247220736⟩
private theorem g125_1_ticket (n : ℕ) : Ticket (value g125_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_2 : Form := ⟨78515048342154289662037810,371801357929292906964713472⟩
private theorem g125_2_ticket (n : ℕ) : Ticket (value g125_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g125_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨693312824586182078,3283124128353091584⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g125_3 : Form := ⟨7537444640846811807555649330,35692930361212119068612493312⟩
private theorem g125_3_ticket (n : ℕ) : Ticket (value g125_3 n) := by
  let r := Row314JointInterior.b41472_29874[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_3) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_4 : Form := ⟨7154683780178809645453214002,33880398741306816147159515136⟩
private theorem g125_4_ticket (n : ℕ) : Ticket (value g125_4 n) := by
  let r := Row314JointInterior.b41472_29874[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_4) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_5 : Form := ⟨1788670945044702411336859186,8470099685326704036789878784⟩
private theorem g125_5_ticket (n : ℕ) : Ticket (value g125_5 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g125_5) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨31589065570207920980,149587343098087735296⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g125_6 : Form := ⟨8933267722485110290300834354,42302732279955104081318510592⟩
private theorem g125_6_ticket (n : ℕ) : Ticket (value g125_6 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_6) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_7 : Form := ⟨4239812610476331641741758258,20077273328181816976094527488⟩
private theorem g125_7_ticket (n : ℕ) : Ticket (value g125_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_8 : Form := ⟨9411179164428758166037893682,44565841414273689896368472064⟩
private theorem g125_8_ticket (n : ℕ) : Ticket (value g125_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:216:10. -/
theorem pay125 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer125 n)) : Q P (buyer125 n) := by
  apply transfer inv low (by constructor <;> unfold buyer125 <;> omega) (by unfold buyer125; omega)
  intro budget
  have paid0 : Q P (value g125_0 n) :=
    cheap (x:=buyer125 n) low (g125_0_ticket n)
      (by unfold buyer125 g125_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g125_0 ⟨23106524594361871274,109418989131512359209⟩ ⟨69319573783085613827,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g125_1 n) :=
    cheap (x:=buyer125 n) low (g125_1_ticket n)
      (by unfold buyer125 g125_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g125_1 ⟨23106524594361871274,109418989131512359209⟩ ⟨23106524594361871271,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g125_2 n) :=
    cheap (x:=buyer125 n) low (g125_2_ticket n)
      (by unfold buyer125 g125_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g125_2 ⟨23106524594361871271,109418989131512359209⟩ ⟨207958721349256841443,984770902183611232881⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g125_3 n) :=
    cheap (x:=buyer125 n) low (g125_3_ticket n)
      (by unfold buyer125 g125_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g125_3 ⟨207958721349256841443,984770902183611232881⟩ ⟨36839263610856801690203461,174449211009120179071170507⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g125_4 n) :=
    cheap (x:=buyer125 n) low (g125_4_ticket n)
      (by unfold buyer125 g125_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g125_4 ⟨207958721349256841438,984770902183611232881⟩ ⟨36839263610856801690203461,174449211009120179071170507⟩
    71 71 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g125_5 n) :=
    cheap (x:=buyer125 n) low (g125_5_ticket n)
      (by unfold buyer125 g125_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g125_5 ⟨207958721349256841438,984770902183611232881⟩ ⟨5614885476429934718744,26588814358957503287787⟩
    69 69 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g125_6 n) :=
    cheap (x:=buyer125 n) low (g125_6_ticket n)
      (by unfold buyer125 g125_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g125_6 ⟨69319573783085613815,328256967394537077627⟩ ⟨5614885476429934718744,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g125_7 n) :=
    cheap (x:=buyer125 n) low (g125_7_ticket n)
      (by unfold buyer125 g125_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g125_7 ⟨16844656429289804156441,79766443076872509863361⟩ ⟨69319573783085613815,328256967394537077627⟩
    75 75 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g125_8 n) :=
    cheap (x:=buyer125 n) low (g125_8_ticket n)
      (by unfold buyer125 g125_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g125_8 ⟨623876164047770524435,2954312706550833698643⟩ ⟨16844656429289804156441,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b125 ⟨623876164047770524435,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b125) ⟨69319573783085613827,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b125 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer126 (n : ℕ) : ℕ := 18131835021011581330+74793671549043867648*n
private def b126 : Form := ⟨18131835021011581330,74793671549043867648⟩
private def g126_0 : Form := ⟨5127614053116853647261081394,21151366139977552040659255296⟩
private theorem g126_0_ticket (n : ℕ) : Ticket (value g126_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:248:10. -/
theorem pay126 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer126 n)) : Q P (buyer126 n) := by
  apply transfer inv low (by constructor <;> unfold buyer126 <;> omega) (by unfold buyer126; omega)
  intro budget
  have paid0 : Q P (value g126_0 n) :=
    cheap (x:=buyer126 n) low (g126_0_ticket n)
      (by unfold buyer126 g126_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g126_0 ⟨79577604014164897502,328256967394537077627⟩ ⟨716198436127484077520,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b126 ⟨79577604014164897502,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b126) ⟨716198436127484077520,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b126 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer127 (n : ℕ) : ℕ := 19227445444093278610+74793671549043867648*n
private def b127 : Form := ⟨19227445444093278610,74793671549043867648⟩
private def g127_0 : Form := ⟨18880029576590038433305138,73442243541588722363400192⟩
private theorem g127_0_ticket (n : ℕ) : Ticket (value g127_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g127_1 : Form := ⟨2039043194271724150853505586,7931762302491582015247220736⟩
private theorem g127_1_ticket (n : ℕ) : Ticket (value g127_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g127_2 : Form := ⟨4296255619206266523334360882,16712190530352633711138177024⟩
private theorem g127_2_ticket (n : ℕ) : Ticket (value g127_2 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g127_3 : Form := ⟨1812482839352643689531683378,7050455379992517346886418432⟩
private theorem g127_3_ticket (n : ℕ) : Ticket (value g127_3 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g127_4 : Form := ⟨8592511238412533046651013426,33424381060705267422276354048⟩
private theorem g127_4_ticket (n : ℕ) : Ticket (value g127_4 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_4) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g127_5 : Form := ⟨10874897036115862139492442418,42302732279955104081318510592⟩
private theorem g127_5_ticket (n : ℕ) : Ticket (value g127_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g127_6 : Form := ⟨2148127809603133262125991986,8356095265176316855569088512⟩
private theorem g127_6_ticket (n : ℕ) : Ticket (value g127_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:263:10. -/
theorem pay127 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer127 n)) : Q P (buyer127 n) := by
  apply transfer inv low (by constructor <;> unfold buyer127 <;> omega) (by unfold buyer127; omega)
  intro budget
  have paid0 : Q P (value g127_0 n) :=
    cheap (x:=buyer127 n) low (g127_0_ticket n)
      (by unfold buyer127 g127_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g127_0 ⟨28128685228327770571,109418989131512359209⟩ ⟨9376228409442590192,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g127_1 n) :=
    cheap (x:=buyer127 n) low (g127_1_ticket n)
      (by unfold buyer127 g127_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g127_1 ⟨28128685228327770572,109418989131512359209⟩ ⟨28128685228327770571,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g127_2 n) :=
    cheap (x:=buyer127 n) low (g127_2_ticket n)
      (by unfold buyer127 g127_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g127_2 ⟨28128685228327770572,109418989131512359209⟩ ⟨44846209819283216156285813,174449211009120179071170507⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g127_3 n) :=
    cheap (x:=buyer127 n) low (g127_3_ticket n)
      (by unfold buyer127 g127_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g127_3 ⟨44846209819283216156285813,174449211009120179071170507⟩ ⟨84386055684983311709,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g127_4 n) :=
    cheap (x:=buyer127 n) low (g127_4_ticket n)
      (by unfold buyer127 g127_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g127_4 ⟨3125409469814196731,12157665459056928801⟩ ⟨84386055684983311709,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g127_5 n) :=
    cheap (x:=buyer127 n) low (g127_5_ticket n)
      (by unfold buyer127 g127_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g127_5 ⟨3125409469814196731,12157665459056928801⟩ ⟨253158167054949935174,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g127_6 n) :=
    cheap (x:=buyer127 n) low (g127_6_ticket n)
      (by unfold buyer127 g127_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g127_6 ⟨253158167054949935174,984770902183611232881⟩ ⟨6835270510483648249718,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b127 ⟨6835270510483648249718,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b127) ⟨9376228409442590192,36472996377170786403⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b127 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths15
