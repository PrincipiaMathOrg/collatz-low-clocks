import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths4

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


abbrev buyer32 (n : ℕ) : ℕ := 48188080960886143378+74793671549043867648*n
private def b32 : Form := ⟨48188080960886143378,74793671549043867648⟩
private def g32_0 : Form := ⟨13627406208000410937037725490,21151366139977552040659255296⟩
private theorem g32_0_ticket (n : ℕ) : Ticket (value g32_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_1 : Form := ⟨14356444400197963785529025842,22282920707136844948184236032⟩
private theorem g32_1_ticket (n : ℕ) : Ticket (value g32_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_2 : Form := ⟨27254812416000821874104541490,42302732279955104081318510592⟩
private theorem g32_2_ticket (n : ℕ) : Ticket (value g32_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_3 : Form := ⟨48452999850668127776045568562,75204857386586851700121796608⟩
private theorem g32_3_ticket (n : ℕ) : Ticket (value g32_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:329:9. -/
theorem pay32 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer32 n)) : Q P (buyer32 n) := by
  apply transfer inv low (by constructor <;> unfold buyer32 <;> omega) (by unfold buyer32; omega)
  intro budget
  have paid0 : Q P (value g32_0 n) :=
    cheap (x:=buyer32 n) low (g32_0_ticket n)
      (by unfold buyer32 g32_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g32_0 ⟨634468384550850183062,984770902183611232881⟩ ⟨23498829057438895669,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g32_1 n) :=
    cheap (x:=buyer32 n) low (g32_1_ticket n)
      (by unfold buyer32 g32_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g32_1 ⟨70496487172316687008,109418989131512359209⟩ ⟨634468384550850183062,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g32_2 n) :=
    cheap (x:=buyer32 n) low (g32_2_ticket n)
      (by unfold buyer32 g32_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g32_2 ⟨70496487172316687008,109418989131512359209⟩ ⟨211489461516950061020,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g32_3 n) :=
    cheap (x:=buyer32 n) low (g32_3_ticket n)
      (by unfold buyer32 g32_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g32_3 ⟨17130646382872954942694,26588814358957503287787⟩ ⟨211489461516950061020,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b32 ⟨17130646382872954942694,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b32) ⟨23498829057438895669,36472996377170786403⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b32 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer33 (n : ℕ) : ℕ := 10791245186364209554+149587343098087735296*n
private def b33 : Form := ⟨10791245186364209554,149587343098087735296⟩
private def g33_0 : Form := ⟨10596260895873732346417714,146884487083177444726800384⟩
private theorem g33_0_ticket (n : ℕ) : Ticket (value g33_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_1 : Form := ⟨10850571157374701925984670258,150409714773173703400243593216⟩
private theorem g33_1_ticket (n : ℕ) : Ticket (value g33_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:73:10. -/
theorem pay33 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer33 n)) : Q P (buyer33 n) := by
  apply transfer inv low (by constructor <;> unfold buyer33 <;> omega) (by unfold buyer33; omega)
  intro budget
  have paid0 : Q P (value g33_0 n) :=
    cheap (x:=buyer33 n) low (g33_0_ticket n)
      (by unfold buyer33 g33_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g33_0 ⟨7893496303280253701,109418989131512359209⟩ ⟨23680488909840761105,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g33_1 n) :=
    cheap (x:=buyer33 n) low (g33_1_ticket n)
      (by unfold buyer33 g33_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g33_1 ⟨639373200565700549800,8862938119652501095929⟩ ⟨7893496303280253701,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b33 ⟨639373200565700549800,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b33) ⟨23680488909840761105,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b33 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer34 (n : ℕ) : ℕ := 26568035278740650386+149587343098087735296*n
private def b34 : Form := ⟨26568035278740650386,149587343098087735296⟩
private def g34_0 : Form := ⟨7513339433163149800284659506,42302732279955104081318510592⟩
private theorem g34_0_ticket (n : ℕ) : Ticket (value g34_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_1 : Form := ⟨7915287633291219542694520114,44565841414273689896368472064⟩
private theorem g34_1_ticket (n : ℕ) : Ticket (value g34_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_2 : Form := ⟨83575812481322268714971698,470561093629261335377215488⟩
private theorem g34_2_ticket (n : ℕ) : Ticket (value g34_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_3 : Form := ⟨16508802465446374067154994,92950339482323226741178368⟩
private theorem g34_3_ticket (n : ℕ) : Ticket (value g34_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_4 : Form := ⟨7131802665072833598747561778,40154546656363633952189054976⟩
private theorem g34_4_ticket (n : ℕ) : Ticket (value g34_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_5 : Form := ⟨15830575266582439083727688242,89131682828547379792736944128⟩
private theorem g34_5_ticket (n : ℕ) : Ticket (value g34_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:181:10. -/
theorem pay34 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer34 n)) : Q P (buyer34 n) := by
  apply transfer inv low (by constructor <;> unfold buyer34 <;> omega) (by unfold buyer34; omega)
  intro budget
  have paid0 : Q P (value g34_0 n) :=
    cheap (x:=buyer34 n) low (g34_0_ticket n)
      (by unfold buyer34 g34_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g34_0 ⟨524712068457600091585,2954312706550833698643⟩ ⟨58301340939733343510,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g34_1 n) :=
    cheap (x:=buyer34 n) low (g34_1_ticket n)
      (by unfold buyer34 g34_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g34_1 ⟨6477926771081482613,36472996377170786403⟩ ⟨524712068457600091585,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g34_2 n) :=
    cheap (x:=buyer34 n) low (g34_2_ticket n)
      (by unfold buyer34 g34_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g34_2 ⟨127505032635196822209851,717897987691852588770249⟩ ⟨6477926771081482613,36472996377170786403⟩
    68 68 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g34_3 n) :=
    cheap (x:=buyer34 n) low (g34_3_ticket n)
      (by unfold buyer34 g34_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g34_3 ⟨19433780313244447835,109418989131512359209⟩ ⟨127505032635196822209851,717897987691852588770249⟩
    72 72 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g34_4 n) :=
    cheap (x:=buyer34 n) low (g34_4_ticket n)
      (by unfold buyer34 g34_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g34_4 ⟨127505032635196822240898,717897987691852588770249⟩ ⟨19433780313244447835,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g34_5 n) :=
    cheap (x:=buyer34 n) low (g34_5_ticket n)
      (by unfold buyer34 g34_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g34_5 ⟨4722408616118400824285,26588814358957503287787⟩ ⟨127505032635196822240898,717897987691852588770249⟩
    93 93 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b34 ⟨4722408616118400824285,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b34) ⟨58301340939733343510,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b34 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer35 (n : ℕ) : ℕ := 29489663073625176466+149587343098087735296*n
private def b35 : Form := ⟨29489663073625176466,149587343098087735296⟩
private def g35_0 : Form := ⟨8339564673006022926872911666,42302732279955104081318510592⟩
private theorem g35_0_ticket (n : ℕ) : Ticket (value g35_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_1 : Form := ⟨8785714223413752548482966834,44565841414273689896368472064⟩
private theorem g35_1_ticket (n : ℕ) : Ticket (value g35_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_2 : Form := ⟨16679129346012045853774913842,84605464559910208162637021184⟩
private theorem g35_2_ticket (n : ℕ) : Ticket (value g35_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_3 : Form := ⟨29651785504021414851015119410,150409714773173703400243593216⟩
private theorem g35_3_ticket (n : ℕ) : Ticket (value g35_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:201:10. -/
theorem pay35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer35 n)) : Q P (buyer35 n) := by
  apply transfer inv low (by constructor <;> unfold buyer35 <;> omega) (by unfold buyer35; omega)
  intro budget
  have paid0 : Q P (value g35_0 n) :=
    cheap (x:=buyer35 n) low (g35_0_ticket n)
      (by unfold buyer35 g35_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g35_0 ⟨64712609834157895807,328256967394537077627⟩ ⟨64712609834157895808,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g35_1 n) :=
    cheap (x:=buyer35 n) low (g35_1_ticket n)
      (by unfold buyer35 g35_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g35_1 ⟨21570869944719298603,109418989131512359209⟩ ⟨64712609834157895807,328256967394537077627⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g35_2 n) :=
    cheap (x:=buyer35 n) low (g35_2_ticket n)
      (by unfold buyer35 g35_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g35_2 ⟨21570869944719298603,109418989131512359209⟩ ⟨194137829502473687420,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g35_3 n) :=
    cheap (x:=buyer35 n) low (g35_3_ticket n)
      (by unfold buyer35 g35_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g35_3 ⟨15725164189700368681121,79766443076872509863361⟩ ⟨194137829502473687420,984770902183611232881⟩
    89 89 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b35 ⟨15725164189700368681121,79766443076872509863361⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b35) ⟨64712609834157895808,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b35 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer36 (n : ℕ) : ℕ := 51986197094236027282+149587343098087735296*n
private def b36 : Form := ⟨51986197094236027282,149587343098087735296⟩
private def g36_0 : Form := ⟨51046871596514395835634226,146884487083177444726800384⟩
private theorem g36_0_ticket (n : ℕ) : Ticket (value g36_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_1 : Form := ⟨13067999128707685333973731378,37602428693293425850060898304⟩
private theorem g36_1_ticket (n : ℕ) : Ticket (value g36_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_2 : Form := ⟨3488734630674280740480164146,10038636664090908488047263744⟩
private theorem g36_2_ticket (n : ℕ) : Ticket (value g36_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_3 : Form := ⟨2756531066211777375194203954,7931762302491582015247220736⟩
private theorem g36_3_ticket (n : ℕ) : Ticket (value g36_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_4 : Form := ⟨725999951594871407469021490,2089023816294079213892272128⟩
private theorem g36_4_ticket (n : ℕ) : Ticket (value g36_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:355:10. -/
theorem pay36 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer36 n)) : Q P (buyer36 n) := by
  apply transfer inv low (by constructor <;> unfold buyer36 <;> omega) (by unfold buyer36; omega)
  intro budget
  have paid0 : Q P (value g36_0 n) :=
    cheap (x:=buyer36 n) low (g36_0_ticket n)
      (by unfold buyer36 g36_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g36_0 ⟨38026460107075649498,109418989131512359209⟩ ⟨1026714422891042536475,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g36_1 n) :=
    cheap (x:=buyer36 n) low (g36_1_ticket n)
      (by unfold buyer36 g36_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g36_1 ⟨38026460107075649498,109418989131512359209⟩ ⟨12675486702358549835,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g36_2 n) :=
    cheap (x:=buyer36 n) low (g36_2_ticket n)
      (by unfold buyer36 g36_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g36_2 ⟨249491604762523336352003,717897987691852588770249⟩ ⟨12675486702358549835,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g36_3 n) :=
    cheap (x:=buyer36 n) low (g36_3_ticket n)
      (by unfold buyer36 g36_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g36_3 ⟨342238140963680845481,984770902183611232881⟩ ⟨249491604762523336352003,717897987691852588770249⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g36_4 n) :=
    cheap (x:=buyer36 n) low (g36_4_ticket n)
      (by unfold buyer36 g36_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g36_4 ⟨3080143268673127609421,8862938119652501095929⟩ ⟨342238140963680845481,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b36 ⟨3080143268673127609421,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b36) ⟨1026714422891042536475,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b36 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer37 (n : ℕ) : ℕ := 63964871053262584210+149587343098087735296*n
private def b37 : Form := ⟨63964871053262584210,149587343098087735296⟩
private def g37_0 : Form := ⟨62809105913721964651647538,146884487083177444726800384⟩
private theorem g37_0_ticket (n : ℕ) : Ticket (value g37_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_1 : Form := ⟨6783383438681972182434484786,15863524604983164030494441472⟩
private theorem g37_1_ticket (n : ℕ) : Ticket (value g37_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_2 : Form := ⟨38633488490618419695286896946,90347729976818176392425373696⟩
private theorem g37_2_ticket (n : ℕ) : Ticket (value g37_2 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_3 : Form := ⟨38113495973719284031911924274,89131682828547379792736944128⟩
private theorem g37_3_ticket (n : ℕ) : Ticket (value g37_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:437:10. -/
theorem pay37 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer37 n)) : Q P (buyer37 n) := by
  apply transfer inv low (by constructor <;> unfold buyer37 <;> omega) (by unfold buyer37; omega)
  intro budget
  have paid0 : Q P (value g37_0 n) :=
    cheap (x:=buyer37 n) low (g37_0_ticket n)
      (by unfold buyer37 g37_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g37_0 ⟨421096748365102838737,984770902183611232881⟩ ⟨1263290245095308516252,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g37_1 n) :=
    cheap (x:=buyer37 n) low (g37_1_ticket n)
      (by unfold buyer37 g37_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g37_1 ⟨577636143162006638,1350851717672992089⟩ ⟨421096748365102838737,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g37_2 n) :=
    cheap (x:=buyer37 n) low (g37_2_ticket n)
      (by unfold buyer37 g37_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g37_2 ⟨577636143162006638,1350851717672992089⟩ ⟨34108836617573329937051,79766443076872509863361⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g37_3 n) :=
    cheap (x:=buyer37 n) low (g37_3_ticket n)
      (by unfold buyer37 g37_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g37_3 ⟨34108836617573329938695,79766443076872509863361⟩ ⟨34108836617573329937051,79766443076872509863361⟩
    93 93 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b37 ⟨34108836617573329938695,79766443076872509863361⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b37) ⟨1263290245095308516252,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b37 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer38 (n : ℕ) : ℕ := 66302173289170205074+149587343098087735296*n
private def b38 : Form := ⟨66302173289170205074,149587343098087735296⟩
private def g38_0 : Form := ⟨65104176024396612225503794,146884487083177444726800384⟩
private theorem g38_0_ticket (n : ℕ) : Ticket (value g38_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_1 : Form := ⟨31640629547856753541877464882,71385860722424238137224986624⟩
private theorem g38_1_ticket (n : ℕ) : Ticket (value g38_1 n) := by
  let r := Row314JointInterior.b41472_29874[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_1) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_2 : Form := ⟨30033878828629652776078999858,67760797482613632294319030272⟩
private theorem g38_2_ticket (n : ℕ) : Ticket (value g38_2 n) := by
  let r := Row314JointInterior.b41472_29874[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_2) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_3 : Form := ⟨37500005390052448642089652786,84605464559910208162637021184⟩
private theorem g38_3_ticket (n : ℕ) : Ticket (value g38_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_4 : Form := ⟨17797854120669423867297779506,40154546656363633952189054976⟩
private theorem g38_4_ticket (n : ℕ) : Ticket (value g38_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_5 : Form := ⟨39506178517915336841173439026,89131682828547379792736944128⟩
private theorem g38_5_ticket (n : ℕ) : Ticket (value g38_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:453:10. -/
theorem pay38 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer38 n)) : Q P (buyer38 n) := by
  apply transfer inv low (by constructor <;> unfold buyer38 <;> omega) (by unfold buyer38; omega)
  intro budget
  have paid0 : Q P (value g38_0 n) :=
    cheap (x:=buyer38 n) low (g38_0_ticket n)
      (by unfold buyer38 g38_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g38_0 ⟨5388688811255824250,12157665459056928801⟩ ⟨3928354143405495878371,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g38_1 n) :=
    cheap (x:=buyer38 n) low (g38_1_ticket n)
      (by unfold buyer38 g38_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g38_1 ⟨5388688811255824250,12157665459056928801⟩ ⟨25773931534883458456784302,58149737003040059690390169⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g38_2 n) :=
    cheap (x:=buyer38 n) low (g38_2_ticket n)
      (by unfold buyer38 g38_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g38_2 ⟨436483793711721764243,984770902183611232881⟩ ⟨25773931534883458456784302,58149737003040059690390169⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g38_3 n) :=
    cheap (x:=buyer38 n) low (g38_3_ticket n)
      (by unfold buyer38 g38_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g38_3 ⟨436483793711721764249,984770902183611232881⟩ ⟨436483793711721764243,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g38_4 n) :=
    cheap (x:=buyer38 n) low (g38_4_ticket n)
      (by unfold buyer38 g38_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g38_4 ⟨954590056847535498398981,2153693963075557766310747⟩ ⟨436483793711721764249,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g38_5 n) :=
    cheap (x:=buyer38 n) low (g38_5_ticket n)
      (by unfold buyer38 g38_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g38_5 ⟨3928354143405495878368,8862938119652501095929⟩ ⟨954590056847535498398981,2153693963075557766310747⟩
    93 93 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b38 ⟨3928354143405495878368,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b38) ⟨3928354143405495878371,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b38 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer39 (n : ℕ) : ℕ := 85584916735408077202+149587343098087735296*n
private def b39 : Form := ⟨85584916735408077202,149587343098087735296⟩
private def g39_0 : Form := ⟨24203089277989186957367353138,42302732279955104081318510592⟩
private theorem g39_0_ticket (n : ℕ) : Ticket (value g39_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_1 : Form := ⟨86055428543961553626106466866,150409714773173703400243593216⟩
private theorem g39_1_ticket (n : ℕ) : Ticket (value g39_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:585:10. -/
theorem pay39 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer39 n)) : Q P (buyer39 n) := by
  apply transfer inv low (by constructor <;> unfold buyer39 <;> omega) (by unfold buyer39; omega)
  intro budget
  have paid0 : Q P (value g39_0 n) :=
    cheap (x:=buyer39 n) low (g39_0_ticket n)
      (by unfold buyer39 g39_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g39_0 ⟨187808972607109299917,328256967394537077627⟩ ⟨62602990869036433306,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g39_1 n) :=
    cheap (x:=buyer39 n) low (g39_1_ticket n)
      (by unfold buyer39 g39_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g39_1 ⟨15212526781175853293294,26588814358957503287787⟩ ⟨187808972607109299917,328256967394537077627⟩
    89 89 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b39 ⟨15212526781175853293294,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b39) ⟨62602990869036433306,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b39 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths4
