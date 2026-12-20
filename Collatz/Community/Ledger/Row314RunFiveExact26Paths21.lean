import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths21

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


abbrev buyer168 (n : ℕ) : ℕ := 4675170019719510096274+9573589958277615058944*n
private def b168 : Form := ⟨4675170019719510096274,9573589958277615058944⟩
private def g168_0 : Form := ⟨1392851035177253485052692096306,2852213850513516153367582212096⟩
private theorem g168_0_ticket (n : ℕ) : Ticket (value g168_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g168_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g168_1 : Form := ⟨3133914829148820341368454040370,6417481163655411345077059977216⟩
private theorem g168_1_ticket (n : ℕ) : Ticket (value g168_1 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g168_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g168_2 : Form := ⟨1411854070636052645396878234162,2891127359258181644557611958272⟩
private theorem g168_2_ticket (n : ℕ) : Ticket (value g168_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g168_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g168_3 : Form := ⟨557769509387082526576541787442,1142173771558787810195599785984⟩
private theorem g168_3_ticket (n : ℕ) : Ticket (value g168_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g168_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g168_4 : Form := ⟨1983180477820737872272128809266,4061062298875689991806577016832⟩
private theorem g168_4_ticket (n : ℕ) : Ticket (value g168_4 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g168_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g168_5 : Form := ⟨65289892273933757111836215346,133697524242821069689105416192⟩
private theorem g168_5_ticket (n : ℕ) : Ticket (value g168_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g168_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:32003:16. -/
theorem pay168 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer168 n)) : Q P (buyer168 n) := by
  apply transfer inv low (by constructor <;> unfold buyer168 <;> omega) (by unfold buyer168; omega)
  intro budget
  have paid0 : Q P (value g168_0 n) :=
    cheap (x:=buyer168 n) low (g168_0_ticket n)
      (by unfold buyer168 g168_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g168_0 ⟨4328130070768488118838,8862938119652501095929⟩ ⟨1442710023589496039612,2954312706550833698643⟩
    98 98 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g168_1 n) :=
    cheap (x:=buyer168 n) low (g168_1_ticket n)
      (by unfold buyer168 g168_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g168_1 ⟨4328130070768488118838,8862938119652501095929⟩ ⟨38953170636916393069517,79766443076872509863361⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g168_2 n) :=
    cheap (x:=buyer168 n) low (g168_2_ticket n)
      (by unfold buyer168 g168_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g168_2 ⟨38953170636916393069517,79766443076872509863361⟩ ⟨350578535732247537625637,717897987691852588770249⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g168_3 n) :=
    cheap (x:=buyer168 n) low (g168_3_ticket n)
      (by unfold buyer168 g168_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g168_3 ⟨116859511910749179208547,239299329230617529590083⟩ ⟨350578535732247537625637,717897987691852588770249⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g168_4 n) :=
    cheap (x:=buyer168 n) low (g168_4_ticket n)
      (by unfold buyer168 g168_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g168_4 ⟨4328130070768488118835,8862938119652501095929⟩ ⟨116859511910749179208547,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g168_5 n) :=
    cheap (x:=buyer168 n) low (g168_5_ticket n)
      (by unfold buyer168 g168_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g168_5 ⟨4328130070768488118835,8862938119652501095929⟩ ⟨3155206821590227838631133,6461081889226673298932241⟩
    92 92 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b168 ⟨3155206821590227838631133,6461081889226673298932241⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b168) ⟨1442710023589496039612,2954312706550833698643⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b168 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer169 (n : ℕ) : ℕ := 5390384503907242080658+9573589958277615058944*n
private def b169 : Form := ⟨5390384503907242080658,9573589958277615058944⟩
private def g169_0 : Form := ⟨5292987004377409454523322930,9400607173323356462515224576⟩
private theorem g169_0_ticket (n : ℕ) : Ticket (value g169_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g169_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g169_1 : Form := ⟨1355004673120616820358022039602,2406555436370779254403897491456⟩
private theorem g169_1_ticket (n : ℕ) : Ticket (value g169_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g169_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g169_2 : Form := ⟨1714927789418280663266345820466,3045796724156767493854932762624⟩
private theorem g169_2_ticket (n : ℕ) : Ticket (value g169_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g169_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g169_3 : Form := ⟨2408897196658874347304147628850,4278320775770274230051373318144⟩
private theorem g169_3_ticket (n : ℕ) : Ticket (value g169_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g169_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g169_4 : Form := ⟨190547532157586740362886924594,338421858239640832650548084736⟩
private theorem g169_4_ticket (n : ℕ) : Ticket (value g169_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g169_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g169_5 : Form := ⟨1204448598329437173651827984434,2139160387885137115025686659072⟩
private theorem g169_5_ticket (n : ℕ) : Ticket (value g169_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g169_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:36899:16. -/
theorem pay169 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer169 n)) : Q P (buyer169 n) := by
  apply transfer inv low (by constructor <;> unfold buyer169 <;> omega) (by unfold buyer169; omega)
  intro budget
  have paid0 : Q P (value g169_0 n) :=
    cheap (x:=buyer169 n) low (g169_0_ticket n)
      (by unfold buyer169 g169_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g169_0 ⟨554472651760020417484,984770902183611232881⟩ ⟨404210563133054884345340,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g169_1 n) :=
    cheap (x:=buyer169 n) low (g169_1_ticket n)
      (by unfold buyer169 g169_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g169_1 ⟨554472651760020417484,984770902183611232881⟩ ⟨184824217253340139162,328256967394537077627⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g169_2 n) :=
    cheap (x:=buyer169 n) low (g169_2_ticket n)
      (by unfold buyer169 g169_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g169_2 ⟨1663417955280061252450,2954312706550833698643⟩ ⟨184824217253340139162,328256967394537077627⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g169_3 n) :=
    cheap (x:=buyer169 n) low (g169_3_ticket n)
      (by unfold buyer169 g169_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g169_3 ⟨1663417955280061252450,2954312706550833698643⟩ ⟨4990253865840183757349,8862938119652501095929⟩
    97 97 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g169_4 n) :=
    cheap (x:=buyer169 n) low (g169_4_ticket n)
      (by unfold buyer169 g169_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g169_4 ⟨4990253865840183757349,8862938119652501095929⟩ ⟨10913685204592481877319357,19383245667680019896796723⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g169_5 n) :=
    cheap (x:=buyer169 n) low (g169_5_ticket n)
      (by unfold buyer169 g169_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g169_5 ⟨10913685204592481877319357,19383245667680019896796723⟩ ⟨404210563133054884345334,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b169 ⟨404210563133054884345334,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b169) ⟨404210563133054884345340,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b169 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer170 (n : ℕ) : ℕ := 5823077580329640393106+9573589958277615058944*n
private def b170 : Form := ⟨5823077580329640393106,9573589958277615058944⟩
private def g170_0 : Form := ⟨1646744215281423432951376944946,2707374865917126661204384677888⟩
private theorem g170_0_ticket (n : ℕ) : Ticket (value g170_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g170_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g170_1 : Form := ⟨1734841642436396703026972812594,2852213850513516153367582212096⟩
private theorem g170_1_ticket (n : ℕ) : Ticket (value g170_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g170_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g170_2 : Form := ⟨18317818190615199014582071858,30115909992272725464141791232⟩
private theorem g170_2_ticket (n : ℕ) : Ticket (value g170_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g170_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g170_3 : Form := ⟨3618334457405471410287816754,5948821726868686511435415552⟩
private theorem g170_3_ticket (n : ℕ) : Ticket (value g170_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g170_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g170_4 : Form := ⟨1563120485599163649246073442098,2569890986007272572940099518464⟩
private theorem g170_4_ticket (n : ℕ) : Ticket (value g170_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g170_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g170_5 : Form := ⟨3469683284872793406052284273202,5704427701027032306735164424192⟩
private theorem g170_5_ticket (n : ℕ) : Ticket (value g170_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g170_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:39861:16. -/
theorem pay170 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer170 n)) : Q P (buyer170 n) := by
  apply transfer inv low (by constructor <;> unfold buyer170 <;> omega) (by unfold buyer170; omega)
  intro budget
  have paid0 : Q P (value g170_0 n) :=
    cheap (x:=buyer170 n) low (g170_0_ticket n)
      (by unfold buyer170 g170_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g170_0 ⟨145552354456742107484912,239299329230617529590083⟩ ⟨16172483828526900831658,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g170_1 n) :=
    cheap (x:=buyer170 n) low (g170_1_ticket n)
      (by unfold buyer170 g170_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g170_1 ⟨199660294179344454712,328256967394537077627⟩ ⟨145552354456742107484912,239299329230617529590083⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g170_2 n) :=
    cheap (x:=buyer170 n) low (g170_2_ticket n)
      (by unfold buyer170 g170_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g170_2 ⟨106107666398964996356325797,174449211009120179071170507⟩ ⟨199660294179344454712,328256967394537077627⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g170_3 n) :=
    cheap (x:=buyer170 n) low (g170_3_ticket n)
      (by unfold buyer170 g170_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g170_3 ⟨48517451485580702494955,79766443076872509863361⟩ ⟨106107666398964996356325797,174449211009120179071170507⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g170_4 n) :=
    cheap (x:=buyer170 n) low (g170_4_ticket n)
      (by unfold buyer170 g170_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g170_4 ⟨3929913570332036902090508,6461081889226673298932241⟩ ⟨48517451485580702494955,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g170_5 n) :=
    cheap (x:=buyer170 n) low (g170_5_ticket n)
      (by unfold buyer170 g170_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g170_5 ⟨3929913570332036902092590,6461081889226673298932241⟩ ⟨3929913570332036902090508,6461081889226673298932241⟩
    99 99 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b170 ⟨3929913570332036902092590,6461081889226673298932241⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b170) ⟨16172483828526900831658,26588814358957503287787⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b170 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer171 (n : ℕ) : ℕ := 5871868764504211978642+9573589958277615058944*n
private def b171 : Form := ⟨5871868764504211978642,9573589958277615058944⟩
private def g171_0 : Form := ⟨5765771447176386854737711666,9400607173323356462515224576⟩
private theorem g171_0_ticket (n : ℕ) : Ticket (value g171_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g171_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g171_1 : Form := ⟨1476037490477155034812905556018,2406555436370779254403897491456⟩
private theorem g171_1_ticket (n : ℕ) : Ticket (value g171_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g171_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g171_2 : Form := ⟨912163060979076826626036274,1487205431717171627858853888⟩
private theorem g171_2_ticket (n : ℕ) : Ticket (value g171_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g171_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g171_3 : Form := ⟨700541230831931002848928729138,1142173771558787810195599785984⟩
private theorem g171_3_ticket (n : ℕ) : Ticket (value g171_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g171_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g171_4 : Form := ⟨82002082804286390822974392370,133697524242821069689105416192⟩
private theorem g171_4_ticket (n : ℕ) : Ticket (value g171_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g171_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:40195:16. -/
theorem pay171 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer171 n)) : Q P (buyer171 n) := by
  apply transfer inv low (by constructor <;> unfold buyer171 <;> omega) (by unfold buyer171; omega)
  intro budget
  have paid0 : Q P (value g171_0 n) :=
    cheap (x:=buyer171 n) low (g171_0_ticket n)
      (by unfold buyer171 g171_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g171_0 ⟨16307992007175152267486,26588814358957503287787⟩ ⟨5435997335725050755828,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g171_1 n) :=
    cheap (x:=buyer171 n) low (g171_1_ticket n)
      (by unfold buyer171 g171_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g171_1 ⟨16307992007175152267486,26588814358957503287787⟩ ⟨603999703969450083982,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g171_2 n) :=
    cheap (x:=buyer171 n) low (g171_2_ticket n)
      (by unfold buyer171 g171_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g171_2 ⟨603999703969450083982,984770902183611232881⟩ ⟨603999703969450083979,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g171_3 n) :=
    cheap (x:=buyer171 n) low (g171_3_ticket n)
      (by unfold buyer171 g171_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g171_3 ⟨1811999111908350251942,2954312706550833698643⟩ ⟨603999703969450083979,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g171_4 n) :=
    cheap (x:=buyer171 n) low (g171_4_ticket n)
      (by unfold buyer171 g171_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g171_4 ⟨1811999111908350251942,2954312706550833698643⟩ ⟨1320947352581187333665888,2153693963075557766310747⟩
    92 92 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b171 ⟨1320947352581187333665888,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b171) ⟨5435997335725050755828,8862938119652501095929⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b171 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer172 (n : ℕ) : ℕ := 5960686249468701571474+9573589958277615058944*n
private def b172 : Form := ⟨5960686249468701571474,9573589958277615058944⟩
private def g172_0 : Form := ⟨5852984111382023462544249394,9400607173323356462515224576⟩
private theorem g172_0_ticket (n : ℕ) : Ticket (value g172_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g172_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g172_1 : Form := ⟨79015285503657316744377963058,126908196839865312243955531776⟩
private theorem g172_1_ticket (n : ℕ) : Ticket (value g172_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g172_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g172_2 : Form := ⟨83242440695211000356213770546,133697524242821069689105416192⟩
private theorem g172_2_ticket (n : ℕ) : Ticket (value g172_2 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g172_2) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:40803:16. -/
theorem pay172 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer172 n)) : Q P (buyer172 n) := by
  apply transfer inv low (by constructor <;> unfold buyer172 <;> omega) (by unfold buyer172; omega)
  intro budget
  have paid0 : Q P (value g172_0 n) :=
    cheap (x:=buyer172 n) low (g172_0_ticket n)
      (by unfold buyer172 g172_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g172_0 ⟨1839407286432015213014,2954312706550833698643⟩ ⟨5518221859296045639041,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g172_1 n) :=
    cheap (x:=buyer172 n) low (g172_1_ticket n)
      (by unfold buyer172 g172_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g172_1 ⟨16554665577888136917119,26588814358957503287787⟩ ⟨1839407286432015213014,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g172_2 n) :=
    cheap (x:=buyer172 n) low (g172_2_ticket n)
      (by unfold buyer172 g172_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g172_2 ⟨49663996733664410751368,79766443076872509863361⟩ ⟨16554665577888136917119,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b172 ⟨49663996733664410751368,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b172) ⟨5518221859296045639041,8862938119652501095929⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b172 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer173 (n : ℕ) : ℕ := 6222464099890355108242+9573589958277615058944*n
private def b173 : Form := ⟨6222464099890355108242,9573589958277615058944⟩
private def g173_0 : Form := ⟨6110031963777583990816150066,9400607173323356462515224576⟩
private theorem g173_0_ticket (n : ℕ) : Ticket (value g173_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_1 : Form := ⟨1564168182727061501648985786418,2406555436370779254403897491456⟩
private theorem g173_1_ticket (n : ℕ) : Ticket (value g173_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_2 : Form := ⟨1979650356263937213025221812530,3045796724156767493854932762624⟩
private theorem g173_2_ticket (n : ℕ) : Ticket (value g173_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_3 : Form := ⟨1390371717979610223688606408498,2139160387885137115025686659072⟩
private theorem g173_3_ticket (n : ℕ) : Ticket (value g173_3 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_3) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_4 : Form := ⟨4692504548181184504949046606130,7219666309112337763211692474368⟩
private theorem g173_4_ticket (n : ℕ) : Ticket (value g173_4 n) := by
  let r := Row314JointInterior.b41472_6834[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_5 : Form := ⟨695185858989805111844303201842,1069580193942568557512843329536⟩
private theorem g173_5_ticket (n : ℕ) : Ticket (value g173_5 n) := by
  let r := Row314JointInterior.b41472_6834[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_5) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_6 : Form := ⟨2085557576969415335532909612850,3208740581827705672538529988608⟩
private theorem g173_6_ticket (n : ℕ) : Ticket (value g173_6 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_6) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_7 : Form := ⟨2639533808351916284033836325170,4061062298875689991806577016832⟩
private theorem g173_7_ticket (n : ℕ) : Ticket (value g173_7 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_7) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g173_8 : Form := ⟨86898232373725638980534405170,133697524242821069689105416192⟩
private theorem g173_8_ticket (n : ℕ) : Ticket (value g173_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g173_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:42595:16. -/
theorem pay173 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer173 n)) : Q P (buyer173 n) := by
  apply transfer inv low (by constructor <;> unfold buyer173 <;> omega) (by unfold buyer173; omega)
  intro budget
  have paid0 : Q P (value g173_0 n) :=
    cheap (x:=buyer173 n) low (g173_0_ticket n)
      (by unfold buyer173 g173_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g173_0 ⟨640063091500588190654,984770902183611232881⟩ ⟨51845110411547643442946,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g173_1 n) :=
    cheap (x:=buyer173 n) low (g173_1_ticket n)
      (by unfold buyer173 g173_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g173_1 ⟨640063091500588190654,984770902183611232881⟩ ⟨23706040425947710765,36472996377170786403⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g173_2 n) :=
    cheap (x:=buyer173 n) low (g173_2_ticket n)
      (by unfold buyer173 g173_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g173_2 ⟨5760567823505293715885,8862938119652501095929⟩ ⟨23706040425947710765,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g173_3 n) :=
    cheap (x:=buyer173 n) low (g173_3_ticket n)
      (by unfold buyer173 g173_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g173_3 ⟨5760567823505293715885,8862938119652501095929⟩ ⟨1399817981111786372959346,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g173_4 n) :=
    cheap (x:=buyer173 n) low (g173_4_ticket n)
      (by unfold buyer173 g173_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g173_4 ⟨1399817981111786372959346,2153693963075557766310747⟩ ⟨113385256470054696209706985,174449211009120179071170507⟩
    93 93 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g173_5 n) :=
    cheap (x:=buyer173 n) low (g173_5_ticket n)
      (by unfold buyer173 g173_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g173_5 ⟨51845110411547643442940,79766443076872509863361⟩ ⟨113385256470054696209706985,174449211009120179071170507⟩
    95 95 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g173_6 n) :=
    cheap (x:=buyer173 n) low (g173_6_ticket n)
      (by unfold buyer173 g173_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g173_6 ⟨51845110411547643442939,79766443076872509863361⟩ ⟨51845110411547643442940,79766443076872509863361⟩
    95 95 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g173_7 n) :=
    cheap (x:=buyer173 n) low (g173_7_ticket n)
      (by unfold buyer173 g173_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g173_7 ⟨51845110411547643442939,79766443076872509863361⟩ ⟨17281703470515881147648,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g173_8 n) :=
    cheap (x:=buyer173 n) low (g173_8_ticket n)
      (by unfold buyer173 g173_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g173_8 ⟨17281703470515881147648,26588814358957503287787⟩ ⟨155535331234642930328833,239299329230617529590083⟩
    92 92 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b173 ⟨155535331234642930328833,239299329230617529590083⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b173) ⟨51845110411547643442946,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b173 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.trans (edge8))))))))).symm.trans hi.symm)


abbrev buyer174 (n : ℕ) : ℕ := 6470218136896562919826+9573589958277615058944*n
private def b174 : Form := ⟨6470218136896562919826,9573589958277615058944⟩
private def g174_0 : Form := ⟨6353309395509096633644913202,9400607173323356462515224576⟩
private theorem g174_0_ticket (n : ℕ) : Ticket (value g174_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g174_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g174_1 : Form := ⟨1626447205250328738213149149234,2406555436370779254403897491456⟩
private theorem g174_1_ticket (n : ℕ) : Ticket (value g174_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g174_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g174_2 : Form := ⟨2058472244144947309301741068594,3045796724156767493854932762624⟩
private theorem g174_2_ticket (n : ℕ) : Ticket (value g174_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g174_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g174_3 : Form := ⟨90358178069462707678543480882,133697524242821069689105416192⟩
private theorem g174_3_ticket (n : ℕ) : Ticket (value g174_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g174_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:44291:16. -/
theorem pay174 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer174 n)) : Q P (buyer174 n) := by
  apply transfer inv low (by constructor <;> unfold buyer174 <;> omega) (by unfold buyer174; omega)
  intro budget
  have paid0 : Q P (value g174_0 n) :=
    cheap (x:=buyer174 n) low (g174_0_ticket n)
      (by unfold buyer174 g174_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g174_0 ⟨665547885355925786036,984770902183611232881⟩ ⟨5989930968203332074323,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g174_1 n) :=
    cheap (x:=buyer174 n) low (g174_1_ticket n)
      (by unfold buyer174 g174_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g174_1 ⟨665547885355925786036,984770902183611232881⟩ ⟨221849295118641928679,328256967394537077627⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g174_2 n) :=
    cheap (x:=buyer174 n) low (g174_2_ticket n)
      (by unfold buyer174 g174_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g174_2 ⟨17969792904609996222965,26588814358957503287787⟩ ⟨221849295118641928679,328256967394537077627⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g174_3 n) :=
    cheap (x:=buyer174 n) low (g174_3_ticket n)
      (by unfold buyer174 g174_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g174_3 ⟨17969792904609996222965,26588814358957503287787⟩ ⟨4366659675820229082180928,6461081889226673298932241⟩
    92 92 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b174 ⟨4366659675820229082180928,6461081889226673298932241⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b174) ⟨5989930968203332074323,8862938119652501095929⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b174 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer175 (n : ℕ) : ℕ := 7026496069042576685458+9573589958277615058944*n
private def b175 : Form := ⟨7026496069042576685458,9573589958277615058944⟩
private def g175_0 : Form := ⟨331177731928783812298689702706,451229144319521110200730779648⟩
private theorem g175_0_ticket (n : ℕ) : Ticket (value g175_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g175_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g175_1 : Form := ⟨34928901414363917703380373298,47590573814949492091483324416⟩
private theorem g175_1_ticket (n : ℕ) : Ticket (value g175_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g175_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨308433297955229703614,420239888429195722752⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g175_2 : Form := ⟨1886160676375651555982531874610,2569890986007272572940099518464⟩
private theorem g175_2_ticket (n : ℕ) : Ticket (value g175_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g175_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g175_3 : Form := ⟨4186740709815736096220806681138,5704427701027032306735164424192⟩
private theorem g175_3_ticket (n : ℕ) : Ticket (value g175_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g175_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:48099:16. -/
theorem pay175 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer175 n)) : Q P (buyer175 n) := by
  apply transfer inv low (by constructor <;> unfold buyer175 <;> omega) (by unfold buyer175; omega)
  intro budget
  have paid0 : Q P (value g175_0 n) :=
    cheap (x:=buyer175 n) low (g175_0_ticket n)
      (by unfold buyer175 g175_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g175_0 ⟨6504916142147984237609,8862938119652501095929⟩ ⟨2168305380715994745871,2954312706550833698643⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g175_1 n) :=
    cheap (x:=buyer175 n) low (g175_1_ticket n)
      (by unfold buyer175 g175_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g175_1 ⟨19514748426443952712829,26588814358957503287787⟩ ⟨6504916142147984237609,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g175_2 n) :=
    cheap (x:=buyer175 n) low (g175_2_ticket n)
      (by unfold buyer175 g175_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g175_2 ⟨175632735837995574415423,239299329230617529590083⟩ ⟨19514748426443952712829,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g175_3 n) :=
    cheap (x:=buyer175 n) low (g175_3_ticket n)
      (by unfold buyer175 g175_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g175_3 ⟨526898207513986723246501,717897987691852588770249⟩ ⟨175632735837995574415423,239299329230617529590083⟩
    99 99 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b175 ⟨526898207513986723246501,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b175) ⟨2168305380715994745871,2954312706550833698643⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b175 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths21
