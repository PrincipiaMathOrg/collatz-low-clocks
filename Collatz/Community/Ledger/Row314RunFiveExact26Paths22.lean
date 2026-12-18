import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths22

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


abbrev buyer176 (n : ℕ) : ℕ := 7157384994253403453842+9573589958277615058944*n
private def b176 : Form := ⟨7157384994253403453842,9573589958277615058944⟩
private def g176_0 : Form := ⟨7028060008047443020358652466,9400607173323356462515224576⟩
private theorem g176_0_ticket (n : ℕ) : Ticket (value g176_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g176_1 : Form := ⟨3198548199218036290155426493234,4278320775770274230051373318144⟩
private theorem g176_1_ticket (n : ℕ) : Ticket (value g176_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g176_2 : Form := ⟨2561727872933292980921637668914,3426521314676363430586799357952⟩
private theorem g176_2_ticket (n : ℕ) : Ticket (value g176_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g176_3 : Form := ⟨1707818581955528653947803158834,2284347543117575620391199571968⟩
private theorem g176_3_ticket (n : ℕ) : Ticket (value g176_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g176_4 : Form := ⟨99954631225563634067361105970,133697524242821069689105416192⟩
private theorem g176_4_ticket (n : ℕ) : Ticket (value g176_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:48995:16. -/
theorem pay176 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer176 n)) : Q P (buyer176 n) := by
  apply transfer inv low (by constructor <;> unfold buyer176 <;> omega) (by unfold buyer176; omega)
  intro budget
  have paid0 : Q P (value g176_0 n) :=
    cheap (x:=buyer176 n) low (g176_0_ticket n)
      (by unfold buyer176 g176_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g176_0 ⟨6626089124252608276034,8862938119652501095929⟩ ⟨59634802118273474484290,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g176_1 n) :=
    cheap (x:=buyer176 n) low (g176_1_ticket n)
      (by unfold buyer176 g176_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g176_1 ⟨6626089124252608276034,8862938119652501095929⟩ ⟨178904406354820423452839,239299329230617529590083⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g176_2 n) :=
    cheap (x:=buyer176 n) low (g176_2_ticket n)
      (by unfold buyer176 g176_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g176_2 ⟨178904406354820423452839,239299329230617529590083⟩ ⟨59634802118273474484281,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g176_3 n) :=
    cheap (x:=buyer176 n) low (g176_3_ticket n)
      (by unfold buyer176 g176_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g176_3 ⟨19878267372757824828094,26588814358957503287787⟩ ⟨59634802118273474484281,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g176_4 n) :=
    cheap (x:=buyer176 n) low (g176_4_ticket n)
      (by unfold buyer176 g176_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g176_4 ⟨19878267372757824828094,26588814358957503287787⟩ ⟨536713219064461270358594,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b176 ⟨536713219064461270358594,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b176) ⟨59634802118273474484290,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b176 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer177 (n : ℕ) : ℕ := 7755734366645754395026+9573589958277615058944*n
private def b177 : Form := ⟨7755734366645754395026,9573589958277615058944⟩
private def g177_0 : Form := ⟨7615597956380152799265854002,9400607173323356462515224576⟩
private theorem g177_0_ticket (n : ℕ) : Ticket (value g177_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_1 : Form := ⟨487398269208329779153173308722,601638859092694813600974372864⟩
private theorem g177_1_ticket (n : ℕ) : Ticket (value g177_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_2 : Form := ⟨2081914091325424271499948610354,2569890986007272572940099518464⟩
private theorem g177_2_ticket (n : ℕ) : Ticket (value g177_2 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_2) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_3 : Form := ⟨2081914091325424271499453517618,2569890986007272572940099518464⟩
private theorem g177_3_ticket (n : ℕ) : Ticket (value g177_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_4 : Form := ⟨4621257663604904572710399283762,5704427701027032306735164424192⟩
private theorem g177_4_ticket (n : ℕ) : Ticket (value g177_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:53091:16. -/
theorem pay177 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer177 n)) : Q P (buyer177 n) := by
  apply transfer inv low (by constructor <;> unfold buyer177 <;> omega) (by unfold buyer177; omega)
  intro budget
  have paid0 : Q P (value g177_0 n) :=
    cheap (x:=buyer177 n) low (g177_0_ticket n)
      (by unfold buyer177 g177_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g177_0 ⟨797780306303432177170,984770902183611232881⟩ ⟨193860614431734019052249,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g177_1 n) :=
    cheap (x:=buyer177 n) low (g177_1_ticket n)
      (by unfold buyer177 g177_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g177_1 ⟨797780306303432177170,984770902183611232881⟩ ⟨193860614431734019052219,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g177_2 n) :=
    cheap (x:=buyer177 n) low (g177_2_ticket n)
      (by unfold buyer177 g177_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g177_2 ⟨193860614431734019052219,239299329230617529590083⟩ ⟨2393340918910296531509,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g177_3 n) :=
    cheap (x:=buyer177 n) low (g177_3_ticket n)
      (by unfold buyer177 g177_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g177_3 ⟨1744745529885606171469508,2153693963075557766310747⟩ ⟨2393340918910296531509,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g177_4 n) :=
    cheap (x:=buyer177 n) low (g177_4_ticket n)
      (by unfold buyer177 g177_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g177_4 ⟨581581843295202057156734,717897987691852588770249⟩ ⟨1744745529885606171469508,2153693963075557766310747⟩
    99 99 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b177 ⟨581581843295202057156734,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b177) ⟨193860614431734019052249,239299329230617529590083⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b177 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer178 (n : ℕ) : ℕ := 8204496395940017600914+9573589958277615058944*n
private def b178 : Form := ⟨8204496395940017600914,9573589958277615058944⟩
private def g178_0 : Form := ⟨2320200408277349318433461280562,2707374865917126661204384677888⟩
private theorem g178_0_ticket (n : ℕ) : Ticket (value g178_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_1 : Form := ⟨687466787637733131387689067826,802185145456926418134632497152⟩
private theorem g178_1_ticket (n : ℕ) : Ticket (value g178_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_2 : Form := ⟨2477674947706329570026312000818,2891127359258181644557611958272⟩
private theorem g178_2_ticket (n : ℕ) : Ticket (value g178_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_3 : Form := ⟨3480300612416023977650041723186,4061062298875689991806577016832⟩
private theorem g178_3_ticket (n : ℕ) : Ticket (value g178_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_4 : Form := ⟨2749867150550932525550652149554,3208740581827705672538529988608⟩
private theorem g178_4_ticket (n : ℕ) : Ticket (value g178_4 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_5 : Form := ⟨916622383516977508516884047410,1069580193942568557512843329536⟩
private theorem g178_5_ticket (n : ℕ) : Ticket (value g178_5 n) := by
  let r := Row314JointInterior.b41472_6834[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_5) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_6 : Form := ⟨6187201088739598182488967313714,7219666309112337763211692474368⟩
private theorem g178_6_ticket (n : ℕ) : Ticket (value g178_6 n) := by
  let r := Row314JointInterior.b41472_6834[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_6) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_7 : Form := ⟨114577797939622188564607010866,133697524242821069689105416192⟩
private theorem g178_7_ticket (n : ℕ) : Ticket (value g178_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:56163:16. -/
theorem pay178 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer178 n)) : Q P (buyer178 n) := by
  apply transfer inv low (by constructor <;> unfold buyer178 <;> omega) (by unfold buyer178; omega)
  intro budget
  have paid0 : Q P (value g178_0 n) :=
    cheap (x:=buyer178 n) low (g178_0_ticket n)
      (by unfold buyer178 g178_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g178_0 ⟨22786418943268801750198,26588814358957503287787⟩ ⟨22786418943268801750199,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g178_1 n) :=
    cheap (x:=buyer178 n) low (g178_1_ticket n)
      (by unfold buyer178 g178_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g178_1 ⟨843941442343288953712,984770902183611232881⟩ ⟨22786418943268801750198,26588814358957503287787⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g178_2 n) :=
    cheap (x:=buyer178 n) low (g178_2_ticket n)
      (by unfold buyer178 g178_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g178_2 ⟨205077770489419215751772,239299329230617529590083⟩ ⟨843941442343288953712,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g178_3 n) :=
    cheap (x:=buyer178 n) low (g178_3_ticket n)
      (by unfold buyer178 g178_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g178_3 ⟨1845699934404772941765869,2153693963075557766310747⟩ ⟨205077770489419215751772,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g178_4 n) :=
    cheap (x:=buyer178 n) low (g178_4_ticket n)
      (by unfold buyer178 g178_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g178_4 ⟨1845699934404772941765869,2153693963075557766310747⟩ ⟨205077770489419215751766,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g178_5 n) :=
    cheap (x:=buyer178 n) low (g178_5_ticket n)
      (by unfold buyer178 g178_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g178_5 ⟨205077770489419215751766,239299329230617529590083⟩ ⟨149501694686786608283035253,174449211009120179071170507⟩
    95 95 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g178_6 n) :=
    cheap (x:=buyer178 n) low (g178_6_ticket n)
      (by unfold buyer178 g178_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g178_6 ⟨205077770489419215751763,239299329230617529590083⟩ ⟨149501694686786608283035253,174449211009120179071170507⟩
    93 93 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g178_7 n) :=
    cheap (x:=buyer178 n) low (g178_7_ticket n)
      (by unfold buyer178 g178_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g178_7 ⟨205077770489419215751763,239299329230617529590083⟩ ⟨5537099803214318825298053,6461081889226673298932241⟩
    92 92 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b178 ⟨5537099803214318825298053,6461081889226673298932241⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b178) ⟨22786418943268801750199,26588814358957503287787⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b178 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer179 (n : ℕ) : ℕ := 8802845768332368542098+9573589958277615058944*n
private def b179 : Form := ⟨8802845768332368542098,9573589958277615058944⟩
private def g179_0 : Form := ⟨8643789365962394912353456690,9400607173323356462515224576⟩
private theorem g179_0_ticket (n : ℕ) : Ticket (value g179_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_1 : Form := ⟨2212810077686373097562536282162,2406555436370779254403897491456⟩
private theorem g179_1_ticket (n : ℕ) : Ticket (value g179_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_2 : Form := ⟨590748979479992427291245093170,642472746501818143235024879616⟩
private theorem g179_2_ticket (n : ℕ) : Ticket (value g179_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_3 : Form := ⟨466764625761969325267156617010,507632787359461248975822127104⟩
private theorem g179_3_ticket (n : ℕ) : Ticket (value g179_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_4 : Form := ⟨2658370407659965922810721287986,2891127359258181644557611958272⟩
private theorem g179_4_ticket (n : ℕ) : Ticket (value g179_4 n) := by
  let r := Row314JointInterior.b41472_34660[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_4) (r:=r) .b41472_34660Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_5 : Form := ⟨498444451436243610527010165298,542086379860909058354552242176⟩
private theorem g179_5_ticket (n : ℕ) : Ticket (value g179_5 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_5) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_6 : Form := ⟨2838796914820481188079610866482,3087351335301583621409910816768⟩
private theorem g179_6_ticket (n : ℕ) : Ticket (value g179_6 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_7 : Form := ⟨280375003932887030921443035442,304923588671761345324435636224⟩
private theorem g179_7_ticket (n : ℕ) : Ticket (value g179_7 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_7) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_8 : Form := ⟨19448526073415388552799324210,21151366139977552040659255296⟩
private theorem g179_8_ticket (n : ℕ) : Ticket (value g179_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_9 : Form := ⟨122933893204798505420166940978,133697524242821069689105416192⟩
private theorem g179_9_ticket (n : ℕ) : Ticket (value g179_9 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_9) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:60259:16. -/
theorem pay179 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer179 n)) : Q P (buyer179 n) := by
  apply transfer inv low (by constructor <;> unfold buyer179 <;> omega) (by unfold buyer179; omega)
  intro budget
  have paid0 : Q P (value g179_0 n) :=
    cheap (x:=buyer179 n) low (g179_0_ticket n)
      (by unfold buyer179 g179_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g179_0 ⟨100609958192196072863,109418989131512359209⟩ ⟨8149406613567881901895,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g179_1 n) :=
    cheap (x:=buyer179 n) low (g179_1_ticket n)
      (by unfold buyer179 g179_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g179_1 ⟨100609958192196072863,109418989131512359209⟩ ⟨905489623729764655769,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g179_2 n) :=
    cheap (x:=buyer179 n) low (g179_2_ticket n)
      (by unfold buyer179 g179_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g179_2 ⟨17822752263872957719439257,19383245667680019896796723⟩ ⟨905489623729764655769,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g179_3 n) :=
    cheap (x:=buyer179 n) low (g179_3_ticket n)
      (by unfold buyer179 g179_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g179_3 ⟨73344659522110937117045,79766443076872509863361⟩ ⟨17822752263872957719439257,19383245667680019896796723⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g179_4 n) :=
    cheap (x:=buyer179 n) low (g179_4_ticket n)
      (by unfold buyer179 g179_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g179_4 ⟨73344659522110937117045,79766443076872509863361⟩ ⟨5940917421290985906480014,6461081889226673298932241⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g179_5 n) :=
    cheap (x:=buyer179 n) low (g179_5_ticket n)
      (by unfold buyer179 g179_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g179_5 ⟨5940917421290985906480014,6461081889226673298932241⟩ ⟨24448219840703645705681,26588814358957503287787⟩
    75 75 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g179_6 n) :=
    cheap (x:=buyer179 n) low (g179_6_ticket n)
      (by unfold buyer179 g179_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g179_6 ⟨24448219840703645705681,26588814358957503287787⟩ ⟨53468256791618873158320076,58149737003040059690390169⟩
    68 68 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g179_7 n) :=
    cheap (x:=buyer179 n) low (g179_7_ticket n)
      (by unfold buyer179 g179_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g179_7 ⟨73344659522110937117039,79766443076872509863361⟩ ⟨53468256791618873158320076,58149737003040059690390169⟩
    71 71 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g179_8 n) :=
    cheap (x:=buyer179 n) low (g179_8_ticket n)
      (by unfold buyer179 g179_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g179_8 ⟨73344659522110937117041,79766443076872509863361⟩ ⟨73344659522110937117039,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g179_9 n) :=
    cheap (x:=buyer179 n) low (g179_9_ticket n)
      (by unfold buyer179 g179_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g179_9 ⟨5940917421290985906481319,6461081889226673298932241⟩ ⟨73344659522110937117041,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b179 ⟨5940917421290985906481319,6461081889226673298932241⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b179) ⟨8149406613567881901895,8862938119652501095929⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b179 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer180 (n : ℕ) : ℕ := 9461964998858317625746+9573589958277615058944*n
private def b180 : Form := ⟨9461964998858317625746,9573589958277615058944⟩
private def g180_0 : Form := ⟨2818957960434011561736483202354,2852213850513516153367582212096⟩
private theorem g180_0_ticket (n : ℕ) : Ticket (value g180_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_1 : Form := ⟨6342655410976526013906984028978,6417481163655411345077059977216⟩
private theorem g180_1_ticket (n : ℕ) : Ticket (value g180_1 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_2 : Form := ⟨132138654395344291956388923442,133697524242821069689105416192⟩
private theorem g180_2_ticket (n : ℕ) : Ticket (value g180_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:64771:16. -/
theorem pay180 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer180 n)) : Q P (buyer180 n) := by
  apply transfer inv low (by constructor <;> unfold buyer180 <;> omega) (by unfold buyer180; omega)
  intro budget
  have paid0 : Q P (value g180_0 n) :=
    cheap (x:=buyer180 n) low (g180_0_ticket n)
      (by unfold buyer180 g180_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g180_0 ⟨2919866376864912888934,2954312706550833698643⟩ ⟨8759599130594738666801,8862938119652501095929⟩
    98 98 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g180_1 n) :=
    cheap (x:=buyer180 n) low (g180_1_ticket n)
      (by unfold buyer180 g180_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g180_1 ⟨2919866376864912888934,2954312706550833698643⟩ ⟨26278797391784216000399,26588814358957503287787⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g180_2 n) :=
    cheap (x:=buyer180 n) low (g180_2_ticket n)
      (by unfold buyer180 g180_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g180_2 ⟨26278797391784216000399,26588814358957503287787⟩ ⟨19157243298610693464291761,19383245667680019896796723⟩
    92 92 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b180 ⟨19157243298610693464291761,19383245667680019896796723⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b180) ⟨8759599130594738666801,8862938119652501095929⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b180 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer181 (n : ℕ) : ℕ := 9550782483822807218578+9573589958277615058944*n
private def b181 : Form := ⟨9550782483822807218578,9573589958277615058944⟩
private def g181_0 : Form := ⟨9378211801378282135987458610,9400607173323356462515224576⟩
private theorem g181_0_ticket (n : ℕ) : Ticket (value g181_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g181_1 : Form := ⟨4268128393160604847668269822770,4278320775770274230051373318144⟩
private theorem g181_1_ticket (n : ℕ) : Ticket (value g181_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g181_2 : Form := ⟨2563768651201787878926217270066,2569890986007272572940099518464⟩
private theorem g181_2_ticket (n : ℕ) : Ticket (value g181_2 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_2) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g181_3 : Form := ⟨9603288884611360907254410547762,9626221745483117017615589965824⟩
private theorem g181_3_ticket (n : ℕ) : Ticket (value g181_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:65379:16. -/
theorem pay181 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer181 n)) : Q P (buyer181 n) := by
  apply transfer inv low (by constructor <;> unfold buyer181 <;> omega) (by unfold buyer181; omega)
  intro budget
  have paid0 : Q P (value g181_0 n) :=
    cheap (x:=buyer181 n) low (g181_0_ticket n)
      (by unfold buyer181 g181_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g181_0 ⟨982424850462859283335,984770902183611232881⟩ ⟨79576412887491601950130,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g181_1 n) :=
    cheap (x:=buyer181 n) low (g181_1_ticket n)
      (by unfold buyer181 g181_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g181_1 ⟨982424850462859283335,984770902183611232881⟩ ⟨716187715987424417551079,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g181_2 n) :=
    cheap (x:=buyer181 n) low (g181_2_ticket n)
      (by unfold buyer181 g181_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g181_2 ⟨716187715987424417551079,717897987691852588770249⟩ ⟨8841823654165733550014,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g181_3 n) :=
    cheap (x:=buyer181 n) low (g181_3_ticket n)
      (by unfold buyer181 g181_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g181_3 ⟨716187715987424417551156,717897987691852588770249⟩ ⟨8841823654165733550014,8862938119652501095929⟩
    95 95 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b181 ⟨716187715987424417551156,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b181) ⟨79576412887491601950130,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b181 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer182 (n : ℕ) : ℕ := 1024303927231806306706+19147179916555230117888*n
private def b182 : Form := ⟨1024303927231806306706,19147179916555230117888⟩
private def g182_0 : Form := ⟨289669258839504322530172772146,5414749731834253322408769355776⟩
private theorem g182_0_ticket (n : ℕ) : Ticket (value g182_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g182_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g182_1 : Form := ⟨36208657354938040316274794290,676843716479281665301096169472⟩
private theorem g182_1_ticket (n : ℕ) : Ticket (value g182_1 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g182_1) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g182_2 : Form := ⟨114437238060051090382300252210,2139160387885137115025686659072⟩
private theorem g182_2_ticket (n : ℕ) : Ticket (value g182_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g182_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7011:17. -/
theorem pay182 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer182 n)) : Q P (buyer182 n) := by
  apply transfer inv low (by constructor <;> unfold buyer182 <;> omega) (by unfold buyer182; omega)
  intro budget
  have paid0 : Q P (value g182_0 n) :=
    cheap (x:=buyer182 n) low (g182_0_ticket n)
      (by unfold buyer182 g182_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g182_0 ⟨1422404087025337142179,26588814358957503287787⟩ ⟨4267212261076011426538,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g182_1 n) :=
    cheap (x:=buyer182 n) low (g182_1_ticket n)
      (by unfold buyer182 g182_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g182_1 ⟨4267212261076011426536,79766443076872509863361⟩ ⟨1422404087025337142179,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g182_2 n) :=
    cheap (x:=buyer182 n) low (g182_2_ticket n)
      (by unfold buyer182 g182_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g182_2 ⟨4267212261076011426536,79766443076872509863361⟩ ⟨345644193147156925549436,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b182 ⟨345644193147156925549436,6461081889226673298932241⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b182) ⟨4267212261076011426538,79766443076872509863361⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b182 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2))).symm.trans hi.symm)


abbrev buyer183 (n : ℕ) : ℕ := 2370590015114595924370+19147179916555230117888*n
private def b183 : Form := ⟨2370590015114595924370,19147179916555230117888⟩
private def g183_0 : Form := ⟨2327756421385764789101040178,18801214346646712925030449152⟩
private theorem g183_0_ticket (n : ℕ) : Ticket (value g183_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_1 : Form := ⟨1059387811332899175129739834162,8556641551540548460102746636288⟩
private theorem g183_1_ticket (n : ℕ) : Ticket (value g183_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_2 : Form := ⟨636350411696333449221142631218,5139781972014545145880199036928⟩
private theorem g183_2_ticket (n : ℕ) : Ticket (value g183_2 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_2) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_3 : Form := ⟨2383622575499023144042718073394,19252443490966234035231179931648⟩
private theorem g183_3_ticket (n : ℕ) : Ticket (value g183_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:16227:17. -/
theorem pay183 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer183 n)) : Q P (buyer183 n) := by
  apply transfer inv low (by constructor <;> unfold buyer183 <;> omega) (by unfold buyer183; omega)
  intro budget
  have paid0 : Q P (value g183_0 n) :=
    cheap (x:=buyer183 n) low (g183_0_ticket n)
      (by unfold buyer183 g183_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g183_0 ⟨1097310032213178864035,8862938119652501095929⟩ ⟨9875790289918609776305,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g183_1 n) :=
    cheap (x:=buyer183 n) low (g183_1_ticket n)
      (by unfold buyer183 g183_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g183_1 ⟨1097310032213178864035,8862938119652501095929⟩ ⟨29627370869755829328899,239299329230617529590083⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g183_2 n) :=
    cheap (x:=buyer183 n) low (g183_2_ticket n)
      (by unfold buyer183 g183_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g183_2 ⟨29627370869755829328899,239299329230617529590083⟩ ⟨3291930096639536592101,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g183_3 n) :=
    cheap (x:=buyer183 n) low (g183_3_ticket n)
      (by unfold buyer183 g183_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g183_3 ⟨88882112609267487986735,717897987691852588770249⟩ ⟨3291930096639536592101,26588814358957503287787⟩
    96 96 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b183 ⟨88882112609267487986735,717897987691852588770249⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b183) ⟨9875790289918609776305,79766443076872509863361⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b183 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths22
