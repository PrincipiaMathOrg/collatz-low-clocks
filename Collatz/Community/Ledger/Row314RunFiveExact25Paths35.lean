import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths35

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


abbrev buyer280 (n : ℕ) : ℕ := 5933989875492944214418+9573589958277615058944*n
private def b280 : Form := ⟨5933989875492944214418,9573589958277615058944⟩
private def g280_0 : Form := ⟨5826770107461661472286609970,9400607173323356462515224576⟩
private theorem g280_0_ticket (n : ℕ) : Ticket (value g280_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g280_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g280_1 : Form := ⟨1491653147510185336905423521842,2406555436370779254403897491456⟩
private theorem g280_1_ticket (n : ℕ) : Ticket (value g280_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g280_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g280_2 : Form := ⟨1887873514817578317021650821426,3045796724156767493854932762624⟩
private theorem g280_2_ticket (n : ℕ) : Ticket (value g280_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g280_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g280_3 : Form := ⟨2651827817795885043388416930610,4278320775770274230051373318144⟩
private theorem g280_3_ticket (n : ℕ) : Ticket (value g280_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g280_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g280_4 : Form := ⟨1592893278127331704986502680370,2569890986007272572940099518464⟩
private theorem g280_4_ticket (n : ℕ) : Ticket (value g280_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g280_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g280_5 : Form := ⟨3535770423727846724516772090418,5704427701027032306735164424192⟩
private theorem g280_5_ticket (n : ℕ) : Ticket (value g280_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g280_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:81242:17. -/
theorem pay280 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer280 n)) : Q P (buyer280 n) := by
  apply transfer inv low (by constructor <;> unfold buyer280 <;> omega) (by unfold buyer280; omega)
  intro budget
  have paid0 : Q P (value g280_0 n) :=
    cheap (x:=buyer280 n) low (g280_0_ticket n)
      (by unfold buyer280 g280_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g280_0 ⟨203463228482541205753,328256967394537077627⟩ ⟨49441564521257512997807,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g280_1 n) :=
    cheap (x:=buyer280 n) low (g280_1_ticket n)
      (by unfold buyer280 g280_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g280_1 ⟨203463228482541205753,328256967394537077627⟩ ⟨22607025386949022862,36472996377170786403⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g280_2 n) :=
    cheap (x:=buyer280 n) low (g280_2_ticket n)
      (by unfold buyer280 g280_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g280_2 ⟨610389685447623617257,984770902183611232881⟩ ⟨22607025386949022862,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g280_3 n) :=
    cheap (x:=buyer280 n) low (g280_3_ticket n)
      (by unfold buyer280 g280_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g280_3 ⟨610389685447623617257,984770902183611232881⟩ ⟨16480521507085837665932,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g280_4 n) :=
    cheap (x:=buyer280 n) low (g280_4_ticket n)
      (by unfold buyer280 g280_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g280_4 ⟨36042900535996726975380857,58149737003040059690390169⟩ ⟨16480521507085837665932,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g280_5 n) :=
    cheap (x:=buyer280 n) low (g280_5_ticket n)
      (by unfold buyer280 g280_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g280_5 ⟨1334922242073952850940725,2153693963075557766310747⟩ ⟨36042900535996726975380857,58149737003040059690390169⟩
    99 99 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b280 ⟨1334922242073952850940725,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b280) ⟨49441564521257512997807,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b280 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer281 (n : ℕ) : ℕ := 8327387365062347979154+9573589958277615058944*n
private def b281 : Form := ⟨8327387365062347979154,9573589958277615058944⟩
private def g281_0 : Form := ⟨8176921900792500587915416114,9400607173323356462515224576⟩
private theorem g281_0_ticket (n : ℕ) : Ticket (value g281_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g281_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g281_1 : Form := ⟨2093292006602880150506397894706,2406555436370779254403897491456⟩
private theorem g281_1_ticket (n : ℕ) : Ticket (value g281_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g281_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g281_2 : Form := ⟨2649322695856770190485384012082,3045796724156767493854932762624⟩
private theorem g281_2_ticket (n : ℕ) : Ticket (value g281_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g281_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g281_3 : Form := ⟨3721408011738453600901260260146,4278320775770274230051373318144⟩
private theorem g281_3_ticket (n : ℕ) : Ticket (value g281_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g281_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g281_4 : Form := ⟨4186584013205760301013901953842,4813110872741558508807794982912⟩
private theorem g281_4_ticket (n : ℕ) : Ticket (value g281_4 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g281_4) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g281_5 : Form := ⟨110388445660698757936888713778,126908196839865312243955531776⟩
private theorem g281_5_ticket (n : ℕ) : Ticket (value g281_5 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g281_5) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g281_6 : Form := ⟨8373168026411520602028639031858,9626221745483117017615589965824⟩
private theorem g281_6_ticket (n : ℕ) : Ticket (value g281_6 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g281_6) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:114010:17. -/
theorem pay281 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer281 n)) : Q P (buyer281 n) := by
  apply transfer inv low (by constructor <;> unfold buyer281 <;> omega) (by unfold buyer281; omega)
  intro budget
  have paid0 : Q P (value g281_0 n) :=
    cheap (x:=buyer281 n) low (g281_0_ticket n)
      (by unfold buyer281 g281_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g281_0 ⟨285527470331175475160,328256967394537077627⟩ ⟨69383175290475640463647,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g281_1 n) :=
    cheap (x:=buyer281 n) low (g281_1_ticket n)
      (by unfold buyer281 g281_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g281_1 ⟨285527470331175475160,328256967394537077627⟩ ⟨95175823443725158388,109418989131512359209⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g281_2 n) :=
    cheap (x:=buyer281 n) low (g281_2_ticket n)
      (by unfold buyer281 g281_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g281_2 ⟨285527470331175475159,328256967394537077627⟩ ⟨95175823443725158388,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g281_3 n) :=
    cheap (x:=buyer281 n) low (g281_3_ticket n)
      (by unfold buyer281 g281_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g281_3 ⟨285527470331175475159,328256967394537077627⟩ ⟨208149525871426921390910,239299329230617529590083⟩
    97 97 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g281_4 n) :=
    cheap (x:=buyer281 n) low (g281_4_ticket n)
      (by unfold buyer281 g281_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g281_4 ⟨208149525871426921390910,239299329230617529590083⟩ ⟨208149525871426921390904,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g281_5 n) :=
    cheap (x:=buyer281 n) low (g281_5_ticket n)
      (by unfold buyer281 g281_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g281_5 ⟨208149525871426921390904,239299329230617529590083⟩ ⟨7709241698941737829294,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g281_6 n) :=
    cheap (x:=buyer281 n) low (g281_6_ticket n)
      (by unfold buyer281 g281_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g281_6 ⟨5620037198528526877555235,6461081889226673298932241⟩ ⟨7709241698941737829294,8862938119652501095929⟩
    95 95 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b281 ⟨5620037198528526877555235,6461081889226673298932241⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b281) ⟨69383175290475640463647,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b281 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer282 (n : ℕ) : ℕ := 3540592385923540449682+19147179916555230117888*n
private def b282 : Form := ⟨3540592385923540449682,19147179916555230117888⟩
private def g282_0 : Form := ⟨3476618314130822356657803826,18801214346646712925030449152⟩
private theorem g282_0_ticket (n : ℕ) : Ticket (value g282_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g282_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g282_1 : Form := ⟨890014288417490523304449148978,4813110872741558508807794982912⟩
private theorem g282_1_ticket (n : ℕ) : Ticket (value g282_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g282_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g282_2 : Form := ⟨1126424333778386443557917630770,6091593448313534987709865525248⟩
private theorem g282_2_ticket (n : ℕ) : Ticket (value g282_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g282_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g282_3 : Form := ⟨1582247623853316485875573601074,8556641551540548460102746636288⟩
private theorem g282_3_ticket (n : ℕ) : Ticket (value g282_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g282_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g282_4 : Form := ⟨950420531625513561751477800754,5139781972014545145880199036928⟩
private theorem g282_4_ticket (n : ℕ) : Ticket (value g282_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g282_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g282_5 : Form := ⟨2109663498471088647832980984370,11408855402054064613470328848384⟩
private theorem g282_5_ticket (n : ℕ) : Ticket (value g282_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g282_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:48474:18. -/
theorem pay282 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer282 n)) : Q P (buyer282 n) := by
  apply transfer inv low (by constructor <;> unfold buyer282 <;> omega) (by unfold buyer282; omega)
  intro budget
  have paid0 : Q P (value g282_0 n) :=
    cheap (x:=buyer282 n) low (g282_0_ticket n)
      (by unfold buyer282 g282_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g282_0 ⟨20233164438984489391,109418989131512359209⟩ ⟨44249930628059078297950,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g282_1 n) :=
    cheap (x:=buyer282 n) low (g282_1_ticket n)
      (by unfold buyer282 g282_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g282_1 ⟨20233164438984489391,109418989131512359209⟩ ⟨20233164438984489392,109418989131512359209⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g282_2 n) :=
    cheap (x:=buyer282 n) low (g282_2_ticket n)
      (by unfold buyer282 g282_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g282_2 ⟨546295439852581213556,2954312706550833698643⟩ ⟨20233164438984489392,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g282_3 n) :=
    cheap (x:=buyer282 n) low (g282_3_ticket n)
      (by unfold buyer282 g282_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g282_3 ⟨546295439852581213556,2954312706550833698643⟩ ⟨14749976876019692765978,79766443076872509863361⟩
    98 98 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g282_4 n) :=
    cheap (x:=buyer282 n) low (g282_4_ticket n)
      (by unfold buyer282 g282_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g282_4 ⟨96774598283565204237524917,523347633027360537213511521⟩ ⟨14749976876019692765978,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g282_5 n) :=
    cheap (x:=buyer282 n) low (g282_5_ticket n)
      (by unfold buyer282 g282_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g282_5 ⟨398249375652531704681519,2153693963075557766310747⟩ ⟨96774598283565204237524917,523347633027360537213511521⟩
    100 100 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b282 ⟨398249375652531704681519,2153693963075557766310747⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b282) ⟨44249930628059078297950,239299329230617529590083⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b282 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer283 (n : ℕ) : ℕ := 13114182344201155508626+19147179916555230117888*n
private def b283 : Form := ⟨13114182344201155508626,19147179916555230117888⟩
private def g283_0 : Form := ⟨12877225487454178819173028402,18801214346646712925030449152⟩
private theorem g283_0_ticket (n : ℕ) : Ticket (value g283_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g283_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g283_1 : Form := ⟨3296569724788269777708346640434,4813110872741558508807794982912⟩
private theorem g283_1_ticket (n : ℕ) : Ticket (value g283_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g283_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g283_2 : Form := ⟨2086110528967576968706254606130,3045796724156767493854932762624⟩
private theorem g283_2_ticket (n : ℕ) : Ticket (value g283_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g283_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨18421018820935505131493,26895352859468526256128⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g283_3 : Form := ⟨3520311517632786134691577319218,5139781972014545145880199036928⟩
private theorem g283_3_ticket (n : ℕ) : Ticket (value g283_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g283_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g283_4 : Form := ⟨7814091199498120954568145408562,11408855402054064613470328848384⟩
private theorem g283_4_ticket (n : ℕ) : Ticket (value g283_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g283_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:179546:18. -/
theorem pay283 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer283 n)) : Q P (buyer283 n) := by
  apply transfer inv low (by constructor <;> unfold buyer283 <;> omega) (by unfold buyer283; omega)
  intro budget
  have paid0 : Q P (value g283_0 n) :=
    cheap (x:=buyer283 n) low (g283_0_ticket n)
      (by unfold buyer283 g283_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g283_0 ⟨224827977014222006987,328256967394537077627⟩ ⟨491698785730103529278975,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g283_1 n) :=
    cheap (x:=buyer283 n) low (g283_1_ticket n)
      (by unfold buyer283 g283_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g283_1 ⟨224827977014222006987,328256967394537077627⟩ ⟨24980886334913556332,36472996377170786403⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g283_2 n) :=
    cheap (x:=buyer283 n) low (g283_2_ticket n)
      (by unfold buyer283 g283_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g283_2 ⟨18211066138151982565886,26588814358957503287787⟩ ⟨24980886334913556332,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g283_3 n) :=
    cheap (x:=buyer283 n) low (g283_3_ticket n)
      (by unfold buyer283 g283_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g283_3 ⟨1075345244391736418532842033,1570042899082081611640534563⟩ ⟨18211066138151982565886,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g283_4 n) :=
    cheap (x:=buyer283 n) low (g283_4_ticket n)
      (by unfold buyer283 g283_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g283_4 ⟨4425289071570931763510678,6461081889226673298932241⟩ ⟨1075345244391736418532842033,1570042899082081611640534563⟩
    100 100 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b283 ⟨4425289071570931763510678,6461081889226673298932241⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b283) ⟨491698785730103529278975,717897987691852588770249⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b283 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths35
