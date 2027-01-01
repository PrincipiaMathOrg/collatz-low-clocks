import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths30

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


abbrev buyer240 (n : ℕ) : ℕ := 60859241166466900425106+306354878664883681886208*n
private def b240 : Form := ⟨60859241166466900425106,306354878664883681886208⟩
private def g240_0 : Form := ⟨11473841447214363970038339231538,57757330472898702105693539794944⟩
private theorem g240_0_ticket (n : ℕ) : Ticket (value g240_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g240_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g240_1 : Form := ⟨34421524341643091910115017688114,173271991418696106317080619384832⟩
private theorem g240_1_ticket (n : ℕ) : Ticket (value g240_1 n) := by
  let r := Row314JointInterior.b41472_3762[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g240_1) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g240_2 : Form := ⟨849914181275138071854686799922,4278320775770274230051373318144⟩
private theorem g240_2_ticket (n : ℕ) : Ticket (value g240_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g240_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:416611:21. -/
theorem pay240 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer240 n)) : Q P (buyer240 n) := by
  apply transfer inv low (by constructor <;> unfold buyer240 <;> omega) (by unfold buyer240; omega)
  intro budget
  have paid0 : Q P (value g240_0 n) :=
    cheap (x:=buyer240 n) low (g240_0_ticket n)
      (by unfold buyer240 g240_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g240_0 ⟨47538252539306738390540,239299329230617529590083⟩ ⟨3850598455683845809633595,19383245667680019896796723⟩
    96 96 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g240_1 n) :=
    cheap (x:=buyer240 n) low (g240_1_ticket n)
      (by unfold buyer240 g240_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g240_1 ⟨3850598455683845809633595,19383245667680019896796723⟩ ⟨427844272853760645514844,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g240_2 n) :=
    cheap (x:=buyer240 n) low (g240_2_ticket n)
      (by unfold buyer240 g240_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g240_2 ⟨427844272853760645514844,2153693963075557766310747⟩ ⟨11551795367051537428900889,58149737003040059690390169⟩
    97 97 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b240 ⟨11551795367051537428900889,58149737003040059690390169⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b240) ⟨47538252539306738390540,239299329230617529590083⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b240 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer241 (n : ℕ) : ℕ := 99153600999577360660882+306354878664883681886208*n
private def b241 : Form := ⟨99153600999577360660882,306354878664883681886208⟩
private def g241_0 : Form := ⟨28040261634490052599875115720498,86635995709348053158540309692416⟩
private theorem g241_0_ticket (n : ℕ) : Ticket (value g241_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_1 : Form := ⟨8308225669478534103666697790770,25669924654621645380308239908864⟩
private theorem g241_1_ticket (n : ℕ) : Ticket (value g241_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_2 : Form := ⟨29943384860659055193323625604402,92516075496261812625843582664704⟩
private theorem g241_2_ticket (n : ℕ) : Ticket (value g241_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_3 : Form := ⟨42060392451735078899812523383090,129953993564022079737810464538624⟩
private theorem g241_3_ticket (n : ℕ) : Ticket (value g241_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_4 : Form := ⟨33232902677914136414666687041330,102679698618486581521232959635456⟩
private theorem g241_4_ticket (n : ℕ) : Ticket (value g241_4 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_5 : Form := ⟨1384704278246422350611108464690,4278320775770274230051373318144⟩
private theorem g241_5_ticket (n : ℕ) : Ticket (value g241_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:678755:21. -/
theorem pay241 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer241 n)) : Q P (buyer241 n) := by
  apply transfer inv low (by constructor <;> unfold buyer241 <;> omega) (by unfold buyer241; omega)
  intro budget
  have paid0 : Q P (value g241_0 n) :=
    cheap (x:=buyer241 n) low (g241_0_ticket n)
      (by unfold buyer241 g241_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g241_0 ⟨232352006079401788767898,717897987691852588770249⟩ ⟨25816889564377976529767,79766443076872509863361⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g241_1 n) :=
    cheap (x:=buyer241 n) low (g241_1_ticket n)
      (by unfold buyer241 g241_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g241_1 ⟨8605629854792658843257,26588814358957503287787⟩ ⟨232352006079401788767898,717897987691852588770249⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g241_2 n) :=
    cheap (x:=buyer241 n) low (g241_2_ticket n)
      (by unfold buyer241 g241_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g241_2 ⟨77450668693133929589299,239299329230617529590083⟩ ⟨8605629854792658843257,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g241_3 n) :=
    cheap (x:=buyer241 n) low (g241_3_ticket n)
      (by unfold buyer241 g241_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g241_3 ⟨18820512492431544890199535,58149737003040059690390169⟩ ⟨77450668693133929589299,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g241_4 n) :=
    cheap (x:=buyer241 n) low (g241_4_ticket n)
      (by unfold buyer241 g241_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g241_4 ⟨18820512492431544890199535,58149737003040059690390169⟩ ⟨232352006079401788767896,717897987691852588770249⟩
    100 100 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g241_5 n) :=
    cheap (x:=buyer241 n) low (g241_5_ticket n)
      (by unfold buyer241 g241_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g241_5 ⟨232352006079401788767896,717897987691852588770249⟩ ⟨6273504164143848296733220,19383245667680019896796723⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b241 ⟨6273504164143848296733220,19383245667680019896796723⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b241) ⟨25816889564377976529767,79766443076872509863361⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b241 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer242 (n : ℕ) : ℕ := 159287712925008630249874+306354878664883681886208*n
private def b242 : Form := ⟨159287712925008630249874,306354878664883681886208⟩
private def g242_0 : Form := ⟨10010213335784889875681095804210,19252443490966234035231179931648⟩
private theorem g242_0_ticket (n : ℕ) : Ticket (value g242_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g242_1 : Form := ⟨42758469854221785465066966208306,82236511552232722334083184590848⟩
private theorem g242_1_ticket (n : ℕ) : Ticket (value g242_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g242_2 : Form := ⟨94911652368923400302752923685426,182541686432865033815525261574144⟩
private theorem g242_2_ticket (n : ℕ) : Ticket (value g242_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1090403:21. -/
theorem pay242 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer242 n)) : Q P (buyer242 n) := by
  apply transfer inv low (by constructor <;> unfold buyer242 <;> omega) (by unfold buyer242; omega)
  intro budget
  have paid0 : Q P (value g242_0 n) :=
    cheap (x:=buyer242 n) low (g242_0_ticket n)
      (by unfold buyer242 g242_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g242_0 ⟨13824723298298965640956,26588814358957503287787⟩ ⟨373267529054072072305805,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g242_1 n) :=
    cheap (x:=buyer242 n) low (g242_1_ticket n)
      (by unfold buyer242 g242_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g242_1 ⟨90704009560139513570309402,174449211009120179071170507⟩ ⟨373267529054072072305805,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g242_2 n) :=
    cheap (x:=buyer242 n) low (g242_2_ticket n)
      (by unfold buyer242 g242_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g242_2 ⟨3359407761486648650752267,6461081889226673298932241⟩ ⟨90704009560139513570309402,174449211009120179071170507⟩
    104 104 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b242 ⟨3359407761486648650752267,6461081889226673298932241⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b242) ⟨13824723298298965640956,26588814358957503287787⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b242 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer243 (n : ℕ) : ℕ := 171016295544793071745426+306354878664883681886208*n
private def b243 : Form := ⟨171016295544793071745426,306354878664883681886208⟩
private def g243_0 : Form := ⟨167926245187004285833125335602,300819429546347406800487186432⟩
private theorem g243_0_ticket (n : ℕ) : Ticket (value g243_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g243_1 : Form := ⟨42989118767873097173280137283634,77009773963864936140924719726592⟩
private theorem g243_1_ticket (n : ℕ) : Ticket (value g243_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g243_2 : Form := ⟨108816206881178777219866112594482,194930990346033119606715696807936⟩
private theorem g243_2_ticket (n : ℕ) : Ticket (value g243_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g243_3 : Form := ⟨45906837277997296639630789300018,82236511552232722334083184590848⟩
private theorem g243_3_ticket (n : ℕ) : Ticket (value g243_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g243_4 : Form := ⟨101900133375699193299627204710962,182541686432865033815525261574144⟩
private theorem g243_4_ticket (n : ℕ) : Ticket (value g243_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1170691:21. -/
theorem pay243 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer243 n)) : Q P (buyer243 n) := by
  apply transfer inv low (by constructor <;> unfold buyer243 <;> omega) (by unfold buyer243; omega)
  intro budget
  have paid0 : Q P (value g243_0 n) :=
    cheap (x:=buyer243 n) low (g243_0_ticket n)
      (by unfold buyer243 g243_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g243_0 ⟨133583917415397773619887,239299329230617529590083⟩ ⟨1649184165622194736048,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g243_1 n) :=
    cheap (x:=buyer243 n) low (g243_1_ticket n)
      (by unfold buyer243 g243_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g243_1 ⟨133583917415397773619887,239299329230617529590083⟩ ⟨14842657490599752624433,26588814358957503287787⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g243_2 n) :=
    cheap (x:=buyer243 n) low (g243_2_ticket n)
      (by unfold buyer243 g243_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g243_2 ⟨14842657490599752624433,26588814358957503287787⟩ ⟨1202255256738579962578931,2153693963075557766310747⟩
    93 93 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g243_3 n) :=
    cheap (x:=buyer243 n) low (g243_3_ticket n)
      (by unfold buyer243 g243_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g243_3 ⟨876444082162424792720035910,1570042899082081611640534563⟩ ⟨1202255256738579962578931,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g243_4 n) :=
    cheap (x:=buyer243 n) low (g243_4_ticket n)
      (by unfold buyer243 g243_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g243_4 ⟨32460891931941658989631544,58149737003040059690390169⟩ ⟨876444082162424792720035910,1570042899082081611640534563⟩
    104 104 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b243 ⟨32460891931941658989631544,58149737003040059690390169⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b243) ⟨1649184165622194736048,2954312706550833698643⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b243 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer244 (n : ℕ) : ℕ := 252331040332019201603986+306354878664883681886208*n
private def b244 : Form := ⟨252331040332019201603986,306354878664883681886208⟩
private def g244_0 : Form := ⟨11893043248194013196524055128882,14439332618224675526423384948736⟩
private theorem g244_0_ticket (n : ℕ) : Ticket (value g244_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g244_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g244_1 : Form := ⟨3523864666131559465636795123762,4278320775770274230051373318144⟩
private theorem g244_1_ticket (n : ℕ) : Ticket (value g244_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g244_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1727331:21. -/
theorem pay244 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer244 n)) : Q P (buyer244 n) := by
  apply transfer inv low (by constructor <;> unfold buyer244 <;> omega) (by unfold buyer244; omega)
  intro budget
  have paid0 : Q P (value g244_0 n) :=
    cheap (x:=buyer244 n) low (g244_0_ticket n)
      (by unfold buyer244 g244_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g244_0 ⟨197100333308442694384340,239299329230617529590083⟩ ⟨21900037034271410487149,26588814358957503287787⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g244_1 n) :=
    cheap (x:=buyer244 n) low (g244_1_ticket n)
      (by unfold buyer244 g244_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g244_1 ⟨197100333308442694384340,239299329230617529590083⟩ ⟨47895380993951574735394745,58149737003040059690390169⟩
    97 97 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b244 ⟨47895380993951574735394745,58149737003040059690390169⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b244) ⟨21900037034271410487149,26588814358957503287787⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b244 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1)).symm.trans hi.symm)


abbrev buyer245 (n : ℕ) : ℕ := 214036680498908741368210+612709757329767363772416*n
private def b245 : Form := ⟨214036680498908741368210,612709757329767363772416⟩
private def g245_0 : Form := ⟨210169305644081849077523583538,601638859092694813600974372864⟩
private theorem g245_0_ticket (n : ℕ) : Ticket (value g245_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_1 : Form := ⟨22698285009560839700372603572786,64976996782011039868905232269312⟩
private theorem g245_1_ticket (n : ℕ) : Ticket (value g245_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_2 : Form := ⟨757463826231530096812667324722,2168345519443636233418208968704⟩
private theorem g245_2_ticket (n : ℕ) : Ticket (value g245_2 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_2) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_3 : Form := ⟨193910739515271704784042833252914,555096452977570875755061495988224⟩
private theorem g245_3_ticket (n : ℕ) : Ticket (value g245_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_4 : Form := ⟨145433054636453778588032095185202,416322339733178156816296121991168⟩
private theorem g245_4_ticket (n : ℕ) : Ticket (value g245_4 n) := by
  let r := Row314JointInterior.b13824_178[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_4) (r:=r) .b13824_178Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_5 : Form := ⟨161410026734654860091538722446642,462058643783189616845548318359552⟩
private theorem g245_5_ticket (n : ℕ) : Ticket (value g245_5 n) := by
  let r := Row314JointInterior.b41472_31204[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_6 : Form := ⟨57455033930450875491568160329522,164473023104465444668166369181696⟩
private theorem g245_6_ticket (n : ℕ) : Ticket (value g245_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_7 : Form := ⟨127533848284171741306894645236274,365083372865730067631050523148288⟩
private theorem g245_7_ticket (n : ℕ) : Ticket (value g245_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1465187:22. -/
theorem pay245 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer245 n)) : Q P (buyer245 n) := by
  apply transfer inv low (by constructor <;> unfold buyer245 <;> omega) (by unfold buyer245; omega)
  intro budget
  have paid0 : Q P (value g245_0 n) :=
    cheap (x:=buyer245 n) low (g245_0_ticket n)
      (by unfold buyer245 g245_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g245_0 ⟨83593958577307751592796,239299329230617529590083⟩ ⟨83593958577307751592791,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g245_1 n) :=
    cheap (x:=buyer245 n) low (g245_1_ticket n)
      (by unfold buyer245 g245_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g245_1 ⟨38223117776546754272,109418989131512359209⟩ ⟨83593958577307751592796,239299329230617529590083⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g245_2 n) :=
    cheap (x:=buyer245 n) low (g245_2_ticket n)
      (by unfold buyer245 g245_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g245_2 ⟨38223117776546754272,109418989131512359209⟩ ⟨182819987408572052733429518,523347633027360537213511521⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g245_3 n) :=
    cheap (x:=buyer245 n) low (g245_3_ticket n)
      (by unfold buyer245 g245_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g245_3 ⟨6771110644761927879015911,19383245667680019896796723⟩ ⟨182819987408572052733429518,523347633027360537213511521⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g245_4 n) :=
    cheap (x:=buyer245 n) low (g245_4_ticket n)
      (by unfold buyer245 g245_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g245_4 ⟨20313331934285783637047720,58149737003040059690390169⟩ ⟨6771110644761927879015911,19383245667680019896796723⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g245_5 n) :=
    cheap (x:=buyer245 n) low (g245_5_ticket n)
      (by unfold buyer245 g245_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g245_5 ⟨250781875731923254778368,717897987691852588770249⟩ ⟨20313331934285783637047720,58149737003040059690390169⟩
    99 99 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g245_6 n) :=
    cheap (x:=buyer245 n) low (g245_6_ticket n)
      (by unfold buyer245 g245_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g245_6 ⟨182819987408572052733429245,523347633027360537213511521⟩ ⟨250781875731923254778368,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g245_7 n) :=
    cheap (x:=buyer245 n) low (g245_7_ticket n)
      (by unfold buyer245 g245_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g245_7 ⟨20313331934285783637047987,58149737003040059690390169⟩ ⟨182819987408572052733429245,523347633027360537213511521⟩
    105 105 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b245 ⟨20313331934285783637047987,58149737003040059690390169⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b245) ⟨83593958577307751592791,239299329230617529590083⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b245 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer246 (n : ℕ) : ℕ := 596980278830013343725970+612709757329767363772416*n
private def b246 : Form := ⟨596980278830013343725970,612709757329767363772416⟩
private def g246_0 : Form := ⟨112549169774787092655002033872690,115514660945797404211387079589888⟩
private theorem g246_0_ticket (n : ℕ) : Ticket (value g246_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g246_1 : Form := ⟨337647509324361277965006101611570,346543982837392212634161238769664⟩
private theorem g246_1_ticket (n : ℕ) : Ticket (value g246_1 n) := by
  let r := Row314JointInterior.b41472_3762[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_1) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g246_2 : Form := ⟨8336975538873117974444590106674,8556641551540548460102746636288⟩
private theorem g246_2_ticket (n : ℕ) : Ticket (value g246_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4086627:22. -/
theorem pay246 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer246 n)) : Q P (buyer246 n) := by
  apply transfer inv low (by constructor <;> unfold buyer246 <;> omega) (by unfold buyer246; omega)
  intro budget
  have paid0 : Q P (value g246_0 n) :=
    cheap (x:=buyer246 n) low (g246_0_ticket n)
      (by unfold buyer246 g246_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g246_0 ⟨699468118039331122759778,717897987691852588770249⟩ ⟨18885639187061940314513930,19383245667680019896796723⟩
    97 97 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g246_1 n) :=
    cheap (x:=buyer246 n) low (g246_1_ticket n)
      (by unfold buyer246 g246_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g246_1 ⟨18885639187061940314513930,19383245667680019896796723⟩ ⟨6295213062353980104837977,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g246_2 n) :=
    cheap (x:=buyer246 n) low (g246_2_ticket n)
      (by unfold buyer246 g246_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g246_2 ⟨6295213062353980104837977,6461081889226673298932241⟩ ⟨169970752683557462830625527,174449211009120179071170507⟩
    98 98 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b246 ⟨169970752683557462830625527,174449211009120179071170507⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b246) ⟨699468118039331122759778,717897987691852588770249⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b246 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer247 (n : ℕ) : ℕ := 290625400165129661839762+1225419514659534727544832*n
private def b247 : Form := ⟨290625400165129661839762,1225419514659534727544832⟩
private def g247_0 : Form := ⟨285374163030668700777645380146,1203277718185389627201948745728⟩
private theorem g247_0_ticket (n : ℕ) : Ticket (value g247_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_1 : Form := ⟨109583678603776781098615881634354,462058643783189616845548318359552⟩
private theorem g247_1_ticket (n : ℕ) : Ticket (value g247_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_2 : Form := ⟨131648898068734032126712628052274,555096452977570875755061495988224⟩
private theorem g247_2_ticket (n : ℕ) : Ticket (value g247_2 n) := by
  let r := Row314JointInterior.b41472_29874[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_2) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_3 : Form := ⟨138691843232904988577935937371954,584792971038099358820147090423808⟩
private theorem g247_3_ticket (n : ℕ) : Ticket (value g247_3 n) := by
  let r := Row314JointInterior.b41472_29874[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_3) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_4 : Form := ⟨78014161818509056075088956477234,328946046208930889336332738363392⟩
private theorem g247_4_ticket (n : ℕ) : Ticket (value g247_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_5 : Form := ⟨173169269892387999760775960629810,730166745731460135262101046296576⟩
private theorem g247_5_ticket (n : ℕ) : Ticket (value g247_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1989475:23. -/
theorem pay247 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer247 n)) : Q P (buyer247 n) := by
  apply transfer inv low (by constructor <;> unfold buyer247 <;> omega) (by unfold buyer247; omega)
  intro budget
  have paid0 : Q P (value g247_0 n) :=
    cheap (x:=buyer247 n) low (g247_0_ticket n)
      (by unfold buyer247 g247_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g247_0 ⟨170259562096702414187336,717897987691852588770249⟩ ⟨170259562096702414187327,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g247_1 n) :=
    cheap (x:=buyer247 n) low (g247_1_ticket n)
      (by unfold buyer247 g247_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g247_1 ⟨1532336058870321727685915,6461081889226673298932241⟩ ⟨170259562096702414187336,717897987691852588770249⟩
    99 99 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g247_2 n) :=
    cheap (x:=buyer247 n) low (g247_2_ticket n)
      (by unfold buyer247 g247_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g247_2 ⟨1532336058870321727685915,6461081889226673298932241⟩ ⟨90482911940233627698125586503,381520424476945831628649898809⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g247_3 n) :=
    cheap (x:=buyer247 n) low (g247_3_ticket n)
      (by unfold buyer247 g247_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g247_3 ⟨4597008176610965183057765,19383245667680019896796723⟩ ⟨90482911940233627698125586503,381520424476945831628649898809⟩
    93 93 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g247_4 n) :=
    cheap (x:=buyer247 n) low (g247_4_ticket n)
      (by unfold buyer247 g247_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g247_4 ⟨41373073589498686647519698,174449211009120179071170507⟩ ⟨4597008176610965183057765,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g247_5 n) :=
    cheap (x:=buyer247 n) low (g247_5_ticket n)
      (by unfold buyer247 g247_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g247_5 ⟨372357662305488179827681232,1570042899082081611640534563⟩ ⟨41373073589498686647519698,174449211009120179071170507⟩
    106 106 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b247 ⟨372357662305488179827681232,1570042899082081611640534563⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b247) ⟨170259562096702414187327,717897987691852588770249⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b247 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths30
