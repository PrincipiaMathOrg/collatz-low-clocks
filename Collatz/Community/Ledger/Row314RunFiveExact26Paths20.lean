import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths20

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


abbrev buyer160 (n : ℕ) : ℕ := 1085073785365404449170+9573589958277615058944*n
private def b160 : Form := ⟨1085073785365404449170,9573589958277615058944⟩
private def g160_0 : Form := ⟨1065467860514708623480099378,9400607173323356462515224576⟩
private theorem g160_0_ticket (n : ℕ) : Ticket (value g160_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g160_1 : Form := ⟨272759772291765407610956810290,2406555436370779254403897491456⟩
private theorem g160_1_ticket (n : ℕ) : Ticket (value g160_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g160_2 : Form := ⟨345211586806765594008341389618,3045796724156767493854932762624⟩
private theorem g160_2_ticket (n : ℕ) : Ticket (value g160_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g160_3 : Form := ⟨2022724141445892152392666930,17846465180606059534306246656⟩
private theorem g160_3_ticket (n : ℕ) : Ticket (value g160_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g160_4 : Form := ⟨15153320682875855978421684274,133697524242821069689105416192⟩
private theorem g160_4_ticket (n : ℕ) : Ticket (value g160_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g160_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7427:16. -/
theorem pay160 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer160 n)) : Q P (buyer160 n) := by
  apply transfer inv low (by constructor <;> unfold buyer160 <;> omega) (by unfold buyer160; omega)
  intro budget
  have paid0 : Q P (value g160_0 n) :=
    cheap (x:=buyer160 n) low (g160_0_ticket n)
      (by unfold buyer160 g160_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g160_0 ⟨1004528275898800207864,8862938119652501095929⟩ ⟨334842758632933402621,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g160_1 n) :=
    cheap (x:=buyer160 n) low (g160_1_ticket n)
      (by unfold buyer160 g160_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g160_1 ⟨1004528275898800207864,8862938119652501095929⟩ ⟨334842758632933402625,2954312706550833698643⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g160_2 n) :=
    cheap (x:=buyer160 n) low (g160_2_ticket n)
      (by unfold buyer160 g160_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g160_2 ⟨9040754483089201870753,79766443076872509863361⟩ ⟨334842758632933402625,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g160_3 n) :=
    cheap (x:=buyer160 n) low (g160_3_ticket n)
      (by unfold buyer160 g160_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g160_3 ⟨1004528275898800207862,8862938119652501095929⟩ ⟨9040754483089201870753,79766443076872509863361⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g160_4 n) :=
    cheap (x:=buyer160 n) low (g160_4_ticket n)
      (by unfold buyer160 g160_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g160_4 ⟨1004528275898800207862,8862938119652501095929⟩ ⟨81366790347802816836838,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b160 ⟨81366790347802816836838,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b160) ⟨334842758632933402621,2954312706550833698643⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b160 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer161 (n : ℕ) : ℕ := 1173891270329894042002+9573589958277615058944*n
private def b161 : Form := ⟨1173891270329894042002,9573589958277615058944⟩
private def g161_0 : Form := ⟨1152680524720345231286637106,9400607173323356462515224576⟩
private theorem g161_0_ticket (n : ℕ) : Ticket (value g161_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_1 : Form := ⟨124489496669797284979013358130,1015265574718922497951644254208⟩
private theorem g161_1_ticket (n : ℕ) : Ticket (value g161_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_2 : Form := ⟨196724142885605586139686732850,1604370290913852836269264994304⟩
private theorem g161_2_ticket (n : ℕ) : Ticket (value g161_2 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_2) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_3 : Form := ⟨531754939876653637205304475954,4336691038887272466836417937408⟩
private theorem g161_3_ticket (n : ℕ) : Ticket (value g161_3 n) := by
  let r := Row314JointInterior.b41472_29874[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_3) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_4 : Form := ⟨560202735014087782405588254514,4568695086235151240782399143936⟩
private theorem g161_4_ticket (n : ℕ) : Ticket (value g161_4 n) := by
  let r := Row314JointInterior.b41472_29874[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_4) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_5 : Form := ⟨315114038445424377603135098674,2569890986007272572940099518464⟩
private theorem g161_5_ticket (n : ℕ) : Ticket (value g161_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g161_6 : Form := ⟨699463619148819861829973742130,5704427701027032306735164424192⟩
private theorem g161_6_ticket (n : ℕ) : Ticket (value g161_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g161_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:8035:16. -/
theorem pay161 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer161 n)) : Q P (buyer161 n) := by
  apply transfer inv low (by constructor <;> unfold buyer161 <;> omega) (by unfold buyer161; omega)
  intro budget
  have paid0 : Q P (value g161_0 n) :=
    cheap (x:=buyer161 n) low (g161_0_ticket n)
      (by unfold buyer161 g161_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g161_0 ⟨1086752799469795091078,8862938119652501095929⟩ ⟨3260258398409385273230,26588814358957503287787⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g161_1 n) :=
    cheap (x:=buyer161 n) low (g161_1_ticket n)
      (by unfold buyer161 g161_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g161_1 ⟨120750311052199454566,984770902183611232881⟩ ⟨1086752799469795091078,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g161_2 n) :=
    cheap (x:=buyer161 n) low (g161_2_ticket n)
      (by unfold buyer161 g161_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g161_2 ⟨120750311052199454566,984770902183611232881⟩ ⟨88026976757053402376960,717897987691852588770249⟩
    94 94 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g161_3 n) :=
    cheap (x:=buyer161 n) low (g161_3_ticket n)
      (by unfold buyer161 g161_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g161_3 ⟨88026976757053402376960,717897987691852588770249⟩ ⟨192514998167675790998408594,1570042899082081611640534563⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g161_4 n) :=
    cheap (x:=buyer161 n) low (g161_4_ticket n)
      (by unfold buyer161 g161_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g161_4 ⟨1086752799469795091075,8862938119652501095929⟩ ⟨192514998167675790998408594,1570042899082081611640534563⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g161_5 n) :=
    cheap (x:=buyer161 n) low (g161_5_ticket n)
      (by unfold buyer161 g161_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g161_5 ⟨2376728372440441864177825,19383245667680019896796723⟩ ⟨1086752799469795091075,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g161_6 n) :=
    cheap (x:=buyer161 n) low (g161_6_ticket n)
      (by unfold buyer161 g161_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g161_6 ⟨29342325585684467459063,239299329230617529590083⟩ ⟨2376728372440441864177825,19383245667680019896796723⟩
    99 99 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b161 ⟨29342325585684467459063,239299329230617529590083⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b161) ⟨3260258398409385273230,26588814358957503287787⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b161 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer162 (n : ℕ) : ℕ := 1323478613427981777298+9573589958277615058944*n
private def b162 : Form := ⟨1323478613427981777298,9573589958277615058944⟩
private def g162_0 : Form := ⟨591446476483025431217870877490,4278320775770274230051373318144⟩
private theorem g162_0_ticket (n : ℕ) : Ticket (value g162_0 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g162_0) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g162_1 : Form := ⟨473691446802384015407806810162,3426521314676363430586799357952⟩
private theorem g162_1_ticket (n : ℕ) : Ticket (value g162_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g162_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g162_2 : Form := ⟨18482702390094544725562492978,133697524242821069689105416192⟩
private theorem g162_2_ticket (n : ℕ) : Ticket (value g162_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g162_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:9059:16. -/
theorem pay162 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer162 n)) : Q P (buyer162 n) := by
  apply transfer inv low (by constructor <;> unfold buyer162 <;> omega) (by unfold buyer162; omega)
  intro budget
  have paid0 : Q P (value g162_0 n) :=
    cheap (x:=buyer162 n) low (g162_0_ticket n)
      (by unfold buyer162 g162_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g162_0 ⟨1225236207589365420701,8862938119652501095929⟩ ⟨3675708622768096262098,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g162_1 n) :=
    cheap (x:=buyer162 n) low (g162_1_ticket n)
      (by unfold buyer162 g162_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g162_1 ⟨3675708622768096262098,26588814358957503287787⟩ ⟨3675708622768096262099,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g162_2 n) :=
    cheap (x:=buyer162 n) low (g162_2_ticket n)
      (by unfold buyer162 g162_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g162_2 ⟨3675708622768096262099,26588814358957503287787⟩ ⟨33081377604912866358908,239299329230617529590083⟩
    92 92 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b162 ⟨33081377604912866358908,239299329230617529590083⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b162) ⟨1225236207589365420701,8862938119652501095929⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b162 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer163 (n : ℕ) : ℕ := 1435669120751547578770+9573589958277615058944*n
private def b163 : Form := ⟨1435669120751547578770,9573589958277615058944⟩
private def g163_0 : Form := ⟨1409728377115905759558537778,9400607173323356462515224576⟩
private theorem g163_0_ticket (n : ℕ) : Ticket (value g163_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_1 : Form := ⟨360890464541671874447037040690,2406555436370779254403897491456⟩
private theorem g163_1_ticket (n : ℕ) : Ticket (value g163_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_2 : Form := ⟨456751994185553466097755431218,3045796724156767493854932762624⟩
private theorem g163_2_ticket (n : ℕ) : Ticket (value g163_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_3 : Form := ⟨641583048074083332351285408562,4278320775770274230051373318144⟩
private theorem g163_3_ticket (n : ℕ) : Ticket (value g163_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_4 : Form := ⟨513845993458747649359995865138,3426521314676363430586799357952⟩
private theorem g163_4_ticket (n : ℕ) : Ticket (value g163_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_5 : Form := ⟨481187286055562499263644618546,3208740581827705672538529988608⟩
private theorem g163_5_ticket (n : ℕ) : Ticket (value g163_5 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_5) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_6 : Form := ⟨609002658914071288130547816754,4061062298875689991806577016832⟩
private theorem g163_6_ticket (n : ℕ) : Ticket (value g163_6 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_6) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g163_7 : Form := ⟨20049470252315104135981697074,133697524242821069689105416192⟩
private theorem g163_7_ticket (n : ℕ) : Ticket (value g163_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g163_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:9827:16. -/
theorem pay163 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer163 n)) : Q P (buyer163 n) := by
  apply transfer inv low (by constructor <;> unfold buyer163 <;> omega) (by unfold buyer163; omega)
  intro budget
  have paid0 : Q P (value g163_0 n) :=
    cheap (x:=buyer163 n) low (g163_0_ticket n)
      (by unfold buyer163 g163_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g163_0 ⟨49225880136260858071,328256967394537077627⟩ ⟨3987296291037129503755,26588814358957503287787⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g163_1 n) :=
    cheap (x:=buyer163 n) low (g163_1_ticket n)
      (by unfold buyer163 g163_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g163_1 ⟨49225880136260858071,328256967394537077627⟩ ⟨16408626712086952691,109418989131512359209⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g163_2 n) :=
    cheap (x:=buyer163 n) low (g163_2_ticket n)
      (by unfold buyer163 g163_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g163_2 ⟨443032921226347722640,2954312706550833698643⟩ ⟨16408626712086952691,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g163_3 n) :=
    cheap (x:=buyer163 n) low (g163_3_ticket n)
      (by unfold buyer163 g163_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g163_3 ⟨443032921226347722640,2954312706550833698643⟩ ⟨3987296291037129503752,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g163_4 n) :=
    cheap (x:=buyer163 n) low (g163_4_ticket n)
      (by unfold buyer163 g163_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g163_4 ⟨3987296291037129503752,26588814358957503287787⟩ ⟨3987296291037129503753,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g163_5 n) :=
    cheap (x:=buyer163 n) low (g163_5_ticket n)
      (by unfold buyer163 g163_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g163_5 ⟨35885666619334165533776,239299329230617529590083⟩ ⟨3987296291037129503753,26588814358957503287787⟩
    95 95 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g163_6 n) :=
    cheap (x:=buyer163 n) low (g163_6_ticket n)
      (by unfold buyer163 g163_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g163_6 ⟨35885666619334165533776,239299329230617529590083⟩ ⟨1329098763679043167918,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g163_7 n) :=
    cheap (x:=buyer163 n) low (g163_7_ticket n)
      (by unfold buyer163 g163_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g163_7 ⟨1329098763679043167918,8862938119652501095929⟩ ⟨107656999858002496601375,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b163 ⟨107656999858002496601375,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b163) ⟨3987296291037129503755,26588814358957503287787⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b163 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer164 (n : ℕ) : ℕ := 1683423157757755390354+9573589958277615058944*n
private def b164 : Form := ⟨1683423157757755390354,9573589958277615058944⟩
private def g164_0 : Form := ⟨1653005808847418402387300914,9400607173323356462515224576⟩
private theorem g164_0_ticket (n : ℕ) : Ticket (value g164_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_1 : Form := ⟨423169487064939111011200403506,2406555436370779254403897491456⟩
private theorem g164_1_ticket (n : ℕ) : Ticket (value g164_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_2 : Form := ⟨535573882066563562374274687282,3045796724156767493854932762624⟩
private theorem g164_2_ticket (n : ℕ) : Ticket (value g164_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_3 : Form := ⟨8368341907290055662088654642,47590573814949492091483324416⟩
private theorem g164_3_ticket (n : ℕ) : Ticket (value g164_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g164_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨73895118036005723582,420239888429195722752⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g164_4 : Form := ⟨451890462993663005752779067186,2569890986007272572940099518464⟩
private theorem g164_4_ticket (n : ℕ) : Ticket (value g164_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g164_5 : Form := ⟨1003068413783559374248983958066,5704427701027032306735164424192⟩
private theorem g164_5_ticket (n : ℕ) : Ticket (value g164_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g164_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:11523:16. -/
theorem pay164 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer164 n)) : Q P (buyer164 n) := by
  apply transfer inv low (by constructor <;> unfold buyer164 <;> omega) (by unfold buyer164; omega)
  intro budget
  have paid0 : Q P (value g164_0 n) :=
    cheap (x:=buyer164 n) low (g164_0_ticket n)
      (by unfold buyer164 g164_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g164_0 ⟨519487302792360508787,2954312706550833698643⟩ ⟨519487302792360508786,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g164_1 n) :=
    cheap (x:=buyer164 n) low (g164_1_ticket n)
      (by unfold buyer164 g164_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g164_1 ⟨519487302792360508787,2954312706550833698643⟩ ⟨173162434264120169597,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g164_2 n) :=
    cheap (x:=buyer164 n) low (g164_2_ticket n)
      (by unfold buyer164 g164_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g164_2 ⟨1558461908377081526357,8862938119652501095929⟩ ⟨173162434264120169597,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g164_3 n) :=
    cheap (x:=buyer164 n) low (g164_3_ticket n)
      (by unfold buyer164 g164_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g164_3 ⟨4675385725131244579067,26588814358957503287787⟩ ⟨1558461908377081526357,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g164_4 n) :=
    cheap (x:=buyer164 n) low (g164_4_ticket n)
      (by unfold buyer164 g164_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g164_4 ⟨3408356193620677298138198,19383245667680019896796723⟩ ⟨4675385725131244579067,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g164_5 n) :=
    cheap (x:=buyer164 n) low (g164_5_ticket n)
      (by unfold buyer164 g164_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g164_5 ⟨3408356193620677298144423,19383245667680019896796723⟩ ⟨3408356193620677298138198,19383245667680019896796723⟩
    99 99 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b164 ⟨3408356193620677298144423,19383245667680019896796723⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b164) ⟨519487302792360508786,2954312706550833698643⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b164 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer165 (n : ℕ) : ℕ := 2239701089903769155986+9573589958277615058944*n
private def b165 : Form := ⟨2239701089903769155986,9573589958277615058944⟩
private def g165_0 : Form := ⟨2199232495187984524965089842,9400607173323356462515224576⟩
private theorem g165_0_ticket (n : ℕ) : Ticket (value g165_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_1 : Form := ⟨563003518768124038391114369074,2406555436370779254403897491456⟩
private theorem g165_1_ticket (n : ℕ) : Ticket (value g165_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_2 : Form := ⟨150303795843003817378171396402,642472746501818143235024879616⟩
private theorem g165_2_ticket (n : ℕ) : Ticket (value g165_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_3 : Form := ⟨118758554740151164348184807218,507632787359461248975822127104⟩
private theorem g165_3_ticket (n : ℕ) : Ticket (value g165_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_4 : Form := ⟨1000895144476664957140313346610,4278320775770274230051373318144⟩
private theorem g165_4_ticket (n : ℕ) : Ticket (value g165_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_5 : Form := ⟨11133614506889171657638711090,47590573814949492091483324416⟩
private theorem g165_5_ticket (n : ℕ) : Ticket (value g165_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g165_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨98313353740631842238,420239888429195722752⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g165_6 : Form := ⟨601215183372015269512482115378,2569890986007272572940099518464⟩
private theorem g165_6_ticket (n : ℕ) : Ticket (value g165_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g165_7 : Form := ⟨1334526859302219942853224469042,5704427701027032306735164424192⟩
private theorem g165_7_ticket (n : ℕ) : Ticket (value g165_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g165_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:15331:16. -/
theorem pay165 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer165 n)) : Q P (buyer165 n) := by
  apply transfer inv low (by constructor <;> unfold buyer165 <;> omega) (by unfold buyer165; omega)
  intro budget
  have paid0 : Q P (value g165_0 n) :=
    cheap (x:=buyer165 n) low (g165_0_ticket n)
      (by unfold buyer165 g165_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g165_0 ⟨691149027440577896549,2954312706550833698643⟩ ⟨2073447082321733689649,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g165_1 n) :=
    cheap (x:=buyer165 n) low (g165_1_ticket n)
      (by unfold buyer165 g165_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g165_1 ⟨691149027440577896549,2954312706550833698643⟩ ⟨76794336382286432951,328256967394537077627⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g165_2 n) :=
    cheap (x:=buyer165 n) low (g165_2_ticket n)
      (by unfold buyer165 g165_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g165_2 ⟨167949213668060428861202,717897987691852588770249⟩ ⟨76794336382286432951,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g165_3 n) :=
    cheap (x:=buyer165 n) low (g165_3_ticket n)
      (by unfold buyer165 g165_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g165_3 ⟨6220341246965201068936,26588814358957503287787⟩ ⟨167949213668060428861202,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g165_4 n) :=
    cheap (x:=buyer165 n) low (g165_4_ticket n)
      (by unfold buyer165 g165_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g165_4 ⟨6220341246965201068936,26588814358957503287787⟩ ⟨6220341246965201068934,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g165_5 n) :=
    cheap (x:=buyer165 n) low (g165_5_ticket n)
      (by unfold buyer165 g165_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g165_5 ⟨2073447082321733689645,8862938119652501095929⟩ ⟨6220341246965201068934,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g165_6 n) :=
    cheap (x:=buyer165 n) low (g165_6_ticket n)
      (by unfold buyer165 g165_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g165_6 ⟨167949213668060428861145,717897987691852588770249⟩ ⟨2073447082321733689645,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g165_7 n) :=
    cheap (x:=buyer165 n) low (g165_7_ticket n)
      (by unfold buyer165 g165_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g165_7 ⟨503847641004181286584130,2153693963075557766310747⟩ ⟨167949213668060428861145,717897987691852588770249⟩
    99 99 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b165 ⟨503847641004181286584130,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b165) ⟨2073447082321733689649,8862938119652501095929⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b165 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer166 (n : ℕ) : ℕ := 2968939387506946865554+9573589958277615058944*n
private def b166 : Form := ⟨2968939387506946865554,9573589958277615058944⟩
private def g166_0 : Form := ⟨839604778478920675587313409842,2707374865917126661204384677888⟩
private theorem g166_0_ticket (n : ℕ) : Ticket (value g166_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_1 : Form := ⟨884521906545694209672239211826,2852213850513516153367582212096⟩
private theorem g166_1_ticket (n : ℕ) : Ticket (value g166_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_2 : Form := ⟨52475298654932542223259832882,169210929119820416325274042368⟩
private theorem g166_2_ticket (n : ℕ) : Ticket (value g166_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_3 : Form := ⟨944555375788785760019688552754,3045796724156767493854932762624⟩
private theorem g166_3_ticket (n : ℕ) : Ticket (value g166_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_4 : Form := ⟨23322354957747796543696014130,75204857386586851700121796608⟩
private theorem g166_4_ticket (n : ℕ) : Ticket (value g166_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_5 : Form := ⟨52475298654932542223955396658,169210929119820416325274042368⟩
private theorem g166_5_ticket (n : ℕ) : Ticket (value g166_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_6 : Form := ⟨796968598321787985029403758386,2569890986007272572940099518464⟩
private theorem g166_6_ticket (n : ℕ) : Ticket (value g166_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g166_7 : Form := ⟨1769043813091388419342817071666,5704427701027032306735164424192⟩
private theorem g166_7_ticket (n : ℕ) : Ticket (value g166_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g166_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:20323:16. -/
theorem pay166 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer166 n)) : Q P (buyer166 n) := by
  apply transfer inv low (by constructor <;> unfold buyer166 <;> omega) (by unfold buyer166; omega)
  intro budget
  have paid0 : Q P (value g166_0 n) :=
    cheap (x:=buyer166 n) low (g166_0_ticket n)
      (by unfold buyer166 g166_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g166_0 ⟨74210949816425254257203,239299329230617529590083⟩ ⟨24736983272141751419069,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g166_1 n) :=
    cheap (x:=buyer166 n) low (g166_1_ticket n)
      (by unfold buyer166 g166_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g166_1 ⟨916184565634879682189,2954312706550833698643⟩ ⟨74210949816425254257203,239299329230617529590083⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g166_2 n) :=
    cheap (x:=buyer166 n) low (g166_2_ticket n)
      (by unfold buyer166 g166_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g166_2 ⟨916184565634879682189,2954312706550833698643⟩ ⟨305394855211626560725,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g166_3 n) :=
    cheap (x:=buyer166 n) low (g166_3_ticket n)
      (by unfold buyer166 g166_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g166_3 ⟨2748553696904639046517,8862938119652501095929⟩ ⟨305394855211626560725,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g166_4 n) :=
    cheap (x:=buyer166 n) low (g166_4_ticket n)
      (by unfold buyer166 g166_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g166_4 ⟨101798285070542186912,328256967394537077627⟩ ⟨2748553696904639046517,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g166_5 n) :=
    cheap (x:=buyer166 n) low (g166_5_ticket n)
      (by unfold buyer166 g166_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g166_5 ⟨101798285070542186912,328256967394537077627⟩ ⟨305394855211626560729,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g166_6 n) :=
    cheap (x:=buyer166 n) low (g166_6_ticket n)
      (by unfold buyer166 g166_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g166_6 ⟨2003695645043481864942404,6461081889226673298932241⟩ ⟨305394855211626560729,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g166_7 n) :=
    cheap (x:=buyer166 n) low (g166_7_ticket n)
      (by unfold buyer166 g166_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g166_7 ⟨667898548347827288314829,2153693963075557766310747⟩ ⟨2003695645043481864942404,6461081889226673298932241⟩
    99 99 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b166 ⟨667898548347827288314829,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b166) ⟨24736983272141751419069,79766443076872509863361⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b166 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer167 (n : ℕ) : ℕ := 3478471274934808213906+9573589958277615058944*n
private def b167 : Form := ⟨3478471274934808213906,9573589958277615058944⟩
private def g167_0 : Form := ⟨1554486455794595948821765460530,4278320775770274230051373318144⟩
private theorem g167_0_ticket (n : ℕ) : Ticket (value g167_0 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g167_0) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g167_1 : Form := ⟨196961840761646238717520417330,542086379860909058354552242176⟩
private theorem g167_1_ticket (n : ℕ) : Ticket (value g167_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g167_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g167_2 : Form := ⟨17291574497593085429241777970,47590573814949492091483324416⟩
private theorem g167_2_ticket (n : ℕ) : Ticket (value g167_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g167_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨152690097116479921598,420239888429195722752⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g167_3 : Form := ⟨933745022870026613179047726898,2569890986007272572940099518464⟩
private theorem g167_3_ticket (n : ℕ) : Ticket (value g167_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g167_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g167_4 : Form := ⟨2072648607726127931761827287602,5704427701027032306735164424192⟩
private theorem g167_4_ticket (n : ℕ) : Ticket (value g167_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g167_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:23811:16. -/
theorem pay167 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer167 n)) : Q P (buyer167 n) := by
  apply transfer inv low (by constructor <;> unfold buyer167 <;> omega) (by unfold buyer167; omega)
  intro budget
  have paid0 : Q P (value g167_0 n) :=
    cheap (x:=buyer167 n) low (g167_0_ticket n)
      (by unfold buyer167 g167_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g167_0 ⟨1073420935270641827282,2954312706550833698643⟩ ⟨9660788417435776445528,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g167_1 n) :=
    cheap (x:=buyer167 n) low (g167_1_ticket n)
      (by unfold buyer167 g167_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g167_1 ⟨9660788417435776445528,26588814358957503287787⟩ ⟨1073420935270641827281,2954312706550833698643⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g167_2 n) :=
    cheap (x:=buyer167 n) low (g167_2_ticket n)
      (by unfold buyer167 g167_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g167_2 ⟨28982365252307329336580,79766443076872509863361⟩ ⟨1073420935270641827281,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g167_3 n) :=
    cheap (x:=buyer167 n) low (g167_3_ticket n)
      (by unfold buyer167 g167_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g167_3 ⟨7042714756310681028787583,19383245667680019896796723⟩ ⟨28982365252307329336580,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g167_4 n) :=
    cheap (x:=buyer167 n) low (g167_4_ticket n)
      (by unfold buyer167 g167_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g167_4 ⟨782523861812297892088201,2153693963075557766310747⟩ ⟨7042714756310681028787583,19383245667680019896796723⟩
    99 99 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b167 ⟨782523861812297892088201,2153693963075557766310747⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b167) ⟨1073420935270641827282,2954312706550833698643⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b167 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths20
