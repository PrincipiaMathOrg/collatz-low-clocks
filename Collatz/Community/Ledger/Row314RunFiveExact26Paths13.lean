import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths13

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


abbrev buyer104 (n : ℕ) : ℕ := 964410557436673522066+1196698744784701882368*n
private def b104 : Form := ⟨964410557436673522066,1196698744784701882368⟩
private def g104_0 : Form := ⟨946984866051129942479770162,1175075896665419557814403072⟩
private theorem g104_0_ticket (n : ℕ) : Ticket (value g104_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g104_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g104_1 : Form := ⟨242428125709089265274872530994,300819429546347406800487186432⟩
private theorem g104_1_ticket (n : ℕ) : Ticket (value g104_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g104_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g104_2 : Form := ⟨306823096600566101364234723634,380724590519595936731866595328⟩
private theorem g104_2_ticket (n : ℕ) : Ticket (value g104_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g104_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g104_3 : Form := ⟨60607031427272316318863942962,75204857386586851700121796608⟩
private theorem g104_3_ticket (n : ℕ) : Ticket (value g104_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g104_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g104_4 : Form := ⟨230117322450424576023234758962,285543442889696952548899946496⟩
private theorem g104_4_ticket (n : ℕ) : Ticket (value g104_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g104_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g104_5 : Form := ⟨13468229206060514737528113202,16712190530352633711138177024⟩
private theorem g104_5_ticket (n : ℕ) : Ticket (value g104_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g104_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:6601:13. -/
theorem pay104 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer104 n)) : Q P (buyer104 n) := by
  apply transfer inv low (by constructor <;> unfold buyer104 <;> omega) (by unfold buyer104; omega)
  intro budget
  have paid0 : Q P (value g104_0 n) :=
    cheap (x:=buyer104 n) low (g104_0_ticket n)
      (by unfold buyer104 g104_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g104_0 ⟨264539832006251828872,328256967394537077627⟩ ⟨2380858488056266459849,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g104_1 n) :=
    cheap (x:=buyer104 n) low (g104_1_ticket n)
      (by unfold buyer104 g104_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g104_1 ⟨264539832006251828872,328256967394537077627⟩ ⟨1088641283976344975,1350851717672992089⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g104_2 n) :=
    cheap (x:=buyer104 n) low (g104_2_ticket n)
      (by unfold buyer104 g104_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g104_2 ⟨64283179177519194415820,79766443076872509863361⟩ ⟨1088641283976344975,1350851717672992089⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g104_3 n) :=
    cheap (x:=buyer104 n) low (g104_3_ticket n)
      (by unfold buyer104 g104_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g104_3 ⟨64283179177519194415820,79766443076872509863361⟩ ⟨7142575464168799379537,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g104_4 n) :=
    cheap (x:=buyer104 n) low (g104_4_ticket n)
      (by unfold buyer104 g104_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g104_4 ⟨578548612597672749742496,717897987691852588770249⟩ ⟨7142575464168799379537,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g104_5 n) :=
    cheap (x:=buyer104 n) low (g104_5_ticket n)
      (by unfold buyer104 g104_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g104_5 ⟨578548612597672749742496,717897987691852588770249⟩ ⟨1735645837793018249229056,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b104 ⟨1735645837793018249229056,2153693963075557766310747⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b104) ⟨2380858488056266459849,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b104 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer105 (n : ℕ) : ℕ := 1071049971949958723986+1196698744784701882368*n
private def b105 : Form := ⟨1071049971949958723986,1196698744784701882368⟩
private def g105_0 : Form := ⟨302888862676990292555584806706,338421858239640832650548084736⟩
private theorem g105_0_ticket (n : ℕ) : Ticket (value g105_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g105_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g105_1 : Form := ⟨37861107834623786569451298610,42302732279955104081318510592⟩
private theorem g105_1_ticket (n : ℕ) : Ticket (value g105_1 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g105_1) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7331:13. -/
theorem pay105 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer105 n)) : Q P (buyer105 n) := by
  apply transfer inv low (by constructor <;> unfold buyer105 <;> omega) (by unfold buyer105; omega)
  intro budget
  have paid0 : Q P (value g105_0 n) :=
    cheap (x:=buyer105 n) low (g105_0_ticket n)
      (by unfold buyer105 g105_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g105_0 ⟨7932363651100723915682,8862938119652501095929⟩ ⟨2644121217033574638560,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g105_1 n) :=
    cheap (x:=buyer105 n) low (g105_1_ticket n)
      (by unfold buyer105 g105_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g105_1 ⟨23797090953302171747039,26588814358957503287787⟩ ⟨7932363651100723915682,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b105 ⟨23797090953302171747039,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b105) ⟨2644121217033574638560,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b105 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer106 (n : ℕ) : ℕ := 1076016739201262418322+1196698744784701882368*n
private def b106 : Form := ⟨1076016739201262418322,1196698744784701882368⟩
private def g106_0 : Form := ⟨1056574463835844364131406386,1175075896665419557814403072⟩
private theorem g106_0_ticket (n : ℕ) : Ticket (value g106_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g106_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g106_1 : Form := ⟨513495189424220360968146124594,571086885779393905097799892992⟩
private theorem g106_1_ticket (n : ℕ) : Ticket (value g106_1 n) := by
  let r := Row314JointInterior.b41472_29874[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g106_1) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g106_2 : Form := ⟨487419261836271670762732454194,542086379860909058354552242176⟩
private theorem g106_2_ticket (n : ℕ) : Ticket (value g106_2 n) := by
  let r := Row314JointInterior.b41472_29874[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g106_2) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g106_3 : Form := ⟨608586891169446353739889545778,676843716479281665301096169472⟩
private theorem g106_3_ticket (n : ℕ) : Ticket (value g106_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g106_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g106_4 : Form := ⟨288841044051123953044573900594,321236373250909071617512439808⟩
private theorem g106_4_ticket (n : ℕ) : Ticket (value g106_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g106_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g106_5 : Form := ⟨641145037610610150442147811890,713053462628379038341895553024⟩
private theorem g106_5_ticket (n : ℕ) : Ticket (value g106_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g106_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7365:13. -/
theorem pay106 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer106 n)) : Q P (buyer106 n) := by
  apply transfer inv low (by constructor <;> unfold buyer106 <;> omega) (by unfold buyer106; omega)
  intro budget
  have paid0 : Q P (value g106_0 n) :=
    cheap (x:=buyer106 n) low (g106_0_ticket n)
      (by unfold buyer106 g106_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g106_0 ⟨98384546992376355364,109418989131512359209⟩ ⟨23907444919147454353460,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g106_1 n) :=
    cheap (x:=buyer106 n) low (g106_1_ticket n)
      (by unfold buyer106 g106_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g106_1 ⟨98384546992376355364,109418989131512359209⟩ ⟨4235132145092214096340044173,4710128697246244834921603689⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g106_2 n) :=
    cheap (x:=buyer106 n) low (g106_2_ticket n)
      (by unfold buyer106 g106_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g106_2 ⟨23907444919147454353391,26588814358957503287787⟩ ⟨4235132145092214096340044173,4710128697246244834921603689⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g106_3 n) :=
    cheap (x:=buyer106 n) low (g106_3_ticket n)
      (by unfold buyer106 g106_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g106_3 ⟨885460922931387198275,984770902183611232881⟩ ⟨23907444919147454353391,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g106_4 n) :=
    cheap (x:=buyer106 n) low (g106_4_ticket n)
      (by unfold buyer106 g106_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g106_4 ⟨645501012816981267541522,717897987691852588770249⟩ ⟨885460922931387198275,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g106_5 n) :=
    cheap (x:=buyer106 n) low (g106_5_ticket n)
      (by unfold buyer106 g106_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g106_5 ⟨71722334757442363060376,79766443076872509863361⟩ ⟨645501012816981267541522,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b106 ⟨71722334757442363060376,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b106) ⟨23907444919147454353460,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b106 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer107 (n : ℕ) : ℕ := 1136494434555372108178+1196698744784701882368*n
private def b107 : Form := ⟨1136494434555372108178,1196698744784701882368⟩
private def g107_0 : Form := ⟨1115959402949550870104937010,1175075896665419557814403072⟩
private theorem g107_0_ticket (n : ℕ) : Ticket (value g107_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g107_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g107_1 : Form := ⟨457613102672000203672928597554,481854559876363607426268659712⟩
private theorem g107_1_ticket (n : ℕ) : Ticket (value g107_1 n) := by
  let r := Row314JointInterior.b41472_23218[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g107_1) (r:=r) .b41472_23218Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g107_2 : Form := ⟨305075401781333469115087834930,321236373250909071617512439808⟩
private theorem g107_2_ticket (n : ℕ) : Ticket (value g107_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g107_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g107_3 : Form := ⟨677180698441683016881789506098,713053462628379038341895553024⟩
private theorem g107_3_ticket (n : ℕ) : Ticket (value g107_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g107_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7779:13. -/
theorem pay107 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer107 n)) : Q P (buyer107 n) := by
  apply transfer inv low (by constructor <;> unfold buyer107 <;> omega) (by unfold buyer107; omega)
  intro budget
  have paid0 : Q P (value g107_0 n) :=
    cheap (x:=buyer107 n) low (g107_0_ticket n)
      (by unfold buyer107 g107_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g107_0 ⟨935228397724357785484,984770902183611232881⟩ ⟨75753500215672980624275,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g107_1 n) :=
    cheap (x:=buyer107 n) low (g107_1_ticket n)
      (by unfold buyer107 g107_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g107_1 ⟨8417055579519220069346,8862938119652501095929⟩ ⟨935228397724357785484,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g107_2 n) :=
    cheap (x:=buyer107 n) low (g107_2_ticket n)
      (by unfold buyer107 g107_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g107_2 ⟨2045344505823170476849745,2153693963075557766310747⟩ ⟨8417055579519220069346,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g107_3 n) :=
    cheap (x:=buyer107 n) low (g107_3_ticket n)
      (by unfold buyer107 g107_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g107_3 ⟨681781501941056825618429,717897987691852588770249⟩ ⟨2045344505823170476849745,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b107 ⟨681781501941056825618429,717897987691852588770249⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b107) ⟨75753500215672980624275,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b107 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer108 (n : ℕ) : ℕ := 1151394736309283191186+1196698744784701882368*n
private def b108 : Form := ⟨1151394736309283191186,1196698744784701882368⟩
private def g108_0 : Form := ⟨325610056772669303536761741106,338421858239640832650548084736⟩
private theorem g108_0_ticket (n : ℕ) : Ticket (value g108_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g108_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g108_1 : Form := ⟨1157724646302824190352842068530,1203277718185389627201948745728⟩
private theorem g108_1_ticket (n : ℕ) : Ticket (value g108_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g108_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7881:13. -/
theorem pay108 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer108 n)) : Q P (buyer108 n) := by
  apply transfer inv low (by constructor <;> unfold buyer108 <;> omega) (by unfold buyer108; omega)
  intro budget
  have paid0 : Q P (value g108_0 n) :=
    cheap (x:=buyer108 n) low (g108_0_ticket n)
      (by unfold buyer108 g108_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g108_0 ⟨2842469848454834225261,2954312706550833698643⟩ ⟨947489949484944741755,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g108_1 n) :=
    cheap (x:=buyer108 n) low (g108_1_ticket n)
      (by unfold buyer108 g108_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g108_1 ⟨25582228636093508027347,26588814358957503287787⟩ ⟨2842469848454834225261,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b108 ⟨25582228636093508027347,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b108) ⟨947489949484944741755,984770902183611232881⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b108 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer109 (n : ℕ) : ℕ := 5240152376083610002+2393397489569403764736*n
private def b109 : Form := ⟨5240152376083610002,2393397489569403764736⟩
private def g109_0 : Form := ⟨5145469383021444358509106,2350151793330839115628806144⟩
private theorem g109_0_ticket (n : ℕ) : Ticket (value g109_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g109_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g109_1 : Form := ⟨1126584802983430238591757106,514558555883597270234985136128⟩
private theorem g109_1_ticket (n : ℕ) : Ticket (value g109_1 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g109_1) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g109_2 : Form := ⟨1069375418456927921788269106,488428629217633346355864797184⟩
private theorem g109_2_ticket (n : ℕ) : Ticket (value g109_2 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g109_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g109_3 : Form := ⟨5001396240296843917115131954,2284347543117575620391199571968⟩
private theorem g109_3_ticket (n : ℕ) : Ticket (value g109_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g109_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g109_4 : Form := ⟨3951720486160469267945282866,1804916577278084440802923118592⟩
private theorem g109_4_ticket (n : ℕ) : Ticket (value g109_4 n) := by
  let r := Row314JointInterior.b41472_31204[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g109_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g109_5 : Form := ⟨26048938751546062067896114,11897643453737373022870831104⟩
private theorem g109_5_ticket (n : ℕ) : Ticket (value g109_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g109_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨230020406083231166,105059972107298930688⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g109_6 : Form := ⟨1406642692583487351658106674,642472746501818143235024879616⟩
private theorem g109_6_ticket (n : ℕ) : Ticket (value g109_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g109_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g109_7 : Form := ⟨3122347050793457199216366130,1426106925256758076683791106048⟩
private theorem g109_7_ticket (n : ℕ) : Ticket (value g109_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g109_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:35:14. -/
theorem pay109 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer109 n)) : Q P (buyer109 n) := by
  apply transfer inv low (by constructor <;> unfold buyer109 <;> omega) (by unfold buyer109; omega)
  intro budget
  have paid0 : Q P (value g109_0 n) :=
    cheap (x:=buyer109 n) low (g109_0_ticket n)
      (by unfold buyer109 g109_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g109_0 ⟨239564125217377328,109418989131512359209⟩ ⟨174642247283468072033,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g109_1 n) :=
    cheap (x:=buyer109 n) low (g109_1_ticket n)
      (by unfold buyer109 g109_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g109_1 ⟨239564125217377328,109418989131512359209⟩ ⟨1145827784426834019958868,523347633027360537213511521⟩
    67 67 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g109_2 n) :=
    cheap (x:=buyer109 n) low (g109_2_ticket n)
      (by unfold buyer109 g109_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g109_2 ⟨1145827784426834019958868,523347633027360537213511521⟩ ⟨174642247283468071934,79766443076872509863361⟩
    59 59 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g109_3 n) :=
    cheap (x:=buyer109 n) low (g109_3_ticket n)
      (by unfold buyer109 g109_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g109_3 ⟨19404694142607563549,8862938119652501095929⟩ ⟨174642247283468071934,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g109_4 n) :=
    cheap (x:=buyer109 n) low (g109_4_ticket n)
      (by unfold buyer109 g109_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g109_4 ⟨58214082427822690651,26588814358957503287787⟩ ⟨19404694142607563549,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g109_5 n) :=
    cheap (x:=buyer109 n) low (g109_5_ticket n)
      (by unfold buyer109 g109_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g109_5 ⟨2156077126956395950,984770902183611232881⟩ ⟨58214082427822690651,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g109_6 n) :=
    cheap (x:=buyer109 n) low (g109_6_ticket n)
      (by unfold buyer109 g109_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g109_6 ⟨14146022029960913826173,6461081889226673298932241⟩ ⟨2156077126956395950,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g109_7 n) :=
    cheap (x:=buyer109 n) low (g109_7_ticket n)
      (by unfold buyer109 g109_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g109_7 ⟨4715340676653637944827,2153693963075557766310747⟩ ⟨14146022029960913826173,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b109 ⟨4715340676653637944827,2153693963075557766310747⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b109) ⟨174642247283468072033,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b109 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer110 (n : ℕ) : ℕ := 126779868643279894930+2393397489569403764736*n
private def b110 : Form := ⟨126779868643279894930,2393397489569403764736⟩
private def g110_0 : Form := ⟨124489115138103118199034418,2350151793330839115628806144⟩
private theorem g110_0_ticket (n : ℕ) : Ticket (value g110_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g110_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g110_1 : Form := ⟨14357339374589552786241371698,271043189930454529177276121088⟩
private theorem g110_1_ticket (n : ℕ) : Ticket (value g110_1 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g110_1) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨253559737286559789908,4786794979138807529472⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g110_2 : Form := ⟨71705730319547396082843292210,1353687432958563330602192338944⟩
private theorem g110_2_ticket (n : ℕ) : Ticket (value g110_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g110_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g110_3 : Form := ⟨34032211850878939937811713842,642472746501818143235024879616⟩
private theorem g110_3_ticket (n : ℕ) : Ticket (value g110_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g110_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g110_4 : Form := ⟨75541839348988203280815133234,1426106925256758076683791106048⟩
private theorem g110_4_ticket (n : ℕ) : Ticket (value g110_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g110_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:867:14. -/
theorem pay110 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer110 n)) : Q P (buyer110 n) := by
  apply transfer inv low (by constructor <;> unfold buyer110 <;> omega) (by unfold buyer110; omega)
  intro budget
  have paid0 : Q P (value g110_0 n) :=
    cheap (x:=buyer110 n) low (g110_0_ticket n)
      (by unfold buyer110 g110_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g110_0 ⟨5795997167051989319,109418989131512359209⟩ ⟨469475770531211134838,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g110_1 n) :=
    cheap (x:=buyer110 n) low (g110_1_ticket n)
      (by unfold buyer110 g110_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g110_1 ⟨5795997167051989319,109418989131512359209⟩ ⟨1408427311593633404474,26588814358957503287787⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g110_2 n) :=
    cheap (x:=buyer110 n) low (g110_2_ticket n)
      (by unfold buyer110 g110_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g110_2 ⟨469475770531211134829,8862938119652501095929⟩ ⟨1408427311593633404474,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g110_3 n) :=
    cheap (x:=buyer110 n) low (g110_3_ticket n)
      (by unfold buyer110 g110_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g110_3 ⟨342247836717252917287577,6461081889226673298932241⟩ ⟨469475770531211134829,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g110_4 n) :=
    cheap (x:=buyer110 n) low (g110_4_ticket n)
      (by unfold buyer110 g110_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g110_4 ⟨12675845804342700640589,239299329230617529590083⟩ ⟨342247836717252917287577,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b110 ⟨12675845804342700640589,239299329230617529590083⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b110) ⟨469475770531211134838,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b110 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer111 (n : ℕ) : ℕ := 238970375966845696402+2393397489569403764736*n
private def b111 : Form := ⟨238970375966845696402,2393397489569403764736⟩
private def g111_0 : Form := ⟨67579914369740026103250591538,676843716479281665301096169472⟩
private theorem g111_0_ticket (n : ℕ) : Ticket (value g111_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g111_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g111_1 : Form := ⟨60071034995324467647364239922,601638859092694813600974372864⟩
private theorem g111_1_ticket (n : ℕ) : Ticket (value g111_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g111_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g111_2 : Form := ⟨240284139981297870589246870066,2406555436370779254403897491456⟩
private theorem g111_2_ticket (n : ℕ) : Ticket (value g111_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g111_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1635:14. -/
theorem pay111 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer111 n)) : Q P (buyer111 n) := by
  apply transfer inv low (by constructor <;> unfold buyer111 <;> omega) (by unfold buyer111; omega)
  intro budget
  have paid0 : Q P (value g111_0 n) :=
    cheap (x:=buyer111 n) low (g111_0_ticket n)
      (by unfold buyer111 g111_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g111_0 ⟨98325110543324680412,984770902183611232881⟩ ⟨2654777984669766371126,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g111_1 n) :=
    cheap (x:=buyer111 n) low (g111_1_ticket n)
      (by unfold buyer111 g111_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g111_1 ⟨2654777984669766371123,26588814358957503287787⟩ ⟨98325110543324680412,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g111_2 n) :=
    cheap (x:=buyer111 n) low (g111_2_ticket n)
      (by unfold buyer111 g111_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g111_2 ⟨23893001862027897340124,239299329230617529590083⟩ ⟨2654777984669766371123,26588814358957503287787⟩
    93 93 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b111 ⟨23893001862027897340124,239299329230617529590083⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b111) ⟨2654777984669766371126,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b111 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths13
