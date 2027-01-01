import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths17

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


abbrev buyer136 (n : ℕ) : ℕ := 1716145389060462082450+4786794979138807529472*n
private def b136 : Form := ⟨1716145389060462082450,4786794979138807529472⟩
private def g136_0 : Form := ⟨1685136790396863468421288498,4700303586661678231257612288⟩
private theorem g136_0_ticket (n : ℕ) : Ticket (value g136_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_1 : Form := ⟨431395018341597047915901225010,1203277718185389627201948745728⟩
private theorem g136_1_ticket (n : ℕ) : Ticket (value g136_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_2 : Form := ⟨545984320088583763769286664498,1522898362078383746927466381312⟩
private theorem g136_2_ticket (n : ℕ) : Ticket (value g136_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_3 : Form := ⟨766924477051728085184821736242,2139160387885137115025686659072⟩
private theorem g136_3_ticket (n : ℕ) : Ticket (value g136_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_4 : Form := ⟨23966389907866502662029707314,66848762121410534844552708096⟩
private theorem g136_4_ticket (n : ℕ) : Ticket (value g136_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:11747:15. -/
theorem pay136 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer136 n)) : Q P (buyer136 n) := by
  apply transfer inv low (by constructor <;> unfold buyer136 <;> omega) (by unfold buyer136; omega)
  intro budget
  have paid0 : Q P (value g136_0 n) :=
    cheap (x:=buyer136 n) low (g136_0_ticket n)
      (by unfold buyer136 g136_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g136_0 ⟨3177510307806475071923,8862938119652501095929⟩ ⟨9532530923419425215780,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g136_1 n) :=
    cheap (x:=buyer136 n) low (g136_1_ticket n)
      (by unfold buyer136 g136_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g136_1 ⟨3177510307806475071923,8862938119652501095929⟩ ⟨117685566955795373036,328256967394537077627⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g136_2 n) :=
    cheap (x:=buyer136 n) low (g136_2_ticket n)
      (by unfold buyer136 g136_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g136_2 ⟨353056700867386119103,984770902183611232881⟩ ⟨117685566955795373036,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g136_3 n) :=
    cheap (x:=buyer136 n) low (g136_3_ticket n)
      (by unfold buyer136 g136_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g136_3 ⟨353056700867386119103,984770902183611232881⟩ ⟨9532530923419425215774,26588814358957503287787⟩
    96 96 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g136_4 n) :=
    cheap (x:=buyer136 n) low (g136_4_ticket n)
      (by unfold buyer136 g136_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g136_4 ⟨9532530923419425215774,26588814358957503287787⟩ ⟨3177510307806475071926,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b136 ⟨3177510307806475071926,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b136) ⟨9532530923419425215780,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b136 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer137 (n : ℕ) : ℕ := 1800288269553136433554+4786794979138807529472*n
private def b137 : Form := ⟨1800288269553136433554,4786794979138807529472⟩
private def g137_0 : Form := ⟨509114682541771424952012545842,1353687432958563330602192338944⟩
private theorem g137_0_ticket (n : ℕ) : Ticket (value g137_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_1 : Form := ⟨150848794827191533319111664946,401092572728463209067316248576⟩
private theorem g137_1_ticket (n : ℕ) : Ticket (value g137_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_2 : Form := ⟨1072702540993362014713624867378,2852213850513516153367582212096⟩
private theorem g137_2_ticket (n : ℕ) : Ticket (value g137_2 n) := by
  let r := Row314JointInterior.b124416_37554[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_2) (r:=r) .b124416_37554Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_3 : Form := ⟨763672023812657137427868621106,2030531149437844995903288508416⟩
private theorem g137_3_ticket (n : ℕ) : Ticket (value g137_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_4 : Form := ⟨25141465804531922219844110386,66848762121410534844552708096⟩
private theorem g137_4_ticket (n : ℕ) : Ticket (value g137_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:12323:15. -/
theorem pay137 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer137 n)) : Q P (buyer137 n) := by
  apply transfer inv low (by constructor <;> unfold buyer137 <;> omega) (by unfold buyer137; omega)
  intro budget
  have paid0 : Q P (value g137_0 n) :=
    cheap (x:=buyer137 n) low (g137_0_ticket n)
      (by unfold buyer137 g137_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g137_0 ⟨9999912425822975078261,26588814358957503287787⟩ ⟨269997635497220327112992,717897987691852588770249⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g137_1 n) :=
    cheap (x:=buyer137 n) low (g137_1_ticket n)
      (by unfold buyer137 g137_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g137_1 ⟨123455708960777470102,328256967394537077627⟩ ⟨9999912425822975078261,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g137_2 n) :=
    cheap (x:=buyer137 n) low (g137_2_ticket n)
      (by unfold buyer137 g137_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g137_2 ⟨123455708960777470102,328256967394537077627⟩ ⟨9999912425822975078257,26588814358957503287787⟩
    98 98 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g137_3 n) :=
    cheap (x:=buyer137 n) low (g137_3_ticket n)
      (by unfold buyer137 g137_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g137_3 ⟨9999912425822975078255,26588814358957503287787⟩ ⟨9999912425822975078257,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g137_4 n) :=
    cheap (x:=buyer137 n) low (g137_4_ticket n)
      (by unfold buyer137 g137_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g137_4 ⟨9999912425822975078255,26588814358957503287787⟩ ⟨89999211832406775704327,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b137 ⟨89999211832406775704327,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b137) ⟨269997635497220327112992,717897987691852588770249⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b137 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer138 (n : ℕ) : ℕ := 2232981345975534746002+4786794979138807529472*n
private def b138 : Form := ⟨2232981345975534746002,4786794979138807529472⟩
private def g138_0 : Form := ⟨631478640562500934999732690738,1353687432958563330602192338944⟩
private theorem g138_0_ticket (n : ℕ) : Ticket (value g138_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_1 : Form := ⟨665261448493828145514129483058,1426106925256758076683791106048⟩
private theorem g138_1_ticket (n : ℕ) : Ticket (value g138_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_2 : Form := ⟨7024351943512926965528900146,15057954996136362732070895616⟩
private theorem g138_2_ticket (n : ℕ) : Ticket (value g138_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_3 : Form := ⟨1387526309829713968499535922,2974410863434343255717707776⟩
private theorem g138_3_ticket (n : ℕ) : Ticket (value g138_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_4 : Form := ⟨599411365846436434393536122674,1284945493003636286470049759232⟩
private theorem g138_4_ticket (n : ℕ) : Ticket (value g138_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_5 : Form := ⟨1330522896987656291026597614130,2852213850513516153367582212096⟩
private theorem g138_5_ticket (n : ℕ) : Ticket (value g138_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:15285:15. -/
theorem pay138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer138 n)) : Q P (buyer138 n) := by
  apply transfer inv low (by constructor <;> unfold buyer138 <;> omega) (by unfold buyer138; omega)
  intro budget
  have paid0 : Q P (value g138_0 n) :=
    cheap (x:=buyer138 n) low (g138_0_ticket n)
      (by unfold buyer138 g138_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g138_0 ⟨4134452295945224732491,8862938119652501095929⟩ ⟨4134452295945224732492,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g138_1 n) :=
    cheap (x:=buyer138 n) low (g138_1_ticket n)
      (by unfold buyer138 g138_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g138_1 ⟨1378150765315074910835,2954312706550833698643⟩ ⟨4134452295945224732491,8862938119652501095929⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g138_2 n) :=
    cheap (x:=buyer138 n) low (g138_2_ticket n)
      (by unfold buyer138 g138_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g138_2 ⟨81378424541089858409273713,174449211009120179071170507⟩ ⟨1378150765315074910835,2954312706550833698643⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g138_3 n) :=
    cheap (x:=buyer138 n) low (g138_3_ticket n)
      (by unfold buyer138 g138_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g138_3 ⟨12403356887835674197463,26588814358957503287787⟩ ⟨81378424541089858409273713,174449211009120179071170507⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g138_4 n) :=
    cheap (x:=buyer138 n) low (g138_4_ticket n)
      (by unfold buyer138 g138_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g138_4 ⟨3014015723744068829981834,6461081889226673298932241⟩ ⟨12403356887835674197463,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g138_5 n) :=
    cheap (x:=buyer138 n) low (g138_5_ticket n)
      (by unfold buyer138 g138_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g138_5 ⟨1004671907914689609995333,2153693963075557766310747⟩ ⟨3014015723744068829981834,6461081889226673298932241⟩
    98 98 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b138 ⟨1004671907914689609995333,2153693963075557766310747⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b138) ⟨4134452295945224732492,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b138 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer139 (n : ℕ) : ℕ := 2281772530150106331538+4786794979138807529472*n
private def b139 : Form := ⟨2281772530150106331538,4786794979138807529472⟩
private def g139_0 : Form := ⟨430184401378584610809125560114,902458288639042220401461559296⟩
private theorem g139_0_ticket (n : ℕ) : Ticket (value g139_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_1 : Form := ⟨967914903101815374320484555058,2030531149437844995903288508416⟩
private theorem g139_1_ticket (n : ℕ) : Ticket (value g139_1 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_2 : Form := ⟨31865511213228489689559861298,66848762121410534844552708096⟩
private theorem g139_2_ticket (n : ℕ) : Ticket (value g139_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:15619:15. -/
theorem pay139 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer139 n)) : Q P (buyer139 n) := by
  apply transfer inv low (by constructor <;> unfold buyer139 <;> omega) (by unfold buyer139; omega)
  intro budget
  have paid0 : Q P (value g139_0 n) :=
    cheap (x:=buyer139 n) low (g139_0_ticket n)
      (by unfold buyer139 g139_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g139_0 ⟨4224791081710725689708,8862938119652501095929⟩ ⟨114069359206189593622052,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g139_1 n) :=
    cheap (x:=buyer139 n) low (g139_1_ticket n)
      (by unfold buyer139 g139_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g139_1 ⟨12674373245132177069117,26588814358957503287787⟩ ⟨114069359206189593622052,239299329230617529590083⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g139_2 n) :=
    cheap (x:=buyer139 n) low (g139_2_ticket n)
      (by unfold buyer139 g139_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g139_2 ⟨12674373245132177069117,26588814358957503287787⟩ ⟨1026624232855706342598715,2153693963075557766310747⟩
    91 91 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b139 ⟨1026624232855706342598715,2153693963075557766310747⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b139) ⟨4224791081710725689708,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b139 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2))).symm.trans hi.symm)


abbrev buyer140 (n : ℕ) : ℕ := 2580947216346281802130+4786794979138807529472*n
private def b140 : Form := ⟨2580947216346281802130,4786794979138807529472⟩
private def g140_0 : Form := ⟨2534312731346483070748103218,4700303586661678231257612288⟩
private theorem g140_0_ticket (n : ℕ) : Ticket (value g140_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_1 : Form := ⟨648784059224699666111565793330,1203277718185389627201948745728⟩
private theorem g140_1_ticket (n : ℕ) : Ticket (value g140_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_2 : Form := ⟨173204435732961202366529216818,321236373250909071617512439808⟩
private theorem g140_2_ticket (n : ℕ) : Ticket (value g140_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_3 : Form := ⟨136852887492710085820467529522,253816393679730624487911063552⟩
private theorem g140_3_ticket (n : ℕ) : Ticket (value g140_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_4 : Form := ⟨12829958202441570545665216306,23795286907474746045741662208⟩
private theorem g140_4_ticket (n : ℕ) : Ticket (value g140_4 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g140_4) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨113292607576242822590,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g140_5 : Form := ⟨692817742931844809465913397042,1284945493003636286470049759232⟩
private theorem g140_5_ticket (n : ℕ) : Ticket (value g140_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_6 : Form := ⟨1537858510754843653005405622834,2852213850513516153367582212096⟩
private theorem g140_6_ticket (n : ℕ) : Ticket (value g140_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:17667:15. -/
theorem pay140 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer140 n)) : Q P (buyer140 n) := by
  apply transfer inv low (by constructor <;> unfold buyer140 <;> omega) (by unfold buyer140; omega)
  intro budget
  have paid0 : Q P (value g140_0 n) :=
    cheap (x:=buyer140 n) low (g140_0_ticket n)
      (by unfold buyer140 g140_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g140_0 ⟨530969412687667445357,984770902183611232881⟩ ⟨4778724714189007008203,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g140_1 n) :=
    cheap (x:=buyer140 n) low (g140_1_ticket n)
      (by unfold buyer140 g140_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g140_1 ⟨530969412687667445357,984770902183611232881⟩ ⟨58996601409740827262,109418989131512359209⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g140_2 n) :=
    cheap (x:=buyer140 n) low (g140_2_ticket n)
      (by unfold buyer140 g140_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g140_2 ⟨387076701849309567664033,717897987691852588770249⟩ ⟨58996601409740827262,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g140_3 n) :=
    cheap (x:=buyer140 n) low (g140_3_ticket n)
      (by unfold buyer140 g140_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g140_3 ⟨1592908238063002336067,2954312706550833698643⟩ ⟨387076701849309567664033,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g140_4 n) :=
    cheap (x:=buyer140 n) low (g140_4_ticket n)
      (by unfold buyer140 g140_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g140_4 ⟨1592908238063002336066,2954312706550833698643⟩ ⟨1592908238063002336067,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g140_5 n) :=
    cheap (x:=buyer140 n) low (g140_5_ticket n)
      (by unfold buyer140 g140_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g140_5 ⟨3483690316643786108975261,6461081889226673298932241⟩ ⟨1592908238063002336066,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g140_6 n) :=
    cheap (x:=buyer140 n) low (g140_6_ticket n)
      (by unfold buyer140 g140_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g140_6 ⟨3483690316643786108979410,6461081889226673298932241⟩ ⟨3483690316643786108975261,6461081889226673298932241⟩
    98 98 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b140 ⟨3483690316643786108979410,6461081889226673298932241⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b140) ⟨4778724714189007008203,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b140 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer141 (n : ℕ) : ℕ := 2725859954972554295698+4786794979138807529472*n
private def b141 : Form := ⟨2725859954972554295698,4786794979138807529472⟩
private def g141_0 : Form := ⟨770862838523993631455170830130,1353687432958563330602192338944⟩
private theorem g141_0_ticket (n : ℕ) : Ticket (value g141_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g141_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:18659:15. -/
theorem pay141 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer141 n)) : Q P (buyer141 n) := by
  apply transfer inv low (by constructor <;> unfold buyer141 <;> omega) (by unfold buyer141; omega)
  intro budget
  have paid0 : Q P (value g141_0 n) :=
    cheap (x:=buyer141 n) low (g141_0_ticket n)
      (by unfold buyer141 g141_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g141_0 ⟨15141108952262023565546,26588814358957503287787⟩ ⟨136269980570358212089916,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b141 ⟨15141108952262023565546,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b141) ⟨136269980570358212089916,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b141 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer142 (n : ℕ) : ℕ := 2819352044408859130258+4786794979138807529472*n
private def b142 : Form := ⟨2819352044408859130258,4786794979138807529472⟩
private def g142_0 : Form := ⟨2768409882635297123281441330,4700303586661678231257612288⟩
private theorem g142_0_ticket (n : ℕ) : Ticket (value g142_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_1 : Form := ⟨896964801973836267943976182066,1522898362078383746927466381312⟩
private theorem g142_1_ticket (n : ℕ) : Ticket (value g142_1 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_1) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_2 : Form := ⟨1259934097697130779663397958450,2139160387885137115025686659072⟩
private theorem g142_2_ticket (n : ℕ) : Ticket (value g142_2 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_3 : Form := ⟨756814051665424351077709796146,1284945493003636286470049759232⟩
private theorem g142_3_ticket (n : ℕ) : Ticket (value g142_3 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_3) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_4 : Form := ⟨314983524424282694915958376498,534790096971284278756421664768⟩
private theorem g142_4_ticket (n : ℕ) : Ticket (value g142_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:19299:15. -/
theorem pay142 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer142 n)) : Q P (buyer142 n) := by
  apply transfer inv low (by constructor <;> unfold buyer142 <;> omega) (by unfold buyer142; omega)
  intro budget
  have paid0 : Q P (value g142_0 n) :=
    cheap (x:=buyer142 n) low (g142_0_ticket n)
      (by unfold buyer142 g142_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g142_0 ⟨64446179970001696715,109418989131512359209⟩ ⟨46981265198131236904910,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g142_1 n) :=
    cheap (x:=buyer142 n) low (g142_1_ticket n)
      (by unfold buyer142 g142_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g142_1 ⟨580015619730015270431,984770902183611232881⟩ ⟨64446179970001696715,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g142_2 n) :=
    cheap (x:=buyer142 n) low (g142_2_ticket n)
      (by unfold buyer142 g142_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g142_2 ⟨580015619730015270431,984770902183611232881⟩ ⟨15660421732710412301630,26588814358957503287787⟩
    96 96 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g142_3 n) :=
    cheap (x:=buyer142 n) low (g142_3_ticket n)
      (by unfold buyer142 g142_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g142_3 ⟨15660421732710412301630,26588814358957503287787⟩ ⟨5220140577570137433878,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g142_4 n) :=
    cheap (x:=buyer142 n) low (g142_4_ticket n)
      (by unfold buyer142 g142_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g142_4 ⟨5220140577570137433878,8862938119652501095929⟩ ⟨140943795594393710714716,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b142 ⟨140943795594393710714716,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b142) ⟨46981265198131236904910,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b142 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer143 (n : ℕ) : ℕ := 2880121902542457272722+4786794979138807529472*n
private def b143 : Form := ⟨2880121902542457272722,4786794979138807529472⟩
private def g143_0 : Form := ⟨2828081705512837960201703986,4700303586661678231257612288⟩
private theorem g143_0_ticket (n : ℕ) : Ticket (value g143_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_1 : Form := ⟨723988916611286517811687589938,1203277718185389627201948745728⟩
private theorem g143_1_ticket (n : ℕ) : Ticket (value g143_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_2 : Form := ⟨916298472586159499106141282610,1522898362078383746927466381312⟩
private theorem g143_2_ticket (n : ℕ) : Ticket (value g143_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_3 : Form := ⟨14317163634158742173524070194,23795286907474746045741662208⟩
private theorem g143_3_ticket (n : ℕ) : Ticket (value g143_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g143_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨126425104089655188926,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g143_4 : Form := ⟨773126836244572077370291506994,1284945493003636286470049759232⟩
private theorem g143_4_ticket (n : ℕ) : Ticket (value g143_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_5 : Form := ⟨1716121876411938412590879511090,2852213850513516153367582212096⟩
private theorem g143_5_ticket (n : ℕ) : Ticket (value g143_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:19715:15. -/
theorem pay143 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer143 n)) : Q P (buyer143 n) := by
  apply transfer inv low (by constructor <;> unfold buyer143 <;> omega) (by unfold buyer143; omega)
  intro budget
  have paid0 : Q P (value g143_0 n) :=
    cheap (x:=buyer143 n) low (g143_0_ticket n)
      (by unfold buyer143 g143_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g143_0 ⟨197505864691381049137,328256967394537077627⟩ ⟨15997975040001864980096,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g143_1 n) :=
    cheap (x:=buyer143 n) low (g143_1_ticket n)
      (by unfold buyer143 g143_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g143_1 ⟨197505864691381049137,328256967394537077627⟩ ⟨1777552782222429442241,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g143_2 n) :=
    cheap (x:=buyer143 n) low (g143_2_ticket n)
      (by unfold buyer143 g143_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g143_2 ⟨1777552782222429442232,2954312706550833698643⟩ ⟨1777552782222429442241,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g143_3 n) :=
    cheap (x:=buyer143 n) low (g143_3_ticket n)
      (by unfold buyer143 g143_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g143_3 ⟨1777552782222429442231,2954312706550833698643⟩ ⟨1777552782222429442232,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g143_4 n) :=
    cheap (x:=buyer143 n) low (g143_4_ticket n)
      (by unfold buyer143 g143_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g143_4 ⟨1295835978240151063386175,2153693963075557766310747⟩ ⟨1777552782222429442231,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g143_5 n) :=
    cheap (x:=buyer143 n) low (g143_5_ticket n)
      (by unfold buyer143 g143_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g143_5 ⟨3887507934720453190162675,6461081889226673298932241⟩ ⟨1295835978240151063386175,2153693963075557766310747⟩
    98 98 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b143 ⟨3887507934720453190162675,6461081889226673298932241⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b143) ⟨15997975040001864980096,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b143 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths17
