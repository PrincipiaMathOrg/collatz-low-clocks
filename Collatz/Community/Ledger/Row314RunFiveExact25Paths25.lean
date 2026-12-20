import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths25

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


abbrev buyer200 (n : ℕ) : ℕ := 126962470380460177810+299174686196175470592*n
private def b200 : Form := ⟨126962470380460177810,299174686196175470592⟩
private def g200_0 : Form := ⟨124668417490499575040741938,293768974166354889453600768⟩
private theorem g200_0_ticket (n : ℕ) : Ticket (value g200_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_1 : Form := ⟨31915114877567891210481305650,75204857386586851700121796608⟩
private theorem g200_1_ticket (n : ℕ) : Ticket (value g200_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_2 : Form := ⟨14184495501141284982322919218,33424381060705267422276354048⟩
private theorem g200_2_ticket (n : ℕ) : Ticket (value g200_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_3 : Form := ⟨60588850900382793469262967346,142771721444848476274449973248⟩
private theorem g200_3_ticket (n : ℕ) : Ticket (value g200_3 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_3) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_4 : Form := ⟨5049070908365232789105247282,11897643453737373022870831104⟩
private theorem g200_4_ticket (n : ℕ) : Ticket (value g200_4 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_4) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_5 : Form := ⟨7092247750570642491210884914,16712190530352633711138177024⟩
private theorem g200_5_ticket (n : ℕ) : Ticket (value g200_5 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_6 : Form := ⟨17952252118631938805877552178,42302732279955104081318510592⟩
private theorem g200_6_ticket (n : ℕ) : Ticket (value g200_6 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_7 : Form := ⟨3546123875285321245605442354,8356095265176316855569088512⟩
private theorem g200_7_ticket (n : ℕ) : Ticket (value g200_7 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_7) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1738:12. -/
theorem pay200 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer200 n)) : Q P (buyer200 n) := by
  apply transfer inv low (by constructor <;> unfold buyer200 <;> omega) (by unfold buyer200; omega)
  intro budget
  have paid0 : Q P (value g200_0 n) :=
    cheap (x:=buyer200 n) low (g200_0_ticket n)
      (by unfold buyer200 g200_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g200_0 ⟨5159417931933278182,12157665459056928801⟩ ⟨417912852486595532744,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g200_1 n) :=
    cheap (x:=buyer200 n) low (g200_1_ticket n)
      (by unfold buyer200 g200_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g200_1 ⟨5159417931933278182,12157665459056928801⟩ ⟨573268659103697576,1350851717672992089⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g200_2 n) :=
    cheap (x:=buyer200 n) low (g200_2_ticket n)
      (by unfold buyer200 g200_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g200_2 ⟨573268659103697576,1350851717672992089⟩ ⟨139304284162198510913,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g200_3 n) :=
    cheap (x:=buyer200 n) low (g200_3_ticket n)
      (by unfold buyer200 g200_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g200_3 ⟨139304284162198510913,328256967394537077627⟩ ⟨304658469462728143358758,717897987691852588770249⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g200_4 n) :=
    cheap (x:=buyer200 n) low (g200_4_ticket n)
      (by unfold buyer200 g200_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g200_4 ⟨46434761387399503637,109418989131512359209⟩ ⟨304658469462728143358758,717897987691852588770249⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g200_5 n) :=
    cheap (x:=buyer200 n) low (g200_5_ticket n)
      (by unfold buyer200 g200_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g200_5 ⟨46434761387399503637,109418989131512359209⟩ ⟨913975408388184430084928,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g200_6 n) :=
    cheap (x:=buyer200 n) low (g200_6_ticket n)
      (by unfold buyer200 g200_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g200_6 ⟨913975408388184430084928,2153693963075557766310747⟩ ⟨8225778675493659870764336,19383245667680019896796723⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g200_7 n) :=
    cheap (x:=buyer200 n) low (g200_7_ticket n)
      (by unfold buyer200 g200_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g200_7 ⟨3761215672379359794695,8862938119652501095929⟩ ⟨8225778675493659870764336,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b200 ⟨3761215672379359794695,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b200) ⟨417912852486595532744,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b200 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer201 (n : ℕ) : ℕ := 128131121498413988242+299174686196175470592*n
private def b201 : Form := ⟨128131121498413988242,299174686196175470592⟩
private def g201_0 : Form := ⟨125815952545836898827670066,293768974166354889453600768⟩
private theorem g201_0_ticket (n : ℕ) : Ticket (value g201_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_1 : Form := ⟨42945178468978994799969079858,100273143182115802266829062144⟩
private theorem g201_1_ticket (n : ℕ) : Ticket (value g201_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_2 : Form := ⟨72469988666402053724937425458,169210929119820416325274042368⟩
private theorem g201_2_ticket (n : ℕ) : Ticket (value g201_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_3 : Form := ⟨34394936027218162217164984114,80309093312727267904378109952⟩
private theorem g201_3_ticket (n : ℕ) : Ticket (value g201_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_4 : Form := ⟨76346983944851546311169446450,178263365657094759585473888256⟩
private theorem g201_4_ticket (n : ℕ) : Ticket (value g201_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1754:12. -/
theorem pay201 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer201 n)) : Q P (buyer201 n) := by
  apply transfer inv low (by constructor <;> unfold buyer201 <;> omega) (by unfold buyer201; omega)
  intro budget
  have paid0 : Q P (value g201_0 n) :=
    cheap (x:=buyer201 n) low (g201_0_ticket n)
      (by unfold buyer201 g201_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g201_0 ⟨46862179313694473791,109418989131512359209⟩ ⟨421759613823250264123,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g201_1 n) :=
    cheap (x:=buyer201 n) low (g201_1_ticket n)
      (by unfold buyer201 g201_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g201_1 ⟨421759613823250264112,984770902183611232881⟩ ⟨46862179313694473791,109418989131512359209⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g201_2 n) :=
    cheap (x:=buyer201 n) low (g201_2_ticket n)
      (by unfold buyer201 g201_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g201_2 ⟨140586537941083421372,328256967394537077627⟩ ⟨421759613823250264112,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g201_3 n) :=
    cheap (x:=buyer201 n) low (g201_3_ticket n)
      (by unfold buyer201 g201_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g201_3 ⟨922388275431448327613081,2153693963075557766310747⟩ ⟨140586537941083421372,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g201_4 n) :=
    cheap (x:=buyer201 n) low (g201_4_ticket n)
      (by unfold buyer201 g201_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g201_4 ⟨11387509573227757131299,26588814358957503287787⟩ ⟨922388275431448327613081,2153693963075557766310747⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b201 ⟨11387509573227757131299,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b201) ⟨421759613823250264123,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b201 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer202 (n : ℕ) : ℕ := 134485661952287832466+299174686196175470592*n
private def b202 : Form := ⟨134485661952287832466,299174686196175470592⟩
private def g202_0 : Form := ⟨132055674409233596919091762,293768974166354889453600768⟩
private theorem g202_0_ticket (n : ℕ) : Ticket (value g202_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_1 : Form := ⟨20033334902971141221115961650,44565841414273689896368472064⟩
private theorem g202_1_ticket (n : ℕ) : Ticket (value g202_1 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_1) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_2 : Form := ⟨38032034229859275911665902898,84605464559910208162637021184⟩
private theorem g202_2_ticket (n : ℕ) : Ticket (value g202_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_3 : Form := ⟨76064068459718551827305537842,169210929119820416325274042368⟩
private theorem g202_3_ticket (n : ℕ) : Ticket (value g202_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_4 : Form := ⟨15025001177228355916508825650,33424381060705267422276354048⟩
private theorem g202_4_ticket (n : ℕ) : Ticket (value g202_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1841:12. -/
theorem pay202 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer202 n)) : Q P (buyer202 n) := by
  apply transfer inv low (by constructor <;> unfold buyer202 <;> omega) (by unfold buyer202; omega)
  intro budget
  have paid0 : Q P (value g202_0 n) :=
    cheap (x:=buyer202 n) low (g202_0_ticket n)
      (by unfold buyer202 g202_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g202_0 ⟨49186264287923373998,109418989131512359209⟩ ⟨147558792863770121998,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g202_1 n) :=
    cheap (x:=buyer202 n) low (g202_1_ticket n)
      (by unfold buyer202 g202_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g202_1 ⟨49186264287923373997,109418989131512359209⟩ ⟨49186264287923373998,109418989131512359209⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g202_2 n) :=
    cheap (x:=buyer202 n) low (g202_2_ticket n)
      (by unfold buyer202 g202_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g202_2 ⟨16395421429307791334,36472996377170786403⟩ ⟨49186264287923373997,109418989131512359209⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g202_3 n) :=
    cheap (x:=buyer202 n) low (g202_3_ticket n)
      (by unfold buyer202 g202_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g202_3 ⟨16395421429307791334,36472996377170786403⟩ ⟨3984087407321793293927,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g202_4 n) :=
    cheap (x:=buyer202 n) low (g202_4_ticket n)
      (by unfold buyer202 g202_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g202_4 ⟨3984087407321793293927,8862938119652501095929⟩ ⟨35856786665896139645389,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b202 ⟨35856786665896139645389,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b202) ⟨147558792863770121998,328256967394537077627⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b202 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer203 (n : ℕ) : ℕ := 136896004883067566482+299174686196175470592*n
private def b203 : Form := ⟨136896004883067566482,299174686196175470592⟩
private def g203_0 : Form := ⟨134422465460866827229631026,293768974166354889453600768⟩
private theorem g203_0_ticket (n : ℕ) : Ticket (value g203_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_1 : Form := ⟨34412151157981907770836912178,75204857386586851700121796608⟩
private theorem g203_1_ticket (n : ℕ) : Ticket (value g203_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_2 : Form := ⟨43552878809320852023189643570,95181147629898984182966648832⟩
private theorem g203_2_ticket (n : ℕ) : Ticket (value g203_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_3 : Form := ⟨36747741495364468894051061554,80309093312727267904378109952⟩
private theorem g203_3_ticket (n : ℕ) : Ticket (value g203_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_4 : Form := ⟨81569543485586744345900126770,178263365657094759585473888256⟩
private theorem g203_4_ticket (n : ℕ) : Ticket (value g203_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1874:12. -/
theorem pay203 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer203 n)) : Q P (buyer203 n) := by
  apply transfer inv low (by constructor <;> unfold buyer203 <;> omega) (by unfold buyer203; omega)
  intro budget
  have paid0 : Q P (value g203_0 n) :=
    cheap (x:=buyer203 n) low (g203_0_ticket n)
      (by unfold buyer203 g203_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g203_0 ⟨5563090417878527771,12157665459056928801⟩ ⟨450610323848160749461,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g203_1 n) :=
    cheap (x:=buyer203 n) low (g203_1_ticket n)
      (by unfold buyer203 g203_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g203_1 ⟨5563090417878527771,12157665459056928801⟩ ⟨1854363472626175924,4052555153018976267⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g203_2 n) :=
    cheap (x:=buyer203 n) low (g203_2_ticket n)
      (by unfold buyer203 g203_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g203_2 ⟨150203441282720249819,328256967394537077627⟩ ⟨1854363472626175924,4052555153018976267⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g203_3 n) :=
    cheap (x:=buyer203 n) low (g203_3_ticket n)
      (by unfold buyer203 g203_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g203_3 ⟨109498308695103062116441,239299329230617529590083⟩ ⟨150203441282720249819,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g203_4 n) :=
    cheap (x:=buyer203 n) low (g203_4_ticket n)
      (by unfold buyer203 g203_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g203_4 ⟨109498308695103062118901,239299329230617529590083⟩ ⟨109498308695103062116441,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b203 ⟨109498308695103062118901,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b203) ⟨450610323848160749461,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b203 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer204 (n : ℕ) : ℕ := 145149603403616352658+299174686196175470592*n
private def b204 : Form := ⟨145149603403616352658,299174686196175470592⟩
private def g204_0 : Form := ⟨142526931789186676474810930,293768974166354889453600768⟩
private theorem g204_0_ticket (n : ℕ) : Ticket (value g204_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_1 : Form := ⟨36486894538031789177602967602,75204857386586851700121796608⟩
private theorem g204_1_ticket (n : ℕ) : Ticket (value g204_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_2 : Form := ⟨1710323181470240115459770674,3525227689996258673443209216⟩
private theorem g204_2_ticket (n : ℕ) : Ticket (value g204_2 n) := by
  let r := Row314JointInterior.b124416_6322[19]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_2) (r:=r) .b124416_6322Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_3 : Form := ⟨12162298179343929709939520050,25068285795528950566707265536⟩
private theorem g204_3_ticket (n : ℕ) : Ticket (value g204_3 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_3) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_4 : Form := ⟨481028394788505032487805234,991470287811447751905902592⟩
private theorem g204_4_ticket (n : ℕ) : Ticket (value g204_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_5 : Form := ⟨427580795367560028880097074,881306922499064668360802304⟩
private theorem g204_5_ticket (n : ℕ) : Ticket (value g204_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_6 : Form := ⟨962056789577010065510834482,1982940575622895503811805184⟩
private theorem g204_6_ticket (n : ℕ) : Ticket (value g204_6 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_6) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_7 : Form := ⟨24324596358687859434451605298,50136571591057901133414531072⟩
private theorem g204_7_ticket (n : ℕ) : Ticket (value g204_7 n) := by
  let r := Row314JointInterior.b124416_32946[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_7) (r:=r) .b124416_32946Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_8 : Form := ⟨82095512710571525651399778610,169210929119820416325274042368⟩
private theorem g204_8_ticket (n : ℕ) : Ticket (value g204_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_9 : Form := ⟨16216397572458572968181762098,33424381060705267422276354048⟩
private theorem g204_9_ticket (n : ℕ) : Ticket (value g204_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1987:12. -/
theorem pay204 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer204 n)) : Q P (buyer204 n) := by
  apply transfer inv low (by constructor <;> unfold buyer204 <;> omega) (by unfold buyer204; omega)
  intro budget
  have paid0 : Q P (value g204_0 n) :=
    cheap (x:=buyer204 n) low (g204_0_ticket n)
      (by unfold buyer204 g204_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g204_0 ⟨159259358596094929939,328256967394537077627⟩ ⟨53086452865364976647,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g204_1 n) :=
    cheap (x:=buyer204 n) low (g204_1_ticket n)
      (by unfold buyer204 g204_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g204_1 ⟨159259358596094929939,328256967394537077627⟩ ⟨17695484288454992219,36472996377170786403⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g204_2 n) :=
    cheap (x:=buyer204 n) low (g204_2_ticket n)
      (by unfold buyer204 g204_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g204_2 ⟨17695484288454992219,36472996377170786403⟩ ⟨1433334227364854367554,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g204_3 n) :=
    cheap (x:=buyer204 n) low (g204_3_ticket n)
      (by unfold buyer204 g204_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g204_3 ⟨17695484288454992195,36472996377170786403⟩ ⟨1433334227364854367554,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g204_4 n) :=
    cheap (x:=buyer204 n) low (g204_4_ticket n)
      (by unfold buyer204 g204_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g204_4 ⟨17695484288454992195,36472996377170786403⟩ ⟨53086452865364976581,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g204_5 n) :=
    cheap (x:=buyer204 n) low (g204_5_ticket n)
      (by unfold buyer204 g204_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g204_5 ⟨53086452865364976581,109418989131512359209⟩ ⟨1966164920939443580,4052555153018976267⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g204_6 n) :=
    cheap (x:=buyer204 n) low (g204_6_ticket n)
      (by unfold buyer204 g204_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g204_6 ⟨53086452865364976608,109418989131512359209⟩ ⟨1966164920939443580,4052555153018976267⟩
    78 78 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g204_7 n) :=
    cheap (x:=buyer204 n) low (g204_7_ticket n)
      (by unfold buyer204 g204_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g204_7 ⟨53086452865364976650,109418989131512359209⟩ ⟨53086452865364976608,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g204_8 n) :=
    cheap (x:=buyer204 n) low (g204_8_ticket n)
      (by unfold buyer204 g204_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g204_8 ⟨53086452865364976650,109418989131512359209⟩ ⟨4300002682094563108382,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g204_9 n) :=
    cheap (x:=buyer204 n) low (g204_9_ticket n)
      (by unfold buyer204 g204_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g204_9 ⟨4300002682094563108382,8862938119652501095929⟩ ⟨116100072416553203926442,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b204 ⟨116100072416553203926442,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b204) ⟨53086452865364976647,109418989131512359209⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b204 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer205 (n : ℕ) : ℕ := 145660888267721144722+299174686196175470592*n
private def b205 : Form := ⟨145660888267721144722,299174686196175470592⟩
private def g205_0 : Form := ⟨143028978375896755631591986,293768974166354889453600768⟩
private theorem g205_0_ticket (n : ℕ) : Ticket (value g205_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_1 : Form := ⟨36615418464229569441738917938,75204857386586851700121796608⟩
private theorem g205_1_ticket (n : ℕ) : Ticket (value g205_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_2 : Form := ⟨9775136740877693892785152306,20077273328181816976094527488⟩
private theorem g205_2_ticket (n : ℕ) : Ticket (value g205_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_3 : Form := ⟨32547038634870728392909654066,66848762121410534844552708096⟩
private theorem g205_3_ticket (n : ℕ) : Ticket (value g205_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1994:12. -/
theorem pay205 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer205 n)) : Q P (buyer205 n) := by
  apply transfer inv low (by constructor <;> unfold buyer205 <;> omega) (by unfold buyer205; omega)
  intro budget
  have paid0 : Q P (value g205_0 n) :=
    cheap (x:=buyer205 n) low (g205_0_ticket n)
      (by unfold buyer205 g205_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g205_0 ⟨1973090674374778744,4052555153018976267⟩ ⟨479461033873071234799,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g205_1 n) :=
    cheap (x:=buyer205 n) low (g205_1_ticket n)
      (by unfold buyer205 g205_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g205_1 ⟨1973090674374778744,4052555153018976267⟩ ⟨1973090674374778745,4052555153018976267⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g205_2 n) :=
    cheap (x:=buyer205 n) low (g205_2_ticket n)
      (by unfold buyer205 g205_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g205_2 ⟨38836343743718770018091,79766443076872509863361⟩ ⟨1973090674374778745,4052555153018976267⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g205_3 n) :=
    cheap (x:=buyer205 n) low (g205_3_ticket n)
      (by unfold buyer205 g205_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g205_3 ⟨38836343743718770018091,79766443076872509863361⟩ ⟨4315149304857641113190,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b205 ⟨4315149304857641113190,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b205) ⟨479461033873071234799,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b205 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer206 (n : ℕ) : ℕ := 164505387544726337938+299174686196175470592*n
private def b206 : Form := ⟨164505387544726337938,299174686196175470592⟩
private def g206_0 : Form := ⟨93042997138489594578694119730,169210929119820416325274042368⟩
private theorem g206_0_ticket (n : ℕ) : Ticket (value g206_0 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g206_0) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g206_1 : Form := ⟨18378863632294240904437434418,33424381060705267422276354048⟩
private theorem g206_1_ticket (n : ℕ) : Ticket (value g206_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g206_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2252:12. -/
theorem pay206 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer206 n)) : Q P (buyer206 n) := by
  apply transfer inv low (by constructor <;> unfold buyer206 <;> omega) (by unfold buyer206; omega)
  intro budget
  have paid0 : Q P (value g206_0 n) :=
    cheap (x:=buyer206 n) low (g206_0_ticket n)
      (by unfold buyer206 g206_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g206_0 ⟨60165562269625419809,109418989131512359209⟩ ⟨1624470181279886334827,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g206_1 n) :=
    cheap (x:=buyer206 n) low (g206_1_ticket n)
      (by unfold buyer206 g206_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g206_1 ⟨1624470181279886334827,2954312706550833698643⟩ ⟨4873410543839659004486,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b206 ⟨4873410543839659004486,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b206) ⟨60165562269625419809,109418989131512359209⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b206 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1)).symm.trans hi.symm)


abbrev buyer207 (n : ℕ) : ℕ := 164943631713959016850+299174686196175470592*n
private def b207 : Form := ⟨164943631713959016850,299174686196175470592⟩
private def g207_0 : Form := ⟨161963306788962598115906098,293768974166354889453600768⟩
private theorem g207_0_ticket (n : ℕ) : Ticket (value g207_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_1 : Form := ⟨41462606537974425117723330610,75204857386586851700121796608⟩
private theorem g207_1_ticket (n : ℕ) : Ticket (value g207_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_2 : Form := ⟨11069179748358162565072494898,20077273328181816976094527488⟩
private theorem g207_2_ticket (n : ℕ) : Ticket (value g207_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_3 : Form := ⟨8746018566603980298328885042,15863524604983164030494441472⟩
private theorem g207_3_ticket (n : ℕ) : Ticket (value g207_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_4 : Form := ⟨44276718993432650260086509362,80309093312727267904378109952⟩
private theorem g207_4_ticket (n : ℕ) : Ticket (value g207_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_5 : Form := ⟨98281734015939378057038303794,178263365657094759585473888256⟩
private theorem g207_5_ticket (n : ℕ) : Ticket (value g207_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2258:12. -/
theorem pay207 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer207 n)) : Q P (buyer207 n) := by
  apply transfer inv low (by constructor <;> unfold buyer207 <;> omega) (by unfold buyer207; omega)
  intro budget
  have paid0 : Q P (value g207_0 n) :=
    cheap (x:=buyer207 n) low (g207_0_ticket n)
      (by unfold buyer207 g207_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g207_0 ⟨60325843991986033615,109418989131512359209⟩ ⟨4886393363350868722895,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g207_1 n) :=
    cheap (x:=buyer207 n) low (g207_1_ticket n)
      (by unfold buyer207 g207_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g207_1 ⟨60325843991986033615,109418989131512359209⟩ ⟨20108614663995344540,36472996377170786403⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g207_2 n) :=
    cheap (x:=buyer207 n) low (g207_2_ticket n)
      (by unfold buyer207 g207_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g207_2 ⟨131932620810473455516126,239299329230617529590083⟩ ⟨20108614663995344540,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g207_3 n) :=
    cheap (x:=buyer207 n) low (g207_3_ticket n)
      (by unfold buyer207 g207_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g207_3 ⟨60325843991986033616,109418989131512359209⟩ ⟨131932620810473455516126,239299329230617529590083⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g207_4 n) :=
    cheap (x:=buyer207 n) low (g207_4_ticket n)
      (by unfold buyer207 g207_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g207_4 ⟨131932620810473455515512,239299329230617529590083⟩ ⟨60325843991986033616,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g207_5 n) :=
    cheap (x:=buyer207 n) low (g207_5_ticket n)
      (by unfold buyer207 g207_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g207_5 ⟨4886393363350868722888,8862938119652501095929⟩ ⟨131932620810473455515512,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b207 ⟨4886393363350868722888,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b207) ⟨4886393363350868722895,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b207 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths25
