import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths8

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


abbrev buyer64 (n : ℕ) : ℕ := 66886498848147110290+598349372392350941184*n
private def b64 : Form := ⟨66886498848147110290,598349372392350941184⟩
private def g64_0 : Form := ⟨19927174576982175022575084850,178263365657094759585473888256⟩
private theorem g64_0_ticket (n : ℕ) : Ticket (value g64_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_1 : Form := ⟨210406732248584113015861810,1882244374517045341508861952⟩
private theorem g64_1_ticket (n : ℕ) : Ticket (value g64_1 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_1) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_2 : Form := ⟨41561823654041306274738226,371801357929292906964713472⟩
private theorem g64_2_ticket (n : ℕ) : Ticket (value g64_2 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_3 : Form := ⟨14379985107114170475357121330,128639638970899317558746284032⟩
private theorem g64_3_ticket (n : ℕ) : Ticket (value g64_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_4 : Form := ⟨13649751488393529005905392178,122107157304408336588966199296⟩
private theorem g64_4_ticket (n : ℕ) : Ticket (value g64_4 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_5 : Form := ⟨2524880786983009356441281842,22586932494204544098106343424⟩
private theorem g64_5_ticket (n : ℕ) : Ticket (value g64_5 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_5) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_6 : Form := ⟨37830495485989597892724953650,338421858239640832650548084736⟩
private theorem g64_6_ticket (n : ℕ) : Ticket (value g64_6 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_6) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_7 : Form := ⟨17954707818545844312423518002,160618186625454535808756219904⟩
private theorem g64_7_ticket (n : ℕ) : Ticket (value g64_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_8 : Form := ⟨39854349153964350043488817714,356526731314189519170947776512⟩
private theorem g64_8_ticket (n : ℕ) : Ticket (value g64_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:457:12. -/
theorem pay64 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer64 n)) : Q P (buyer64 n) := by
  apply transfer inv low (by constructor <;> unfold buyer64 <;> omega) (by unfold buyer64; omega)
  intro budget
  have paid0 : Q P (value g64_0 n) :=
    cheap (x:=buyer64 n) low (g64_0_ticket n)
      (by unfold buyer64 g64_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g64_0 ⟨36694212920698041305,328256967394537077627⟩ ⟨110082638762094123911,984770902183611232881⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g64_1 n) :=
    cheap (x:=buyer64 n) low (g64_1_ticket n)
      (by unfold buyer64 g64_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g64_1 ⟨240750730972699848957635,2153693963075557766310747⟩ ⟨36694212920698041305,328256967394537077627⟩
    70 70 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g64_2 n) :=
    cheap (x:=buyer64 n) low (g64_2_ticket n)
      (by unfold buyer64 g64_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g64_2 ⟨12231404306899347101,109418989131512359209⟩ ⟨240750730972699848957635,2153693963075557766310747⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g64_3 n) :=
    cheap (x:=buyer64 n) low (g64_3_ticket n)
      (by unfold buyer64 g64_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g64_3 ⟨12231404306899347101,109418989131512359209⟩ ⟨240750730972699848981550,2153693963075557766310747⟩
    65 65 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g64_4 n) :=
    cheap (x:=buyer64 n) low (g64_4_ticket n)
      (by unfold buyer64 g64_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g64_4 ⟨240750730972699848981550,2153693963075557766310747⟩ ⟨240750730972699848981551,2153693963075557766310747⟩
    57 57 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g64_5 n) :=
    cheap (x:=buyer64 n) low (g64_5_ticket n)
      (by unfold buyer64 g64_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g64_5 ⟨240750730972699848981551,2153693963075557766310747⟩ ⟨330247916286282371717,2954312706550833698643⟩
    72 72 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g64_6 n) :=
    cheap (x:=buyer64 n) low (g64_6_ticket n)
      (by unfold buyer64 g64_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g64_6 ⟨990743748858847115153,8862938119652501095929⟩ ⟨330247916286282371717,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g64_7 n) :=
    cheap (x:=buyer64 n) low (g64_7_ticket n)
      (by unfold buyer64 g64_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g64_7 ⟨722252192918099546942725,6461081889226673298932241⟩ ⟨990743748858847115153,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g64_8 n) :=
    cheap (x:=buyer64 n) low (g64_8_ticket n)
      (by unfold buyer64 g64_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g64_8 ⟨26750081219188872110221,239299329230617529590083⟩ ⟨722252192918099546942725,6461081889226673298932241⟩
    95 95 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b64 ⟨26750081219188872110221,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b64) ⟨110082638762094123911,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b64 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer65 (n : ℕ) : ℕ := 98732241812388444562+598349372392350941184*n
private def b65 : Form := ⟨98732241812388444562,598349372392350941184⟩
private def g65_0 : Form := ⟨96948273810007347312759346,587537948332709778907201536⟩
private theorem g65_0_ticket (n : ℕ) : Ticket (value g65_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_1 : Form := ⟨24818758095361880912117762098,150409714773173703400243593216⟩
private theorem g65_1_ticket (n : ℕ) : Ticket (value g65_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_2 : Form := ⟨6625808588202689642994934066,40154546656363633952189054976⟩
private theorem g65_2_ticket (n : ℕ) : Ticket (value g65_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_3 : Form := ⟨5235206785740396754958960434,31727049209966328060988882944⟩
private theorem g65_3_ticket (n : ℕ) : Ticket (value g65_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_4 : Form := ⟨26503234352810758571776266034,160618186625454535808756219904⟩
private theorem g65_4_ticket (n : ℕ) : Ticket (value g65_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_5 : Form := ⟨58829648818635569569676956210,356526731314189519170947776512⟩
private theorem g65_5_ticket (n : ℕ) : Ticket (value g65_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:675:12. -/
theorem pay65 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer65 n)) : Q P (buyer65 n) := by
  apply transfer inv low (by constructor <;> unfold buyer65 <;> omega) (by unfold buyer65; omega)
  intro budget
  have paid0 : Q P (value g65_0 n) :=
    cheap (x:=buyer65 n) low (g65_0_ticket n)
      (by unfold buyer65 g65_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g65_0 ⟨162494761974014838941,984770902183611232881⟩ ⟨4387358573298400651427,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g65_1 n) :=
    cheap (x:=buyer65 n) low (g65_1_ticket n)
      (by unfold buyer65 g65_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g65_1 ⟨162494761974014838941,984770902183611232881⟩ ⟨18054973552668315439,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g65_2 n) :=
    cheap (x:=buyer65 n) low (g65_2_ticket n)
      (by unfold buyer65 g65_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g65_2 ⟨39486227159685605861893,239299329230617529590083⟩ ⟨18054973552668315439,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g65_3 n) :=
    cheap (x:=buyer65 n) low (g65_3_ticket n)
      (by unfold buyer65 g65_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g65_3 ⟨54164920658004946313,328256967394537077627⟩ ⟨39486227159685605861893,239299329230617529590083⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g65_4 n) :=
    cheap (x:=buyer65 n) low (g65_4_ticket n)
      (by unfold buyer65 g65_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g65_4 ⟨118458681479056817584762,717897987691852588770249⟩ ⟨54164920658004946313,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g65_5 n) :=
    cheap (x:=buyer65 n) low (g65_5_ticket n)
      (by unfold buyer65 g65_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g65_5 ⟨39486227159685605862818,239299329230617529590083⟩ ⟨118458681479056817584762,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b65 ⟨39486227159685605862818,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b65) ⟨4387358573298400651427,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b65 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer66 (n : ℕ) : ℕ := 104283334622669044114+598349372392350941184*n
private def b66 : Form := ⟨104283334622669044114,598349372392350941184⟩
private def g66_0 : Form := ⟨4915155135497262494432062258,28201821519970069387545673728⟩
private theorem g66_0_ticket (n : ℕ) : Ticket (value g66_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_1 : Form := ⟨104856642890608266551136916018,601638859092694813600974372864⟩
private theorem g66_1_ticket (n : ℕ) : Ticket (value g66_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:713:12. -/
theorem pay66 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer66 n)) : Q P (buyer66 n) := by
  apply transfer inv low (by constructor <;> unfold buyer66 <;> omega) (by unfold buyer66; omega)
  intro budget
  have paid0 : Q P (value g66_0 n) :=
    cheap (x:=buyer66 n) low (g66_0_ticket n)
      (by unfold buyer66 g66_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g66_0 ⟨57210273382856608655,328256967394537077627⟩ ⟨171630820148569825967,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g66_1 n) :=
    cheap (x:=buyer66 n) low (g66_1_ticket n)
      (by unfold buyer66 g66_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g66_1 ⟨41706289296102467709602,239299329230617529590083⟩ ⟨57210273382856608655,328256967394537077627⟩
    91 91 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b66 ⟨41706289296102467709602,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b66) ⟨171630820148569825967,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b66 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer67 (n : ℕ) : ℕ := 145478286530540861842+598349372392350941184*n
private def b67 : Form := ⟨145478286530540861842,598349372392350941184⟩
private def g67_0 : Form := ⟨6856784449128014341914454834,28201821519970069387545673728⟩
private theorem g67_0_ticket (n : ℕ) : Ticket (value g67_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_1 : Form := ⟨138849885094842290424411981874,571086885779393905097799892992⟩
private theorem g67_1_ticket (n : ℕ) : Ticket (value g67_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_2 : Form := ⟨39051530182924394181835345714,160618186625454535808756219904⟩
private theorem g67_2_ticket (n : ℕ) : Ticket (value g67_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_3 : Form := ⟨86683299702556625754907251250,356526731314189519170947776512⟩
private theorem g67_3_ticket (n : ℕ) : Ticket (value g67_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:995:12. -/
theorem pay67 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer67 n)) : Q P (buyer67 n) := by
  apply transfer inv low (by constructor <;> unfold buyer67 <;> omega) (by unfold buyer67; omega)
  intro budget
  have paid0 : Q P (value g67_0 n) :=
    cheap (x:=buyer67 n) low (g67_0_ticket n)
      (by unfold buyer67 g67_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g67_0 ⟨718289966121328399517,2954312706550833698643⟩ ⟨239429988707109466511,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g67_1 n) :=
    cheap (x:=buyer67 n) low (g67_1_ticket n)
      (by unfold buyer67 g67_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g67_1 ⟨79809996235703155502,328256967394537077627⟩ ⟨718289966121328399517,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g67_2 n) :=
    cheap (x:=buyer67 n) low (g67_2_ticket n)
      (by unfold buyer67 g67_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g67_2 ⟨58181487255827600360813,239299329230617529590083⟩ ⟨79809996235703155502,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g67_3 n) :=
    cheap (x:=buyer67 n) low (g67_3_ticket n)
      (by unfold buyer67 g67_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g67_3 ⟨6464609695091955595783,26588814358957503287787⟩ ⟨58181487255827600360813,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b67 ⟨6464609695091955595783,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b67) ⟨239429988707109466511,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b67 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer68 (n : ℕ) : ℕ := 164176704417801828754+598349372392350941184*n
private def b68 : Form := ⟨164176704417801828754,598349372392350941184⟩
private def g68_0 : Form := ⟨161210236908897479380734514,587537948332709778907201536⟩
private theorem g68_0_ticket (n : ℕ) : Ticket (value g68_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_1 : Form := ⟨41269820648677754721519405106,150409714773173703400243593216⟩
private theorem g68_1_ticket (n : ℕ) : Ticket (value g68_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_2 : Form := ⟨25503963260977921540264498,92950339482323226741178368⟩
private theorem g68_2_ticket (n : ℕ) : Ticket (value g68_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_3 : Form := ⟨19587043784431043743056005170,71385860722424238137224986624⟩
private theorem g68_3_ticket (n : ℕ) : Ticket (value g68_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_4 : Form := ⟨816126824351293489367912242,2974410863434343255717707776⟩
private theorem g68_4_ticket (n : ℕ) : Ticket (value g68_4 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g68_4) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨7206659178833550782,26264993026824732672⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g68_5 : Form := ⟨44070848514969848425858977586,160618186625454535808756219904⟩
private theorem g68_5_ticket (n : ℕ) : Ticket (value g68_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_6 : Form := ⟨97824760056125048228999369266,356526731314189519170947776512⟩
private theorem g68_6_ticket (n : ℕ) : Ticket (value g68_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1123:12. -/
theorem pay68 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer68 n)) : Q P (buyer68 n) := by
  apply transfer inv low (by constructor <;> unfold buyer68 <;> omega) (by unfold buyer68; omega)
  intro budget
  have paid0 : Q P (value g68_0 n) :=
    cheap (x:=buyer68 n) low (g68_0_ticket n)
      (by unfold buyer68 g68_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g68_0 ⟨270204079400347317536,984770902183611232881⟩ ⟨2431836714603125857843,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g68_1 n) :=
    cheap (x:=buyer68 n) low (g68_1_ticket n)
      (by unfold buyer68 g68_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g68_1 ⟨270204079400347317536,984770902183611232881⟩ ⟨1111950944034351101,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g68_2 n) :=
    cheap (x:=buyer68 n) low (g68_2_ticket n)
      (by unfold buyer68 g68_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g68_2 ⟨1111950944034351101,4052555153018976267⟩ ⟨270204079400347317509,984770902183611232881⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g68_3 n) :=
    cheap (x:=buyer68 n) low (g68_3_ticket n)
      (by unfold buyer68 g68_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g68_3 ⟨30022675488927479726,109418989131512359209⟩ ⟨270204079400347317509,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g68_4 n) :=
    cheap (x:=buyer68 n) low (g68_4_ticket n)
      (by unfold buyer68 g68_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g68_4 ⟨2431836714603125857805,8862938119652501095929⟩ ⟨30022675488927479726,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g68_5 n) :=
    cheap (x:=buyer68 n) low (g68_5_ticket n)
      (by unfold buyer68 g68_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g68_5 ⟨65659591294284398160503,239299329230617529590083⟩ ⟨2431836714603125857805,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g68_6 n) :=
    cheap (x:=buyer68 n) low (g68_6_ticket n)
      (by unfold buyer68 g68_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g68_6 ⟨196978773882853194485201,717897987691852588770249⟩ ⟨65659591294284398160503,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b68 ⟨196978773882853194485201,717897987691852588770249⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b68) ⟨2431836714603125857843,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b68 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer69 (n : ℕ) : ℕ := 173525913361432312210+598349372392350941184*n
private def b69 : Form := ⟨173525913361432312210,598349372392350941184⟩
private def g69_0 : Form := ⟨8178744832876611344455658290,28201821519970069387545673728⟩
private theorem g69_0_ticket (n : ℕ) : Ticket (value g69_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g69_1 : Form := ⟨46580507680992575547870793522,160618186625454535808756219904⟩
private theorem g69_1_ticket (n : ℕ) : Ticket (value g69_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g69_2 : Form := ⟨103395490232909259466045428274,356526731314189519170947776512⟩
private theorem g69_2_ticket (n : ℕ) : Ticket (value g69_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1187:12. -/
theorem pay69 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer69 n)) : Q P (buyer69 n) := by
  apply transfer inv low (by constructor <;> unfold buyer69 <;> omega) (by unfold buyer69; omega)
  intro budget
  have paid0 : Q P (value g69_0 n) :=
    cheap (x:=buyer69 n) low (g69_0_ticket n)
      (by unfold buyer69 g69_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g69_0 ⟨95197041582322081016,328256967394537077627⟩ ⟨2570320122722696187467,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g69_1 n) :=
    cheap (x:=buyer69 n) low (g69_1_ticket n)
      (by unfold buyer69 g69_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g69_1 ⟨69398643313512797060348,239299329230617529590083⟩ ⟨95197041582322081016,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g69_2 n) :=
    cheap (x:=buyer69 n) low (g69_2_ticket n)
      (by unfold buyer69 g69_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g69_2 ⟨23132881104504265687193,79766443076872509863361⟩ ⟨69398643313512797060348,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b69 ⟨23132881104504265687193,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b69) ⟨2570320122722696187467,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b69 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer70 (n : ℕ) : ℕ := 178492680612736006546+598349372392350941184*n
private def b70 : Form := ⟨178492680612736006546,598349372392350941184⟩
private def g70_0 : Form := ⟨175267541336779695770604082,587537948332709778907201536⟩
private theorem g70_0_ticket (n : ℕ) : Ticket (value g70_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_1 : Form := ⟨18928894464372207143342739250,63454098419932656121977765888⟩
private theorem g70_1_ticket (n : ℕ) : Ticket (value g70_1 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g70_1) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨167148152672557540675,560319851238927630336⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g70_2 : Form := ⟨10106809617573734624627401522,33880398741306816147159515136⟩
private theorem g70_2_ticket (n : ℕ) : Ticket (value g70_2 n) := by
  let donor := Row314JointCheap.book729_548[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_476[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g70_2) (g:=donor) (e:=origin)
    .of729_548 (List.getElem_mem (by decide +kernel))
    .of729_476 (List.getElem_mem (by decide +kernel))
    ⟨2141912167352832078853,7180192468708211294208⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g70_3 : Form := ⟨6737873078382489749740414258,22586932494204544098106343424⟩
private theorem g70_3_ticket (n : ℕ) : Ticket (value g70_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_4 : Form := ⟨36425598212165005850136392242,122107157304408336588966199296⟩
private theorem g70_4_ticket (n : ℕ) : Ticket (value g70_4 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_5 : Form := ⟨38374292766725273652818586418,128639638970899317558746284032⟩
private theorem g70_5_ticket (n : ℕ) : Ticket (value g70_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_6 : Form := ⟨47913764112942149331439570738,160618186625454535808756219904⟩
private theorem g70_6_ticket (n : ℕ) : Ticket (value g70_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_7 : Form := ⟨106354940639325871685726147122,356526731314189519170947776512⟩
private theorem g70_7_ticket (n : ℕ) : Ticket (value g70_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1221:12. -/
theorem pay70 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer70 n)) : Q P (buyer70 n) := by
  apply transfer inv low (by constructor <;> unfold buyer70 <;> omega) (by unfold buyer70; omega)
  intro budget
  have paid0 : Q P (value g70_0 n) :=
    cheap (x:=buyer70 n) low (g70_0_ticket n)
      (by unfold buyer70 g70_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g70_0 ⟨97921830862452515744,328256967394537077627⟩ ⟨7931668299858653775239,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g70_1 n) :=
    cheap (x:=buyer70 n) low (g70_1_ticket n)
      (by unfold buyer70 g70_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g70_1 ⟨2643889433286217925044,8862938119652501095929⟩ ⟨97921830862452515744,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g70_2 n) :=
    cheap (x:=buyer70 n) low (g70_2_ticket n)
      (by unfold buyer70 g70_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g70_2 ⟨2643889433286217925044,8862938119652501095929⟩ ⟨881296477762072641680,2954312706550833698643⟩
    71 71 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g70_3 n) :=
    cheap (x:=buyer70 n) low (g70_3_ticket n)
      (by unfold buyer70 g70_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g70_3 ⟨642465132288550955783657,2153693963075557766310747⟩ ⟨881296477762072641680,2954312706550833698643⟩
    72 72 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g70_4 n) :=
    cheap (x:=buyer70 n) low (g70_4_ticket n)
      (by unfold buyer70 g70_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g70_4 ⟨214155044096183651927884,717897987691852588770249⟩ ⟨642465132288550955783657,2153693963075557766310747⟩
    57 57 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g70_5 n) :=
    cheap (x:=buyer70 n) low (g70_5_ticket n)
      (by unfold buyer70 g70_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g70_5 ⟨293765492587357547228,984770902183611232881⟩ ⟨214155044096183651927884,717897987691852588770249⟩
    65 65 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g70_6 n) :=
    cheap (x:=buyer70 n) low (g70_6_ticket n)
      (by unfold buyer70 g70_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g70_6 ⟨71385014698727883975890,239299329230617529590083⟩ ⟨293765492587357547228,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g70_7 n) :=
    cheap (x:=buyer70 n) low (g70_7_ticket n)
      (by unfold buyer70 g70_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g70_7 ⟨23795004899575961325710,79766443076872509863361⟩ ⟨71385014698727883975890,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b70 ⟨23795004899575961325710,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b70) ⟨7931668299858653775239,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b70 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer71 (n : ℕ) : ℕ := 276367211741367630226+598349372392350941184*n
private def b71 : Form := ⟨276367211741367630226,598349372392350941184⟩
private def g71_0 : Form := ⟨78155597439728802123580219186,169210929119820416325274042368⟩
private theorem g71_0_ticket (n : ℕ) : Ticket (value g71_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_1 : Form := ⟨82336761088767791537606714674,178263365657094759585473888256⟩
private theorem g71_1_ticket (n : ℕ) : Ticket (value g71_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_2 : Form := ⟨4884724839983050131776508466,10575683069988776020329627648⟩
private theorem g71_2_ticket (n : ℕ) : Ticket (value g71_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_3 : Form := ⟨87925047119694902372988713266,190362295259797968365933297664⟩
private theorem g71_3_ticket (n : ℕ) : Ticket (value g71_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_4 : Form := ⟨2170988817770244503036758834,4700303586661678231257612288⟩
private theorem g71_4_ticket (n : ℕ) : Ticket (value g71_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_5 : Form := ⟨30876285408287921826137929522,66848762121410534844552708096⟩
private theorem g71_5_ticket (n : ℕ) : Ticket (value g71_5 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_5) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_6 : Form := ⟨2573023784023993485505056562,5570730176784211237046059008⟩
private theorem g71_6_ticket (n : ℕ) : Ticket (value g71_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_7 : Form := ⟨74186758507242573890000768818,160618186625454535808756219904⟩
private theorem g71_7_ticket (n : ℕ) : Ticket (value g71_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_8 : Form := ⟨164673522177535583073552077362,356526731314189519170947776512⟩
private theorem g71_8_ticket (n : ℕ) : Ticket (value g71_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1891:12. -/
theorem pay71 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer71 n)) : Q P (buyer71 n) := by
  apply transfer inv low (by constructor <;> unfold buyer71 <;> omega) (by unfold buyer71; omega)
  intro budget
  have paid0 : Q P (value g71_0 n) :=
    cheap (x:=buyer71 n) low (g71_0_ticket n)
      (by unfold buyer71 g71_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g71_0 ⟨4093637612037969813328,8862938119652501095929⟩ ⟨1364545870679323271110,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g71_1 n) :=
    cheap (x:=buyer71 n) low (g71_1_ticket n)
      (by unfold buyer71 g71_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g71_1 ⟨454848623559774423704,984770902183611232881⟩ ⟨4093637612037969813328,8862938119652501095929⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g71_2 n) :=
    cheap (x:=buyer71 n) low (g71_2_ticket n)
      (by unfold buyer71 g71_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g71_2 ⟨454848623559774423704,984770902183611232881⟩ ⟨50538735951086047070,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g71_3 n) :=
    cheap (x:=buyer71 n) low (g71_3_ticket n)
      (by unfold buyer71 g71_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g71_3 ⟨1364545870679323270862,2954312706550833698643⟩ ⟨50538735951086047070,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g71_4 n) :=
    cheap (x:=buyer71 n) low (g71_4_ticket n)
      (by unfold buyer71 g71_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g71_4 ⟨16846245317028682363,36472996377170786403⟩ ⟨1364545870679323270862,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g71_5 n) :=
    cheap (x:=buyer71 n) low (g71_5_ticket n)
      (by unfold buyer71 g71_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g71_5 ⟨16846245317028682363,36472996377170786403⟩ ⟨1364545870679323271089,2954312706550833698643⟩
    91 91 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g71_6 n) :=
    cheap (x:=buyer71 n) low (g71_6_ticket n)
      (by unfold buyer71 g71_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g71_6 ⟨151616207853258141233,328256967394537077627⟩ ⟨1364545870679323271089,2954312706550833698643⟩
    89 89 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g71_7 n) :=
    cheap (x:=buyer71 n) low (g71_7_ticket n)
      (by unfold buyer71 g71_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g71_7 ⟨994753939725226664627789,2153693963075557766310747⟩ ⟨151616207853258141233,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g71_8 n) :=
    cheap (x:=buyer71 n) low (g71_8_ticket n)
      (by unfold buyer71 g71_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g71_8 ⟨12280912836113909439986,26588814358957503287787⟩ ⟨994753939725226664627789,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b71 ⟨12280912836113909439986,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b71) ⟨1364545870679323271110,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b71 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths8
