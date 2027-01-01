import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths9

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


abbrev buyer72 (n : ℕ) : ℕ := 288345885700394187154+598349372392350941184*n
private def b72 : Form := ⟨288345885700394187154,598349372392350941184⟩
private def g72_0 : Form := ⟨283135836538488131741848114,587537948332709778907201536⟩
private theorem g72_0_ticket (n : ℕ) : Ticket (value g72_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_1 : Form := ⟨77402259313709193015078407986,160618186625454535808756219904⟩
private theorem g72_1_ticket (n : ℕ) : Ticket (value g72_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_2 : Form := ⟨171811020216540353721017340466,356526731314189519170947776512⟩
private theorem g72_2_ticket (n : ℕ) : Ticket (value g72_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1973:12. -/
theorem pay72 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer72 n)) : Q P (buyer72 n) := by
  apply transfer inv low (by constructor <;> unfold buyer72 <;> omega) (by unfold buyer72; omega)
  intro budget
  have paid0 : Q P (value g72_0 n) :=
    cheap (x:=buyer72 n) low (g72_0_ticket n)
      (by unfold buyer72 g72_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g72_0 ⟨1423689826230389766044,2954312706550833698643⟩ ⟨474563275410129922018,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g72_1 n) :=
    cheap (x:=buyer72 n) low (g72_1_ticket n)
      (by unfold buyer72 g72_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g72_1 ⟨345956627773984713147209,717897987691852588770249⟩ ⟨1423689826230389766044,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g72_2 n) :=
    cheap (x:=buyer72 n) low (g72_2_ticket n)
      (by unfold buyer72 g72_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g72_2 ⟨12813208436073507894478,26588814358957503287787⟩ ⟨345956627773984713147209,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b72 ⟨12813208436073507894478,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b72) ⟨474563275410129922018,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b72 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer73 (n : ℕ) : ℕ := 295065629628628597138+598349372392350941184*n
private def b73 : Form := ⟨295065629628628597138,598349372392350941184⟩
private def g73_0 : Form := ⟨289734163106677743516684850,587537948332709778907201536⟩
private theorem g73_0_ticket (n : ℕ) : Ticket (value g73_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_1 : Form := ⟨111257918632964253510462640690,225614572159760555100365389824⟩
private theorem g73_1_ticket (n : ℕ) : Ticket (value g73_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_2 : Form := ⟨16482654612291000520064526130,33424381060705267422276354048⟩
private theorem g73_2_ticket (n : ℕ) : Ticket (value g73_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_3 : Form := ⟨41721719487361595066413331506,84605464559910208162637021184⟩
private theorem g73_3_ticket (n : ℕ) : Ticket (value g73_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_4 : Form := ⟨8241327306145500260032262962,16712190530352633711138177024⟩
private theorem g73_4_ticket (n : ℕ) : Ticket (value g73_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2019:12. -/
theorem pay73 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer73 n)) : Q P (buyer73 n) := by
  apply transfer inv low (by constructor <;> unfold buyer73 <;> omega) (by unfold buyer73; omega)
  intro budget
  have paid0 : Q P (value g73_0 n) :=
    cheap (x:=buyer73 n) low (g73_0_ticket n)
      (by unfold buyer73 g73_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g73_0 ⟨485622714253012274728,984770902183611232881⟩ ⟨485622714253012274731,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g73_1 n) :=
    cheap (x:=buyer73 n) low (g73_1_ticket n)
      (by unfold buyer73 g73_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g73_1 ⟨485622714253012274725,984770902183611232881⟩ ⟨485622714253012274728,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g73_2 n) :=
    cheap (x:=buyer73 n) low (g73_2_ticket n)
      (by unfold buyer73 g73_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g73_2 ⟨485622714253012274725,984770902183611232881⟩ ⟨28675535653926121810227686,58149737003040059690390169⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g73_3 n) :=
    cheap (x:=buyer73 n) low (g73_3_ticket n)
      (by unfold buyer73 g73_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g73_3 ⟨28675535653926121810227686,58149737003040059690390169⟩ ⟨9558511884642040603409225,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g73_4 n) :=
    cheap (x:=buyer73 n) low (g73_4_ticket n)
      (by unfold buyer73 g73_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g73_4 ⟨13111813284831331417730,26588814358957503287787⟩ ⟨9558511884642040603409225,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b73 ⟨13111813284831331417730,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b73) ⟨485622714253012274731,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b73 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer74 (n : ℕ) : ℕ := 304414838572259080594+598349372392350941184*n
private def b74 : Form := ⟨304414838572259080594,598349372392350941184⟩
private def g74_0 : Form := ⟨298914443549376333812109874,587537948332709778907201536⟩
private theorem g74_0_ticket (n : ℕ) : Ticket (value g74_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_1 : Form := ⟨76522097548640341455951497266,150409714773173703400243593216⟩
private theorem g74_1_ticket (n : ℕ) : Ticket (value g74_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_2 : Form := ⟨96848279709997932155912790322,190362295259797968365933297664⟩
private theorem g74_2_ticket (n : ℕ) : Ticket (value g74_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_3 : Form := ⟨136039284530916162589355553586,267395048485642139378210832384⟩
private theorem g74_3_ticket (n : ℕ) : Ticket (value g74_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_4 : Form := ⟨81715736005310755256531309362,160618186625454535808756219904⟩
private theorem g74_4_ticket (n : ℕ) : Ticket (value g74_4 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_4) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_5 : Form := ⟨72636209782498449116993308978,142771721444848476274449973248⟩
private theorem g74_5_ticket (n : ℕ) : Ticket (value g74_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_6 : Form := ⟨4251227641591130080921389106,8356095265176316855569088512⟩
private theorem g74_6_ticket (n : ℕ) : Ticket (value g74_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2083:12. -/
theorem pay74 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer74 n)) : Q P (buyer74 n) := by
  apply transfer inv low (by constructor <;> unfold buyer74 <;> omega) (by unfold buyer74; omega)
  intro budget
  have paid0 : Q P (value g74_0 n) :=
    cheap (x:=buyer74 n) low (g74_0_ticket n)
      (by unfold buyer74 g74_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g74_0 ⟨18555917022208562972,36472996377170786403⟩ ⟨4509087836396680802201,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g74_1 n) :=
    cheap (x:=buyer74 n) low (g74_1_ticket n)
      (by unfold buyer74 g74_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g74_1 ⟨18555917022208562972,36472996377170786403⟩ ⟨55667751066625688918,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g74_2 n) :=
    cheap (x:=buyer74 n) low (g74_2_ticket n)
      (by unfold buyer74 g74_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g74_2 ⟨1503029278798893600731,2954312706550833698643⟩ ⟨55667751066625688918,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g74_3 n) :=
    cheap (x:=buyer74 n) low (g74_3_ticket n)
      (by unfold buyer74 g74_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g74_3 ⟨1503029278798893600731,2954312706550833698643⟩ ⟨4509087836396680802186,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g74_4 n) :=
    cheap (x:=buyer74 n) low (g74_4_ticket n)
      (by unfold buyer74 g74_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g74_4 ⟨4509087836396680802186,8862938119652501095929⟩ ⟨501009759599631200243,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g74_5 n) :=
    cheap (x:=buyer74 n) low (g74_5_ticket n)
      (by unfold buyer74 g74_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g74_5 ⟨4509087836396680802189,8862938119652501095929⟩ ⟨501009759599631200243,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g74_6 n) :=
    cheap (x:=buyer74 n) low (g74_6_ticket n)
      (by unfold buyer74 g74_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g74_6 ⟨4509087836396680802189,8862938119652501095929⟩ ⟨365236114748131144978226,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b74 ⟨365236114748131144978226,717897987691852588770249⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b74) ⟨4509087836396680802201,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b74 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer75 (n : ℕ) : ℕ := 313764047515889564050+598349372392350941184*n
private def b75 : Form := ⟨313764047515889564050,598349372392350941184⟩
private def g75_0 : Form := ⟨88731280509717578143909846834,169210929119820416325274042368⟩
private theorem g75_0_ticket (n : ℕ) : Ticket (value g75_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g75_1 : Form := ⟨140217332163504321017665790002,267395048485642139378210832384⟩
private theorem g75_1_ticket (n : ℕ) : Ticket (value g75_1 n) := by
  let r := Row314JointInterior.b124416_6322[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_1) (r:=r) .b124416_6322Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2147:12. -/
theorem pay75 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer75 n)) : Q P (buyer75 n) := by
  apply transfer inv low (by constructor <;> unfold buyer75 <;> omega) (by unfold buyer75; omega)
  intro budget
  have paid0 : Q P (value g75_0 n) :=
    cheap (x:=buyer75 n) low (g75_0_ticket n)
      (by unfold buyer75 g75_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g75_0 ⟨4647571244516251131824,8862938119652501095929⟩ ⟨1549190414838750377275,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g75_1 n) :=
    cheap (x:=buyer75 n) low (g75_1_ticket n)
      (by unfold buyer75 g75_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g75_1 ⟨41828141200646260186418,79766443076872509863361⟩ ⟨4647571244516251131824,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b75 ⟨41828141200646260186418,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b75) ⟨1549190414838750377275,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b75 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer76 (n : ℕ) : ℕ := 323113256459520047506+598349372392350941184*n
private def b76 : Form := ⟨323113256459520047506,598349372392350941184⟩
private def g76_0 : Form := ⟨317275004434773514402959922,587537948332709778907201536⟩
private theorem g76_0_ticket (n : ℕ) : Ticket (value g76_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_1 : Form := ⟨121833601702953029530792268338,225614572159760555100365389824⟩
private theorem g76_1_ticket (n : ℕ) : Ticket (value g76_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_2 : Form := ⟨144395379796092479443877794354,267395048485642139378210832384⟩
private theorem g76_2_ticket (n : ℕ) : Ticket (value g76_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_3 : Form := ⟨36591351048572150882814803506,67760797482613632294319030272⟩
private theorem g76_3_ticket (n : ℕ) : Ticket (value g76_3 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g76_3) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨646226512919040095060,1196698744784701882368⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g76_4 : Form := ⟨86735054337356209500059848498,160618186625454535808756219904⟩
private theorem g76_4_ticket (n : ℕ) : Ticket (value g76_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_5 : Form := ⟨192527173061456639258782372402,356526731314189519170947776512⟩
private theorem g76_5_ticket (n : ℕ) : Ticket (value g76_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2211:12. -/
theorem pay76 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer76 n)) : Q P (buyer76 n) := by
  apply transfer inv low (by constructor <;> unfold buyer76 <;> omega) (by unfold buyer76; omega)
  intro budget
  have paid0 : Q P (value g76_0 n) :=
    cheap (x:=buyer76 n) low (g76_0_ticket n)
      (by unfold buyer76 g76_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g76_0 ⟨19695698158995150047,36472996377170786403⟩ ⟨4786054652635821461449,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g76_1 n) :=
    cheap (x:=buyer76 n) low (g76_1_ticket n)
      (by unfold buyer76 g76_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g76_1 ⟨1595351550878607153799,2954312706550833698643⟩ ⟨19695698158995150047,36472996377170786403⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g76_2 n) :=
    cheap (x:=buyer76 n) low (g76_2_ticket n)
      (by unfold buyer76 g76_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g76_2 ⟨1595351550878607153800,2954312706550833698643⟩ ⟨1595351550878607153799,2954312706550833698643⟩
    93 93 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g76_3 n) :=
    cheap (x:=buyer76 n) low (g76_3_ticket n)
      (by unfold buyer76 g76_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g76_3 ⟨1595351550878607153806,2954312706550833698643⟩ ⟨1595351550878607153800,2954312706550833698643⟩
    72 72 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g76_4 n) :=
    cheap (x:=buyer76 n) low (g76_4_ticket n)
      (by unfold buyer76 g76_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g76_4 ⟨387670426863501538373606,717897987691852588770249⟩ ⟨1595351550878607153806,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g76_5 n) :=
    cheap (x:=buyer76 n) low (g76_5_ticket n)
      (by unfold buyer76 g76_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g76_5 ⟨43074491873722393153033,79766443076872509863361⟩ ⟨387670426863501538373606,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b76 ⟨43074491873722393153033,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b76) ⟨4786054652635821461449,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b76 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer77 (n : ℕ) : ℕ := 328080023710823741842+598349372392350941184*n
private def b77 : Form := ⟨328080023710823741842,598349372392350941184⟩
private def g77_0 : Form := ⟨92779784184947656464192282418,169210929119820416325274042368⟩
private theorem g77_0_ticket (n : ℕ) : Ticket (value g77_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g77_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g77_1 : Form := ⟨97743311733936625740062221618,178263365657094759585473888256⟩
private theorem g77_1_ticket (n : ℕ) : Ticket (value g77_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g77_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g77_2 : Form := ⟨13745153212584837994648832050,25068285795528950566707265536⟩
private theorem g77_2_ticket (n : ℕ) : Ticket (value g77_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g77_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g77_3 : Form := ⟨4581717737528279331547531570,8356095265176316855569088512⟩
private theorem g77_3_ticket (n : ℕ) : Ticket (value g77_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g77_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2245:12. -/
theorem pay77 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer77 n)) : Q P (buyer77 n) := by
  apply transfer inv low (by constructor <;> unfold buyer77 <;> omega) (by unfold buyer77; omega)
  intro budget
  have paid0 : Q P (value g77_0 n) :=
    cheap (x:=buyer77 n) low (g77_0_ticket n)
      (by unfold buyer77 g77_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g77_0 ⟨539958218133260355451,984770902183611232881⟩ ⟨43736615668794088791557,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g77_1 n) :=
    cheap (x:=buyer77 n) low (g77_1_ticket n)
      (by unfold buyer77 g77_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g77_1 ⟨2222050280383787471,4052555153018976267⟩ ⟨539958218133260355451,984770902183611232881⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g77_2 n) :=
    cheap (x:=buyer77 n) low (g77_2_ticket n)
      (by unfold buyer77 g77_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g77_2 ⟨4859623963199343199040,8862938119652501095929⟩ ⟨2222050280383787471,4052555153018976267⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g77_3 n) :=
    cheap (x:=buyer77 n) low (g77_3_ticket n)
      (by unfold buyer77 g77_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g77_3 ⟨4859623963199343199061,8862938119652501095929⟩ ⟨4859623963199343199040,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b77 ⟨4859623963199343199061,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b77) ⟨43736615668794088791557,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b77 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer78 (n : ℕ) : ℕ := 341811674346781014418+598349372392350941184*n
private def b78 : Form := ⟨341811674346781014418,598349372392350941184⟩
private def g78_0 : Form := ⟨335635565320170694993809970,587537948332709778907201536⟩
private theorem g78_0_ticket (n : ℕ) : Ticket (value g78_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_1 : Form := ⟨85922704721963697918466721842,150409714773173703400243593216⟩
private theorem g78_1_ticket (n : ℕ) : Ticket (value g78_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_2 : Form := ⟨54372961581867652589221220146,95181147629898984182966648832⟩
private theorem g78_2_ticket (n : ℕ) : Ticket (value g78_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g78_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨480130527477508585445,840479776858391445504⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g78_3 : Form := ⟨91754372669401663744083480370,160618186625454535808756219904⟩
private theorem g78_3_ticket (n : ℕ) : Ticket (value g78_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_4 : Form := ⟨203668633415025061732874490418,356526731314189519170947776512⟩
private theorem g78_4_ticket (n : ℕ) : Ticket (value g78_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2339:12. -/
theorem pay78 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer78 n)) : Q P (buyer78 n) := by
  apply transfer inv low (by constructor <;> unfold buyer78 <;> omega) (by unfold buyer78; omega)
  intro budget
  have paid0 : Q P (value g78_0 n) :=
    cheap (x:=buyer78 n) low (g78_0_ticket n)
      (by unfold buyer78 g78_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g78_0 ⟨187519313662035634100,328256967394537077627⟩ ⟨15189064406624886362090,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g78_1 n) :=
    cheap (x:=buyer78 n) low (g78_1_ticket n)
      (by unfold buyer78 g78_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g78_1 ⟨187519313662035634100,328256967394537077627⟩ ⟨62506437887345211368,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g78_2 n) :=
    cheap (x:=buyer78 n) low (g78_2_ticket n)
      (by unfold buyer78 g78_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g78_2 ⟨562557940986106902296,984770902183611232881⟩ ⟨62506437887345211368,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g78_3 n) :=
    cheap (x:=buyer78 n) low (g78_3_ticket n)
      (by unfold buyer78 g78_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g78_3 ⟨1230314216936615795318026,2153693963075557766310747⟩ ⟨562557940986106902296,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g78_4 n) :=
    cheap (x:=buyer78 n) low (g78_4_ticket n)
      (by unfold buyer78 g78_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g78_4 ⟨410104738978871931776366,717897987691852588770249⟩ ⟨1230314216936615795318026,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b78 ⟨410104738978871931776366,717897987691852588770249⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b78) ⟨15189064406624886362090,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b78 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer79 (n : ℕ) : ℕ := 360510092234041981330+598349372392350941184*n
private def b79 : Form := ⟨360510092234041981330,598349372392350941184⟩
private def g79_0 : Form := ⟨353996126205567875584660018,587537948332709778907201536⟩
private theorem g79_0_ticket (n : ℕ) : Ticket (value g79_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g79_1 : Form := ⟨96773691001447117988107112242,160618186625454535808756219904⟩
private theorem g79_1_ticket (n : ℕ) : Ticket (value g79_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g79_2 : Form := ⟨214810093768593484206966608434,356526731314189519170947776512⟩
private theorem g79_2_ticket (n : ℕ) : Ticket (value g79_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2467:12. -/
theorem pay79 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer79 n)) : Q P (buyer79 n) := by
  apply transfer inv low (by constructor <;> unfold buyer79 <;> omega) (by unfold buyer79; omega)
  intro budget
  have paid0 : Q P (value g79_0 n) :=
    cheap (x:=buyer79 n) low (g79_0_ticket n)
      (by unfold buyer79 g79_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g79_0 ⟨197777343893114917775,328256967394537077627⟩ ⟨5339988285114102779945,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g79_1 n) :=
    cheap (x:=buyer79 n) low (g79_1_ticket n)
      (by unfold buyer79 g79_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g79_1 ⟨432539051094242325171746,717897987691852588770249⟩ ⟨197777343893114917775,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g79_2 n) :=
    cheap (x:=buyer79 n) low (g79_2_ticket n)
      (by unfold buyer79 g79_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g79_2 ⟨16019964855342308339831,26588814358957503287787⟩ ⟨432539051094242325171746,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b79 ⟨16019964855342308339831,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b79) ⟨5339988285114102779945,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b79 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths9
