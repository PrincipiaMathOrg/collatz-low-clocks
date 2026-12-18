import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths14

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


abbrev buyer112 (n : ℕ) : ℕ := 437933228798481922450+2393397489569403764736*n
private def b112 : Form := ⟨437933228798481922450,2393397489569403764736⟩
private def g112_0 : Form := ⟨430020323621665576468648498,2350151793330839115628806144⟩
private theorem g112_0_ticket (n : ℕ) : Ticket (value g112_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g112_1 : Form := ⟨117556805970072826967267462962,642472746501818143235024879616⟩
private theorem g112_1_ticket (n : ℕ) : Ticket (value g112_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g112_2 : Form := ⟨260942703045087733513754284594,1426106925256758076683791106048⟩
private theorem g112_2_ticket (n : ℕ) : Ticket (value g112_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g112_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2997:14. -/
theorem pay112 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer112 n)) : Q P (buyer112 n) := by
  apply transfer inv low (by constructor <;> unfold buyer112 <;> omega) (by unfold buyer112; omega)
  intro budget
  have paid0 : Q P (value g112_0 n) :=
    cheap (x:=buyer112 n) low (g112_0_ticket n)
      (by unfold buyer112 g112_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g112_0 ⟨4865103006453220929086,26588814358957503287787⟩ ⟨4865103006453220929110,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g112_1 n) :=
    cheap (x:=buyer112 n) low (g112_1_ticket n)
      (by unfold buyer112 g112_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g112_1 ⟨1182220030568132685764486,6461081889226673298932241⟩ ⟨4865103006453220929086,26588814358957503287787⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g112_2 n) :=
    cheap (x:=buyer112 n) low (g112_2_ticket n)
      (by unfold buyer112 g112_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g112_2 ⟨43785927058078988361956,239299329230617529590083⟩ ⟨1182220030568132685764486,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b112 ⟨43785927058078988361956,239299329230617529590083⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b112) ⟨4865103006453220929110,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b112 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer113 (n : ℕ) : ℕ := 640986360542956485010+2393397489569403764736*n
private def b113 : Form := ⟨640986360542956485010,2393397489569403764736⟩
private def g113_0 : Form := ⟨181268507372119368321794088754,676843716479281665301096169472⟩
private theorem g113_0_ticket (n : ℕ) : Ticket (value g113_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_1 : Form := ⟨190965999536059910660004865330,713053462628379038341895553024⟩
private theorem g113_1_ticket (n : ℕ) : Ticket (value g113_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_2 : Form := ⟨2016368741978073417735057970,7528977498068181366035447808⟩
private theorem g113_2_ticket (n : ℕ) : Ticket (value g113_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_3 : Form := ⟨398295060143816971404455986,1487205431717171627858853888⟩
private theorem g113_3_ticket (n : ℕ) : Ticket (value g113_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_4 : Form := ⟨53709187369516849872476344882,200546286364231604533658124288⟩
private theorem g113_4_ticket (n : ℕ) : Ticket (value g113_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_5 : Form := ⟨172063465982128931648461590322,642472746501818143235024879616⟩
private theorem g113_5_ticket (n : ℕ) : Ticket (value g113_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g113_6 : Form := ⟨381931999072119821318348378674,1426106925256758076683791106048⟩
private theorem g113_6_ticket (n : ℕ) : Ticket (value g113_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g113_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4387:14. -/
theorem pay113 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer113 n)) : Q P (buyer113 n) := by
  apply transfer inv low (by constructor <;> unfold buyer113 <;> omega) (by unfold buyer113; omega)
  intro budget
  have paid0 : Q P (value g113_0 n) :=
    cheap (x:=buyer113 n) low (g113_0_ticket n)
      (by unfold buyer113 g113_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g113_0 ⟨263735848019478129685,984770902183611232881⟩ ⟨7120867896525909501496,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g113_1 n) :=
    cheap (x:=buyer113 n) low (g113_1_ticket n)
      (by unfold buyer113 g113_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g113_1 ⟨2373622632175303167166,8862938119652501095929⟩ ⟨263735848019478129685,984770902183611232881⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g113_2 n) :=
    cheap (x:=buyer113 n) low (g113_2_ticket n)
      (by unfold buyer113 g113_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g113_2 ⟨5191112696567388026512763,19383245667680019896796723⟩ ⟨2373622632175303167166,8862938119652501095929⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g113_3 n) :=
    cheap (x:=buyer113 n) low (g113_3_ticket n)
      (by unfold buyer113 g113_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g113_3 ⟨263735848019478129686,984770902183611232881⟩ ⟨5191112696567388026512763,19383245667680019896796723⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g113_4 n) :=
    cheap (x:=buyer113 n) low (g113_4_ticket n)
      (by unfold buyer113 g113_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g113_4 ⟨87911949339826043228,328256967394537077627⟩ ⟨263735848019478129686,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g113_5 n) :=
    cheap (x:=buyer113 n) low (g113_5_ticket n)
      (by unfold buyer113 g113_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g113_5 ⟨15573338089702164079695449,58149737003040059690390169⟩ ⟨87911949339826043228,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g113_6 n) :=
    cheap (x:=buyer113 n) low (g113_6_ticket n)
      (by unfold buyer113 g113_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g113_6 ⟨192263433206199556540373,717897987691852588770249⟩ ⟨15573338089702164079695449,58149737003040059690390169⟩
    97 97 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b113 ⟨192263433206199556540373,717897987691852588770249⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b113) ⟨7120867896525909501496,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b113 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer114 (n : ℕ) : ℕ := 706430823148369869202+2393397489569403764736*n
private def b114 : Form := ⟨706430823148369869202,2393397489569403764736⟩
private def g114_0 : Form := ⟨693666502585415716515385906,2350151793330839115628806144⟩
private theorem g114_0_ticket (n : ℕ) : Ticket (value g114_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g114_1 : Form := ⟨710314498647465693715008098866,2406555436370779254403897491456⟩
private theorem g114_1_ticket (n : ℕ) : Ticket (value g114_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g114_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4835:14. -/
theorem pay114 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer114 n)) : Q P (buyer114 n) := by
  apply transfer inv low (by constructor <;> unfold buyer114 <;> omega) (by unfold buyer114; omega)
  intro budget
  have paid0 : Q P (value g114_0 n) :=
    cheap (x:=buyer114 n) low (g114_0_ticket n)
      (by unfold buyer114 g114_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g114_0 ⟨290663177376061249334,984770902183611232881⟩ ⟨2615968596384551244008,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g114_1 n) :=
    cheap (x:=buyer114 n) low (g114_1_ticket n)
      (by unfold buyer114 g114_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g114_1 ⟨70631152102382883588188,239299329230617529590083⟩ ⟨290663177376061249334,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b114 ⟨70631152102382883588188,239299329230617529590083⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b114) ⟨2615968596384551244008,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b114 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer115 (n : ℕ) : ℕ := 785899099169228978578+2393397489569403764736*n
private def b115 : Form := ⟨785899099169228978578,2393397489569403764736⟩
private def g115_0 : Form := ⟨771698886348353734026498610,2350151793330839115628806144⟩
private theorem g115_0_ticket (n : ℕ) : Ticket (value g115_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_1 : Form := ⟨197554914905178555910835013682,601638859092694813600974372864⟩
private theorem g115_1_ticket (n : ℕ) : Ticket (value g115_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_2 : Form := ⟨122085175379329399326020146,371801357929292906964713472⟩
private theorem g115_2_ticket (n : ℕ) : Ticket (value g115_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_3 : Form := ⟨93761414691324978682516342834,285543442889696952548899946496⟩
private theorem g115_3_ticket (n : ℕ) : Ticket (value g115_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_4 : Form := ⟨3906725612138540778512092978,11897643453737373022870831104⟩
private theorem g115_4_ticket (n : ℕ) : Ticket (value g115_4 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g115_4) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨34497628495768624574,105059972107298930688⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g115_5 : Form := ⟨210963183055481202039644737330,642472746501818143235024879616⟩
private theorem g115_5_ticket (n : ℕ) : Ticket (value g115_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g115_6 : Form := ⟨468278316812275095492562293298,1426106925256758076683791106048⟩
private theorem g115_6_ticket (n : ℕ) : Ticket (value g115_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g115_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5379:14. -/
theorem pay115 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer115 n)) : Q P (buyer115 n) := by
  apply transfer inv low (by constructor <;> unfold buyer115 <;> omega) (by unfold buyer115; omega)
  intro budget
  have paid0 : Q P (value g115_0 n) :=
    cheap (x:=buyer115 n) low (g115_0_ticket n)
      (by unfold buyer115 g115_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g115_0 ⟨323360648737626466052,984770902183611232881⟩ ⟨8730737515915914583376,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g115_1 n) :=
    cheap (x:=buyer115 n) low (g115_1_ticket n)
      (by unfold buyer115 g115_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g115_1 ⟨323360648737626466052,984770902183611232881⟩ ⟨107786882912542155352,328256967394537077627⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g115_2 n) :=
    cheap (x:=buyer115 n) low (g115_2_ticket n)
      (by unfold buyer115 g115_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g115_2 ⟨107786882912542155352,328256967394537077627⟩ ⟨2910245838638638194395,8862938119652501095929⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g115_3 n) :=
    cheap (x:=buyer115 n) low (g115_3_ticket n)
      (by unfold buyer115 g115_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g115_3 ⟨107786882912542155350,328256967394537077627⟩ ⟨2910245838638638194395,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g115_4 n) :=
    cheap (x:=buyer115 n) low (g115_4_ticket n)
      (by unfold buyer115 g115_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g115_4 ⟨2910245838638638194449,8862938119652501095929⟩ ⟨107786882912542155350,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g115_5 n) :=
    cheap (x:=buyer115 n) low (g115_5_ticket n)
      (by unfold buyer115 g115_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g115_5 ⟨2121569216367567243751340,6461081889226673298932241⟩ ⟨2910245838638638194449,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g115_6 n) :=
    cheap (x:=buyer115 n) low (g115_6_ticket n)
      (by unfold buyer115 g115_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g115_6 ⟨6364707649102701731278916,19383245667680019896796723⟩ ⟨2121569216367567243751340,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b115 ⟨6364707649102701731278916,19383245667680019896796723⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b115) ⟨8730737515915914583376,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b115 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer116 (n : ℕ) : ℕ := 930811837795501472146+2393397489569403764736*n
private def b116 : Form := ⟨930811837795501472146,2393397489569403764736⟩
private def g116_0 : Form := ⟨913993233210181883605586482,2350151793330839115628806144⟩
private theorem g116_0_ticket (n : ℕ) : Ticket (value g116_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_1 : Form := ⟨233982267701806562203081508914,601638859092694813600974372864⟩
private theorem g116_1_ticket (n : ℕ) : Ticket (value g116_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_2 : Form := ⟨296133807560098930288999211314,761449181039191873463733190656⟩
private theorem g116_2_ticket (n : ℕ) : Ticket (value g116_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g116_3 : Form := ⟨935929070807226248815373488690,2406555436370779254403897491456⟩
private theorem g116_3_ticket (n : ℕ) : Ticket (value g116_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g116_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:6371:14. -/
theorem pay116 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer116 n)) : Q P (buyer116 n) := by
  apply transfer inv low (by constructor <;> unfold buyer116 <;> omega) (by unfold buyer116; omega)
  intro budget
  have paid0 : Q P (value g116_0 n) :=
    cheap (x:=buyer116 n) low (g116_0_ticket n)
      (by unfold buyer116 g116_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g116_0 ⟨127661816485258267472,328256967394537077627⟩ ⟨10340607135305919665252,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g116_1 n) :=
    cheap (x:=buyer116 n) low (g116_1_ticket n)
      (by unfold buyer116 g116_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g116_1 ⟨127661816485258267472,328256967394537077627⟩ ⟨14184646276139807497,36472996377170786403⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g116_2 n) :=
    cheap (x:=buyer116 n) low (g116_2_ticket n)
      (by unfold buyer116 g116_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g116_2 ⟨1148956348367324407250,2954312706550833698643⟩ ⟨14184646276139807497,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g116_3 n) :=
    cheap (x:=buyer116 n) low (g116_3_ticket n)
      (by unfold buyer116 g116_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g116_3 ⟨10340607135305919665251,26588814358957503287787⟩ ⟨1148956348367324407250,2954312706550833698643⟩
    93 93 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b116 ⟨10340607135305919665251,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b116) ⟨10340607135305919665252,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b116 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer117 (n : ℕ) : ℕ := 1043002345119067273618+2393397489569403764736*n
private def b117 : Form := ⟨1043002345119067273618,2393397489569403764736⟩
private def g117_0 : Form := ⟨1024156598522564967150686770,2350151793330839115628806144⟩
private theorem g117_0_ticket (n : ℕ) : Ticket (value g117_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g117_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g117_1 : Form := ⟨262184089221776631590627182642,601638859092694813600974372864⟩
private theorem g117_1_ticket (n : ℕ) : Ticket (value g117_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g117_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g117_2 : Form := ⟨663653475842622098714540151346,1522898362078383746927466381312⟩
private theorem g117_2_ticket (n : ℕ) : Ticket (value g117_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g117_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g117_3 : Form := ⟨5184792780020485146203295538,11897643453737373022870831104⟩
private theorem g117_3_ticket (n : ℕ) : Ticket (value g117_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g117_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨45783367686982376894,105059972107298930688⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g117_4 : Form := ⟨279978810121106197894969675570,642472746501818143235024879616⟩
private theorem g117_4_ticket (n : ℕ) : Ticket (value g117_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g117_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g117_5 : Form := ⟨621473396673840904511328916018,1426106925256758076683791106048⟩
private theorem g117_5_ticket (n : ℕ) : Ticket (value g117_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g117_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7139:14. -/
theorem pay117 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer117 n)) : Q P (buyer117 n) := by
  apply transfer inv low (by constructor <;> unfold buyer117 <;> omega) (by unfold buyer117; omega)
  intro budget
  have paid0 : Q P (value g117_0 n) :=
    cheap (x:=buyer117 n) low (g117_0_ticket n)
      (by unfold buyer117 g117_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g117_0 ⟨1287439756486894736873,2954312706550833698643⟩ ⟨143048861831877192986,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g117_1 n) :=
    cheap (x:=buyer117 n) low (g117_1_ticket n)
      (by unfold buyer117 g117_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g117_1 ⟨1287439756486894736873,2954312706550833698643⟩ ⟨143048861831877192989,328256967394537077627⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g117_2 n) :=
    cheap (x:=buyer117 n) low (g117_2_ticket n)
      (by unfold buyer117 g117_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g117_2 ⟨143048861831877192989,328256967394537077627⟩ ⟨11586957808382052631841,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g117_3 n) :=
    cheap (x:=buyer117 n) low (g117_3_ticket n)
      (by unfold buyer117 g117_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g117_3 ⟨429146585495631578957,984770902183611232881⟩ ⟨11586957808382052631841,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g117_4 n) :=
    cheap (x:=buyer117 n) low (g117_4_ticket n)
      (by unfold buyer117 g117_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g117_4 ⟨312847860826315421059454,717897987691852588770249⟩ ⟨429146585495631578957,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g117_5 n) :=
    cheap (x:=buyer117 n) low (g117_5_ticket n)
      (by unfold buyer117 g117_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g117_5 ⟨312847860826315421060381,717897987691852588770249⟩ ⟨312847860826315421059454,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b117 ⟨312847860826315421060381,717897987691852588770249⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b117) ⟨143048861831877192986,328256967394537077627⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b117 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer118 (n : ℕ) : ℕ := 1117796016668111141266+2393397489569403764736*n
private def b118 : Form := ⟨1117796016668111141266,2393397489569403764736⟩
private def g118_0 : Form := ⟨1097598842064153689514086962,2350151793330839115628806144⟩
private theorem g118_0_ticket (n : ℕ) : Ticket (value g118_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g118_1 : Form := ⟨15610294642690185806451460402,33424381060705267422276354048⟩
private theorem g118_1_ticket (n : ℕ) : Ticket (value g118_1 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g118_1) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7651:14. -/
theorem pay118 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer118 n)) : Q P (buyer118 n) := by
  apply transfer inv low (by constructor <;> unfold buyer118 <;> omega) (by unfold buyer118; omega)
  intro budget
  have paid0 : Q P (value g118_0 n) :=
    cheap (x:=buyer118 n) low (g118_0_ticket n)
      (by unfold buyer118 g118_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g118_0 ⟨4139286085699824869864,8862938119652501095929⟩ ⟨12417858257099474609612,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g118_1 n) :=
    cheap (x:=buyer118 n) low (g118_1_ticket n)
      (by unfold buyer118 g118_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g118_1 ⟨37253574771298423828829,79766443076872509863361⟩ ⟨4139286085699824869864,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b118 ⟨37253574771298423828829,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b118) ⟨12417858257099474609612,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b118 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer119 (n : ℕ) : ℕ := 1201938897160785492370+2393397489569403764736*n
private def b119 : Form := ⟨1201938897160785492370,2393397489569403764736⟩
private def g119_0 : Form := ⟨1180221366048441002172912178,2350151793330839115628806144⟩
private theorem g119_0_ticket (n : ℕ) : Ticket (value g119_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_1 : Form := ⟨302136669708400896556316887090,601638859092694813600974372864⟩
private theorem g119_1_ticket (n : ℕ) : Ticket (value g119_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_2 : Form := ⟨80660753985873139742343504178,160618186625454535808756219904⟩
private theorem g119_2_ticket (n : ℕ) : Ticket (value g119_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_3 : Form := ⟨5974870665620232573503311666,11897643453737373022870831104⟩
private theorem g119_3_ticket (n : ℕ) : Ticket (value g119_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g119_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨52760006459732696510,105059972107298930688⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g119_4 : Form := ⟨322643015943492558969170546482,642472746501818143235024879616⟩
private theorem g119_4_ticket (n : ℕ) : Ticket (value g119_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g119_5 : Form := ⟨716175809679172495541111919154,1426106925256758076683791106048⟩
private theorem g119_5_ticket (n : ℕ) : Ticket (value g119_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g119_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:8227:14. -/
theorem pay119 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer119 n)) : Q P (buyer119 n) := by
  apply transfer inv low (by constructor <;> unfold buyer119 <;> omega) (by unfold buyer119; omega)
  intro budget
  have paid0 : Q P (value g119_0 n) :=
    cheap (x:=buyer119 n) low (g119_0_ticket n)
      (by unfold buyer119 g119_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g119_0 ⟨164847176072920670798,328256967394537077627⟩ ⟨13352621261906574334571,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g119_1 n) :=
    cheap (x:=buyer119 n) low (g119_1_ticket n)
      (by unfold buyer119 g119_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g119_1 ⟨164847176072920670798,328256967394537077627⟩ ⟨54949058690973556933,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g119_2 n) :=
    cheap (x:=buyer119 n) low (g119_2_ticket n)
      (by unfold buyer119 g119_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g119_2 ⟨40057863785719723003634,79766443076872509863361⟩ ⟨54949058690973556933,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g119_3 n) :=
    cheap (x:=buyer119 n) low (g119_3_ticket n)
      (by unfold buyer119 g119_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g119_3 ⟨1483624584656286037172,2954312706550833698643⟩ ⟨40057863785719723003634,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g119_4 n) :=
    cheap (x:=buyer119 n) low (g119_4_ticket n)
      (by unfold buyer119 g119_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g119_4 ⟨9734060899929892689876881,19383245667680019896796723⟩ ⟨1483624584656286037172,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g119_5 n) :=
    cheap (x:=buyer119 n) low (g119_5_ticket n)
      (by unfold buyer119 g119_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g119_5 ⟨360520774071477507033400,717897987691852588770249⟩ ⟨9734060899929892689876881,19383245667680019896796723⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b119 ⟨360520774071477507033400,717897987691852588770249⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b119) ⟨13352621261906574334571,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b119 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths14
