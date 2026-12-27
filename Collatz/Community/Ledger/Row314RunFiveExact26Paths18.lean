import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths18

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


abbrev buyer144 (n : ℕ) : ℕ := 2912844133845163964818+4786794979138807529472*n
private def b144 : Form := ⟨2912844133845163964818,4786794979138807529472⟩
private def g144_0 : Form := ⟨137290208978989585259313195826,225614572159760555100365389824⟩
private theorem g144_0_ticket (n : ℕ) : Ticket (value g144_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_1 : Form := ⟨14479826728252807820321132338,23795286907474746045741662208⟩
private theorem g144_1_ticket (n : ℕ) : Ticket (value g144_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g144_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨127861470895809666494,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g144_2 : Form := ⟨781910643325651622297332862770,1284945493003636286470049759232⟩
private theorem g144_2_ticket (n : ℕ) : Ticket (value g144_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_3 : Form := ⟨1735619432030683151920540717618,2852213850513516153367582212096⟩
private theorem g144_3_ticket (n : ℕ) : Ticket (value g144_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:19939:15. -/
theorem pay144 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer144 n)) : Q P (buyer144 n) := by
  apply transfer inv low (by constructor <;> unfold buyer144 <;> omega) (by unfold buyer144; omega)
  intro budget
  have paid0 : Q P (value g144_0 n) :=
    cheap (x:=buyer144 n) low (g144_0_ticket n)
      (by unfold buyer144 g144_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g144_0 ⟨1797748279239866781968,2954312706550833698643⟩ ⟨5393244837719600345909,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g144_1 n) :=
    cheap (x:=buyer144 n) low (g144_1_ticket n)
      (by unfold buyer144 g144_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g144_1 ⟨16179734513158801037711,26588814358957503287787⟩ ⟨1797748279239866781968,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g144_2 n) :=
    cheap (x:=buyer144 n) low (g144_2_ticket n)
      (by unfold buyer144 g144_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g144_2 ⟨436852831855287628018105,717897987691852588770249⟩ ⟨16179734513158801037711,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g144_3 n) :=
    cheap (x:=buyer144 n) low (g144_3_ticket n)
      (by unfold buyer144 g144_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g144_3 ⟨16179734513158801037725,26588814358957503287787⟩ ⟨436852831855287628018105,717897987691852588770249⟩
    98 98 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b144 ⟨16179734513158801037725,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b144) ⟨5393244837719600345909,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b144 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer145 (n : ℕ) : ℕ := 2996987014337838315922+4786794979138807529472*n
private def b145 : Form := ⟨2996987014337838315922,4786794979138807529472⟩
private def g145_0 : Form := ⟨2942835211046570338894516786,4700303586661678231257612288⟩
private theorem g145_0_ticket (n : ℕ) : Ticket (value g145_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g145_1 : Form := ⟨644324779657480018032323177266,1029117111767194540469970272256⟩
private theorem g145_1_ticket (n : ℕ) : Ticket (value g145_1 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_1) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g145_2 : Form := ⟨611605161940498610866619265586,976857258435266692711729594368⟩
private theorem g145_2_ticket (n : ℕ) : Ticket (value g145_2 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g145_3 : Form := ⟨2860435825137266369406114596914,4568695086235151240782399143936⟩
private theorem g145_3_ticket (n : ℕ) : Ticket (value g145_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g145_4 : Form := ⟨2260097442083766020271599181106,3609833154556168881605846237184⟩
private theorem g145_4_ticket (n : ℕ) : Ticket (value g145_4 n) := by
  let r := Row314JointInterior.b41472_31204[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g145_5 : Form := ⟨14898103255923262340656434994,23795286907474746045741662208⟩
private theorem g145_5_ticket (n : ℕ) : Ticket (value g145_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g145_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨131554985540206894526,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g145_6 : Form := ⟨804497575819856166395439206194,1284945493003636286470049759232⟩
private theorem g145_6_ticket (n : ℕ) : Ticket (value g145_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g145_7 : Form := ⟨1785756003621741053053955248690,2852213850513516153367582212096⟩
private theorem g145_7_ticket (n : ℕ) : Ticket (value g145_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:20515:15. -/
theorem pay145 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer145 n)) : Q P (buyer145 n) := by
  apply transfer inv low (by constructor <;> unfold buyer145 <;> omega) (by unfold buyer145; omega)
  intro budget
  have paid0 : Q P (value g145_0 n) :=
    cheap (x:=buyer145 n) low (g145_0_ticket n)
      (by unfold buyer145 g145_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g145_0 ⟨205519950809411739509,328256967394537077627⟩ ⟨49941348046687052700617,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g145_1 n) :=
    cheap (x:=buyer145 n) low (g145_1_ticket n)
      (by unfold buyer145 g145_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g145_1 ⟨205519950809411739509,328256967394537077627⟩ ⟨982995553602941258305272404,1570042899082081611640534563⟩
    68 68 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g145_2 n) :=
    cheap (x:=buyer145 n) low (g145_2_ticket n)
      (by unfold buyer145 g145_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g145_2 ⟨982995553602941258305272404,1570042899082081611640534563⟩ ⟨149824044140061158101703,239299329230617529590083⟩
    60 60 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g145_3 n) :=
    cheap (x:=buyer145 n) low (g145_3_ticket n)
      (by unfold buyer145 g145_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g145_3 ⟨5549038671854116966730,8862938119652501095929⟩ ⟨149824044140061158101703,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g145_4 n) :=
    cheap (x:=buyer145 n) low (g145_4_ticket n)
      (by unfold buyer145 g145_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g145_4 ⟨49941348046687052700578,79766443076872509863361⟩ ⟨5549038671854116966730,8862938119652501095929⟩
    92 92 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g145_5 n) :=
    cheap (x:=buyer145 n) low (g145_5_ticket n)
      (by unfold buyer145 g145_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g145_5 ⟨1849679557284705655577,2954312706550833698643⟩ ⟨49941348046687052700578,79766443076872509863361⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g145_6 n) :=
    cheap (x:=buyer145 n) low (g145_6_ticket n)
      (by unfold buyer145 g145_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g145_6 ⟨36407242726034861418711635,58149737003040059690390169⟩ ⟨1849679557284705655577,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g145_7 n) :=
    cheap (x:=buyer145 n) low (g145_7_ticket n)
      (by unfold buyer145 g145_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g145_7 ⟨1348416397260550422916631,2153693963075557766310747⟩ ⟨36407242726034861418711635,58149737003040059690390169⟩
    98 98 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b145 ⟨1348416397260550422916631,2153693963075557766310747⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b145) ⟨49941348046687052700617,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b145 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer146 (n : ℕ) : ℕ := 3212018820041339435410+4786794979138807529472*n
private def b146 : Form := ⟨3212018820041339435410,4786794979138807529472⟩
private def g146_0 : Form := ⟨3153981661228637915689292338,4700303586661678231257612288⟩
private theorem g146_0_ticket (n : ℕ) : Ticket (value g146_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_1 : Form := ⟨2870824196531666867260369291570,4278320775770274230051373318144⟩
private theorem g146_1_ticket (n : ℕ) : Ticket (value g146_1 n) := by
  let r := Row314JointInterior.b41472_10468[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_1) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_2 : Form := ⟨44856628070807294800943270194,66848762121410534844552708096⟩
private theorem g146_2_ticket (n : ℕ) : Ticket (value g146_2 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_2) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:21987:15. -/
theorem pay146 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer146 n)) : Q P (buyer146 n) := by
  apply transfer inv low (by constructor <;> unfold buyer146 <;> omega) (by unfold buyer146; omega)
  intro budget
  have paid0 : Q P (value g146_0 n) :=
    cheap (x:=buyer146 n) low (g146_0_ticket n)
      (by unfold buyer146 g146_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g146_0 ⟨53524606231780934979608,79766443076872509863361⟩ ⟨53524606231780934979638,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g146_1 n) :=
    cheap (x:=buyer146 n) low (g146_1_ticket n)
      (by unfold buyer146 g146_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g146_1 ⟨53524606231780934979608,79766443076872509863361⟩ ⟨481721456086028414816480,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g146_2 n) :=
    cheap (x:=buyer146 n) low (g146_2_ticket n)
      (by unfold buyer146 g146_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g146_2 ⟨53524606231780934979635,79766443076872509863361⟩ ⟨481721456086028414816480,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b146 ⟨53524606231780934979635,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b146) ⟨53524606231780934979638,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b146 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer147 (n : ℕ) : ℕ := 3429680090760236628370+4786794979138807529472*n
private def b147 : Form := ⟨3429680090760236628370,4786794979138807529472⟩
private def g147_0 : Form := ⟨3367710065285214471004656178,4700303586661678231257612288⟩
private theorem g147_0_ticket (n : ℕ) : Ticket (value g147_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_1 : Form := ⟨862133776713014904577243351090,1203277718185389627201948745728⟩
private theorem g147_1_ticket (n : ℕ) : Ticket (value g147_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_2 : Form := ⟨1091138061152409488606297792818,1522898362078383746927466381312⟩
private theorem g147_2_ticket (n : ℕ) : Ticket (value g147_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_3 : Form := ⟨47896320928500828032104269874,66848762121410534844552708096⟩
private theorem g147_3_ticket (n : ℕ) : Ticket (value g147_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:23477:15. -/
theorem pay147 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer147 n)) : Q P (buyer147 n) := by
  apply transfer inv low (by constructor <;> unfold buyer147 <;> omega) (by unfold buyer147; omega)
  intro budget
  have paid0 : Q P (value g147_0 n) :=
    cheap (x:=buyer147 n) low (g147_0_ticket n)
      (by unfold buyer147 g147_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g147_0 ⟨514365132894526350524069,717897987691852588770249⟩ ⟨6350186825858350006474,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g147_1 n) :=
    cheap (x:=buyer147 n) low (g147_1_ticket n)
      (by unfold buyer147 g147_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g147_1 ⟨514365132894526350524069,717897987691852588770249⟩ ⟨235192104661420370611,328256967394537077627⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g147_2 n) :=
    cheap (x:=buyer147 n) low (g147_2_ticket n)
      (by unfold buyer147 g147_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g147_2 ⟨6350186825858350006472,8862938119652501095929⟩ ⟨235192104661420370611,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g147_3 n) :=
    cheap (x:=buyer147 n) low (g147_3_ticket n)
      (by unfold buyer147 g147_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g147_3 ⟨6350186825858350006472,8862938119652501095929⟩ ⟨4629286196050737154719059,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b147 ⟨4629286196050737154719059,6461081889226673298932241⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b147) ⟨6350186825858350006474,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b147 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer148 (n : ℕ) : ℕ := 3567288759899297806738+4786794979138807529472*n
private def b148 : Form := ⟨3567288759899297806738,4786794979138807529472⟩
private def g148_0 : Form := ⟨3502832318051184346915443250,4700303586661678231257612288⟩
private theorem g148_0_ticket (n : ℕ) : Ticket (value g148_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_1 : Form := ⟨896725073421103192810404841522,1203277718185389627201948745728⟩
private theorem g148_1_ticket (n : ℕ) : Ticket (value g148_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_2 : Form := ⟨239396696236810630209590862130,321236373250909071617512439808⟩
private theorem g148_2_ticket (n : ℕ) : Ticket (value g148_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_3 : Form := ⟨189152945174763954733503891250,253816393679730624487911063552⟩
private theorem g148_3_ticket (n : ℕ) : Ticket (value g148_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_4 : Form := ⟨1077285133065647835943277248306,1445563679629090822278805979136⟩
private theorem g148_4_ticket (n : ℕ) : Ticket (value g148_4 n) := by
  let r := Row314JointInterior.b41472_34660[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_4) (r:=r) .b41472_34660Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_5 : Form := ⟨201990962449808969239364407858,271043189930454529177276121088⟩
private theorem g148_5_ticket (n : ℕ) : Ticket (value g148_5 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_5) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_6 : Form := ⟨1150401653327427645121065888562,1543675667650791810704955408384⟩
private theorem g148_6_ticket (n : ℕ) : Ticket (value g148_6 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_7 : Form := ⟨113619916378017545197142296882,152461794335880672662217818112⟩
private theorem g148_7_ticket (n : ℕ) : Ticket (value g148_7 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_7) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_8 : Form := ⟨957586784947242520838159978290,1284945493003636286470049759232⟩
private theorem g148_8_ticket (n : ℕ) : Ticket (value g148_8 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_8) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_9 : Form := ⟨2125570544405577938513764848178,2852213850513516153367582212096⟩
private theorem g148_9_ticket (n : ℕ) : Ticket (value g148_9 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_9) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:24419:15. -/
theorem pay148 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer148 n)) : Q P (buyer148 n) := by
  apply transfer inv low (by constructor <;> unfold buyer148 <;> omega) (by unfold buyer148; omega)
  intro budget
  have paid0 : Q P (value g148_0 n) :=
    cheap (x:=buyer148 n) low (g148_0_ticket n)
      (by unfold buyer148 g148_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g148_0 ⟨6604974658765840730120,8862938119652501095929⟩ ⟨19814923976297522190353,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g148_1 n) :=
    cheap (x:=buyer148 n) low (g148_1_ticket n)
      (by unfold buyer148 g148_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g148_1 ⟨6604974658765840730120,8862938119652501095929⟩ ⟨244628691065401508524,328256967394537077627⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g148_2 n) :=
    cheap (x:=buyer148 n) low (g148_2_ticket n)
      (by unfold buyer148 g148_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g148_2 ⟨4815026526240297892252367,6461081889226673298932241⟩ ⟨244628691065401508524,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g148_3 n) :=
    cheap (x:=buyer148 n) low (g148_3_ticket n)
      (by unfold buyer148 g148_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g148_3 ⟨2201658219588613576706,2954312706550833698643⟩ ⟨4815026526240297892252367,6461081889226673298932241⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g148_4 n) :=
    cheap (x:=buyer148 n) low (g148_4_ticket n)
      (by unfold buyer148 g148_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g148_4 ⟨2201658219588613576706,2954312706550833698643⟩ ⟨4815026526240297892252889,6461081889226673298932241⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g148_5 n) :=
    cheap (x:=buyer148 n) low (g148_5_ticket n)
      (by unfold buyer148 g148_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g148_5 ⟨4815026526240297892252889,6461081889226673298932241⟩ ⟨59444771928892566571028,79766443076872509863361⟩
    74 74 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g148_6 n) :=
    cheap (x:=buyer148 n) low (g148_6_ticket n)
      (by unfold buyer148 g148_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g148_6 ⟨59444771928892566571028,79766443076872509863361⟩ ⟨43335238736162681030275904,58149737003040059690390169⟩
    67 67 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g148_7 n) :=
    cheap (x:=buyer148 n) low (g148_7_ticket n)
      (by unfold buyer148 g148_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g148_7 ⟨6604974658765840730114,8862938119652501095929⟩ ⟨43335238736162681030275904,58149737003040059690390169⟩
    70 70 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g148_8 n) :=
    cheap (x:=buyer148 n) low (g148_8_ticket n)
      (by unfold buyer148 g148_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g148_8 ⟨4815026526240297892251337,6461081889226673298932241⟩ ⟨6604974658765840730114,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g148_9 n) :=
    cheap (x:=buyer148 n) low (g148_9_ticket n)
      (by unfold buyer148 g148_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g148_9 ⟨178334315786677699713167,239299329230617529590083⟩ ⟨4815026526240297892251337,6461081889226673298932241⟩
    98 98 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b148 ⟨178334315786677699713167,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b148) ⟨19814923976297522190353,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b148 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer149 (n : ℕ) : ℕ := 3829066610320951343506+4786794979138807529472*n
private def b149 : Form := ⟨3829066610320951343506,4786794979138807529472⟩
private def g149_0 : Form := ⟨3759880170446744875187343922,4700303586661678231257612288⟩
private theorem g149_0_ticket (n : ℕ) : Ticket (value g149_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g149_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g149_1 : Form := ⟨1711163242016651889864128738098,2139160387885137115025686659072⟩
private theorem g149_1_ticket (n : ℕ) : Ticket (value g149_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g149_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g149_2 : Form := ⟨1370476322127838507006695704626,1713260657338181715293399678976⟩
private theorem g149_2_ticket (n : ℕ) : Ticket (value g149_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g149_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g149_3 : Form := ⟨1624268233632993786082192070962,2030531149437844995903288508416⟩
private theorem g149_3_ticket (n : ℕ) : Ticket (value g149_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g149_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g149_4 : Form := ⟨53473851313020371558258051122,66848762121410534844552708096⟩
private theorem g149_4_ticket (n : ℕ) : Ticket (value g149_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g149_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:26211:15. -/
theorem pay149 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer149 n)) : Q P (buyer149 n) := by
  apply transfer inv low (by constructor <;> unfold buyer149 <;> omega) (by unfold buyer149; omega)
  intro budget
  have paid0 : Q P (value g149_0 n) :=
    cheap (x:=buyer149 n) low (g149_0_ticket n)
      (by unfold buyer149 g149_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g149_0 ⟨787740731909370764867,984770902183611232881⟩ ⟨7089666587184336883801,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g149_1 n) :=
    cheap (x:=buyer149 n) low (g149_1_ticket n)
      (by unfold buyer149 g149_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g149_1 ⟨787740731909370764867,984770902183611232881⟩ ⟨7089666587184336883799,8862938119652501095929⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g149_2 n) :=
    cheap (x:=buyer149 n) low (g149_2_ticket n)
      (by unfold buyer149 g149_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g149_2 ⟨7089666587184336883799,8862938119652501095929⟩ ⟨21268999761553010651399,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g149_3 n) :=
    cheap (x:=buyer149 n) low (g149_3_ticket n)
      (by unfold buyer149 g149_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g149_3 ⟨21268999761553010651399,26588814358957503287787⟩ ⟨2363222195728112294600,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g149_4 n) :=
    cheap (x:=buyer149 n) low (g149_4_ticket n)
      (by unfold buyer149 g149_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g149_4 ⟨2363222195728112294600,2954312706550833698643⟩ ⟨63806999284659031954208,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b149 ⟨63806999284659031954208,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b149) ⟨7089666587184336883801,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b149 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer150 (n : ℕ) : ℕ := 4076820647327159155090+4786794979138807529472*n
private def b150 : Form := ⟨4076820647327159155090,4786794979138807529472⟩
private def g150_0 : Form := ⟨4003157602178257518016107058,4700303586661678231257612288⟩
private theorem g150_0_ticket (n : ℕ) : Ticket (value g150_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_1 : Form := ⟨1024808346157633924612174776370,1203277718185389627201948745728⟩
private theorem g150_1_ticket (n : ℕ) : Ticket (value g150_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_2 : Form := ⟨1297023063105755435838007877938,1522898362078383746927466381312⟩
private theorem g150_2_ticket (n : ℕ) : Ticket (value g150_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_3 : Form := ⟨1821881504280238088200419160882,2139160387885137115025686659072⟩
private theorem g150_3_ticket (n : ℕ) : Ticket (value g150_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_4 : Form := ⟨20265985361027428684959485746,23795286907474746045741662208⟩
private theorem g150_4_ticket (n : ℕ) : Ticket (value g150_4 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g150_4) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨178955090143304654270,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g150_5 : Form := ⟨1094363209495481148987803946802,1284945493003636286470049759232⟩
private theorem g150_5_ticket (n : ℕ) : Ticket (value g150_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_6 : Form := ⟨2429175339040317450932775064114,2852213850513516153367582212096⟩
private theorem g150_6_ticket (n : ℕ) : Ticket (value g150_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:27907:15. -/
theorem pay150 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer150 n)) : Q P (buyer150 n) := by
  apply transfer inv low (by constructor <;> unfold buyer150 <;> omega) (by unfold buyer150; omega)
  intro budget
  have paid0 : Q P (value g150_0 n) :=
    cheap (x:=buyer150 n) low (g150_0_ticket n)
      (by unfold buyer150 g150_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g150_0 ⟨2516130958860137866895,2954312706550833698643⟩ ⟨7548392876580413600681,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g150_1 n) :=
    cheap (x:=buyer150 n) low (g150_1_ticket n)
      (by unfold buyer150 g150_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g150_1 ⟨2516130958860137866895,2954312706550833698643⟩ ⟨838710319620045955634,984770902183611232881⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g150_2 n) :=
    cheap (x:=buyer150 n) low (g150_2_ticket n)
      (by unfold buyer150 g150_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g150_2 ⟨22645178629741240802036,26588814358957503287787⟩ ⟨838710319620045955634,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g150_3 n) :=
    cheap (x:=buyer150 n) low (g150_3_ticket n)
      (by unfold buyer150 g150_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g150_3 ⟨22645178629741240802036,26588814358957503287787⟩ ⟨7548392876580413600678,8862938119652501095929⟩
    96 96 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g150_4 n) :=
    cheap (x:=buyer150 n) low (g150_4_ticket n)
      (by unfold buyer150 g150_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g150_4 ⟨22645178629741240802027,26588814358957503287787⟩ ⟨7548392876580413600678,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g150_5 n) :=
    cheap (x:=buyer150 n) low (g150_5_ticket n)
      (by unfold buyer150 g150_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g150_5 ⟨16508335221081364544674757,19383245667680019896796723⟩ ⟨22645178629741240802027,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g150_6 n) :=
    cheap (x:=buyer150 n) low (g150_6_ticket n)
      (by unfold buyer150 g150_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g150_6 ⟨1834259469009040504965245,2153693963075557766310747⟩ ⟨16508335221081364544674757,19383245667680019896796723⟩
    98 98 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b150 ⟨1834259469009040504965245,2153693963075557766310747⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b150) ⟨7548392876580413600681,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b150 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer151 (n : ℕ) : ℕ := 4109542878629865847186+4786794979138807529472*n
private def b151 : Form := ⟨4109542878629865847186,4786794979138807529472⟩
private def g151_0 : Form := ⟨4035288583727702584050094642,4700303586661678231257612288⟩
private theorem g151_0_ticket (n : ℕ) : Ticket (value g151_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g151_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g151_1 : Form := ⟨57390770968571770084296902962,66848762121410534844552708096⟩
private theorem g151_1_ticket (n : ℕ) : Ticket (value g151_1 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g151_1) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:28131:15. -/
theorem pay151 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer151 n)) : Q P (buyer151 n) := by
  apply transfer inv low (by constructor <;> unfold buyer151 <;> omega) (by unfold buyer151; omega)
  intro budget
  have paid0 : Q P (value g151_0 n) :=
    cheap (x:=buyer151 n) low (g151_0_ticket n)
      (by unfold buyer151 g151_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g151_0 ⟨22826938102898176859663,26588814358957503287787⟩ ⟨7608979367632725619891,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g151_1 n) :=
    cheap (x:=buyer151 n) low (g151_1_ticket n)
      (by unfold buyer151 g151_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g151_1 ⟨22826938102898176859672,26588814358957503287787⟩ ⟨22826938102898176859663,26588814358957503287787⟩
    91 91 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b151 ⟨22826938102898176859672,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b151) ⟨7608979367632725619891,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b151 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths18
