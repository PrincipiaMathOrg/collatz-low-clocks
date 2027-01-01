import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths18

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


abbrev buyer144 (n : ℕ) : ℕ := 46982909495496276370+74793671549043867648*n
private def b144 : Form := ⟨46982909495496276370,74793671549043867648⟩
private def g144_0 : Form := ⟨46133987140851478372848178,73442243541588722363400192⟩
private theorem g144_0_ticket (n : ℕ) : Ticket (value g144_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_1 : Form := ⟨4982470611211959664324153906,7931762302491582015247220736⟩
private theorem g144_1_ticket (n : ℕ) : Ticket (value g144_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_2 : Form := ⟨10498045073829314189577043762,16712190530352633711138177024⟩
private theorem g144_2_ticket (n : ℕ) : Ticket (value g144_2 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_3 : Form := ⟨4428862765521741923727815218,7050455379992517346886418432⟩
private theorem g144_3_ticket (n : ℕ) : Ticket (value g144_3 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_4 : Form := ⟨20996090147658628379136379186,33424381060705267422276354048⟩
private theorem g144_4_ticket (n : ℕ) : Ticket (value g144_4 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_4) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_5 : Form := ⟨13286588296565225770347750706,21151366139977552040659255296⟩
private theorem g144_5_ticket (n : ℕ) : Ticket (value g144_5 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_5) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_6 : Form := ⟨1868426479204484873907750706,2974410863434343255717707776⟩
private theorem g144_6_ticket (n : ℕ) : Ticket (value g144_6 n) := by
  let r := Row314JointInterior.b41472_19684[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_6) (r:=r) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_7 : Form := ⟨26573176593130451544669233458,42302732279955104081318510592⟩
private theorem g144_7_ticket (n : ℕ) : Ticket (value g144_7 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_7) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g144_8 : Form := ⟨5249022536914657095247333426,8356095265176316855569088512⟩
private theorem g144_8_ticket (n : ℕ) : Ticket (value g144_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g144_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:643:10. -/
theorem pay144 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer144 n)) : Q P (buyer144 n) := by
  apply transfer inv low (by constructor <;> unfold buyer144 <;> omega) (by unfold buyer144; omega)
  intro budget
  have paid0 : Q P (value g144_0 n) :=
    cheap (x:=buyer144 n) low (g144_0_ticket n)
      (by unfold buyer144 g144_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g144_0 ⟨68733388226349935122,109418989131512359209⟩ ⟨68733388226349935126,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g144_1 n) :=
    cheap (x:=buyer144 n) low (g144_1_ticket n)
      (by unfold buyer144 g144_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g144_1 ⟨206200164679049805367,328256967394537077627⟩ ⟨68733388226349935122,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g144_2 n) :=
    cheap (x:=buyer144 n) low (g144_2_ticket n)
      (by unfold buyer144 g144_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g144_2 ⟨206200164679049805367,328256967394537077627⟩ ⟨1352879280459245772944173,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g144_3 n) :=
    cheap (x:=buyer144 n) low (g144_3_ticket n)
      (by unfold buyer144 g144_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g144_3 ⟨1352879280459245772944173,2153693963075557766310747⟩ ⟨618600494037149416072,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g144_4 n) :=
    cheap (x:=buyer144 n) low (g144_4_ticket n)
      (by unfold buyer144 g144_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g144_4 ⟨848560348473455990,1350851717672992089⟩ ⟨618600494037149416072,984770902183611232881⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g144_5 n) :=
    cheap (x:=buyer144 n) low (g144_5_ticket n)
      (by unfold buyer144 g144_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g144_5 ⟨848560348473455990,1350851717672992089⟩ ⟨22911129408783311705,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g144_6 n) :=
    cheap (x:=buyer144 n) low (g144_6_ticket n)
      (by unfold buyer144 g144_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g144_6 ⟨2545681045420367968,4052555153018976267⟩ ⟨22911129408783311705,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g144_7 n) :=
    cheap (x:=buyer144 n) low (g144_7_ticket n)
      (by unfold buyer144 g144_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g144_7 ⟨2545681045420367968,4052555153018976267⟩ ⟨1855801482111448248374,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g144_8 n) :=
    cheap (x:=buyer144 n) low (g144_8_ticket n)
      (by unfold buyer144 g144_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g144_8 ⟨1855801482111448248374,2954312706550833698643⟩ ⟨1855801482111448248380,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b144 ⟨1855801482111448248380,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b144) ⟨68733388226349935126,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b144 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8))))))))).symm.trans hi.symm)


abbrev buyer145 (n : ℕ) : ℕ := 47494194359601068434+74793671549043867648*n
private def b145 : Form := ⟨47494194359601068434,74793671549043867648⟩
private def g145_0 : Form := ⟨13431177713537728569473015602,21151366139977552040659255296⟩
private theorem g145_0_ticket (n : ℕ) : Ticket (value g145_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g145_1 : Form := ⟨3979608211418586242803655986,6267071448882237641676816384⟩
private theorem g145_1_ticket (n : ℕ) : Ticket (value g145_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g145_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:650:10. -/
theorem pay145 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer145 n)) : Q P (buyer145 n) := by
  apply transfer inv low (by constructor <;> unfold buyer145 <;> omega) (by unfold buyer145; omega)
  intro budget
  have paid0 : Q P (value g145_0 n) :=
    cheap (x:=buyer145 n) low (g145_0_ticket n)
      (by unfold buyer145 g145_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g145_0 ⟨208444108792098398681,328256967394537077627⟩ ⟨208444108792098398680,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g145_1 n) :=
    cheap (x:=buyer145 n) low (g145_1_ticket n)
      (by unfold buyer145 g145_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g145_1 ⟨625332326376295196039,984770902183611232881⟩ ⟨208444108792098398681,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b145 ⟨625332326376295196039,984770902183611232881⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b145) ⟨208444108792098398680,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b145 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer146 (n : ℕ) : ℕ := 48297642003194313106+74793671549043867648*n
private def b146 : Form := ⟨48297642003194313106,74793671549043867648⟩
private def g146_0 : Form := ⟨47424964078105967633142322,73442243541588722363400192⟩
private theorem g146_0_ticket (n : ℕ) : Ticket (value g146_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_1 : Form := ⟨12140790803995127714135803954,18801214346646712925030449152⟩
private theorem g146_1_ticket (n : ℕ) : Ticket (value g146_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_2 : Form := ⟨3241199888713054725516108082,5019318332045454244023631872⟩
private theorem g146_2_ticket (n : ℕ) : Ticket (value g146_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_3 : Form := ⟨2560948060217722252259641138,3965881151245791007623610368⟩
private theorem g146_3_ticket (n : ℕ) : Ticket (value g146_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_4 : Form := ⟨21583628095991338159460987698,33424381060705267422276354048⟩
private theorem g146_4_ticket (n : ℕ) : Ticket (value g146_4 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_5 : Form := ⟨15365688361306333513927303474,23795286907474746045741662208⟩
private theorem g146_5_ticket (n : ℕ) : Ticket (value g146_5 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_5) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_6 : Form := ⟨27316779308989037358598660402,42302732279955104081318510592⟩
private theorem g146_6_ticket (n : ℕ) : Ticket (value g146_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g146_7 : Form := ⟨5395907023997834539974133810,8356095265176316855569088512⟩
private theorem g146_7_ticket (n : ℕ) : Ticket (value g146_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g146_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:661:10. -/
theorem pay146 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer146 n)) : Q P (buyer146 n) := by
  apply transfer inv low (by constructor <;> unfold buyer146 <;> omega) (by unfold buyer146; omega)
  intro budget
  have paid0 : Q P (value g146_0 n) :=
    cheap (x:=buyer146 n) low (g146_0_ticket n)
      (by unfold buyer146 g146_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g146_0 ⟨635910920052095707289,984770902183611232881⟩ ⟨211970306684031902444,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g146_1 n) :=
    cheap (x:=buyer146 n) low (g146_1_ticket n)
      (by unfold buyer146 g146_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g146_1 ⟨635910920052095707289,984770902183611232881⟩ ⟨872305788823176554,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g146_2 n) :=
    cheap (x:=buyer146 n) low (g146_2_ticket n)
      (by unfold buyer146 g146_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g146_2 ⟨1907732760156287121898,2954312706550833698643⟩ ⟨872305788823176554,1350851717672992089⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g146_3 n) :=
    cheap (x:=buyer146 n) low (g146_3_ticket n)
      (by unfold buyer146 g146_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g146_3 ⟨70656768894677300813,109418989131512359209⟩ ⟨1907732760156287121898,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g146_4 n) :=
    cheap (x:=buyer146 n) low (g146_4_ticket n)
      (by unfold buyer146 g146_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g146_4 ⟨635910920052095707319,984770902183611232881⟩ ⟨70656768894677300813,109418989131512359209⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g146_5 n) :=
    cheap (x:=buyer146 n) low (g146_5_ticket n)
      (by unfold buyer146 g146_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g146_5 ⟨635910920052095707319,984770902183611232881⟩ ⟨70656768894677300819,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g146_6 n) :=
    cheap (x:=buyer146 n) low (g146_6_ticket n)
      (by unfold buyer146 g146_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g146_6 ⟨70656768894677300819,109418989131512359209⟩ ⟨5723198280468861365942,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g146_7 n) :=
    cheap (x:=buyer146 n) low (g146_7_ticket n)
      (by unfold buyer146 g146_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g146_7 ⟨5723198280468861365942,8862938119652501095929⟩ ⟨17169594841406584097900,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b146 ⟨17169594841406584097900,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b146) ⟨211970306684031902444,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b146 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer147 (n : ℕ) : ℕ := 50634944239101933970+74793671549043867648*n
private def b147 : Form := ⟨50634944239101933970,74793671549043867648⟩
private def g147_0 : Form := ⟨49720034188780615206998578,73442243541588722363400192⟩
private theorem g147_0_ticket (n : ℕ) : Ticket (value g147_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_1 : Form := ⟨12728328752327837493043005490,18801214346646712925030449152⟩
private theorem g147_1_ticket (n : ℕ) : Ticket (value g147_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_2 : Form := ⟨3398053586589475170641846578,5019318332045454244023631872⟩
private theorem g147_2_ticket (n : ℕ) : Ticket (value g147_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_3 : Form := ⟨2684881846194153221247878962,3965881151245791007623610368⟩
private theorem g147_3_ticket (n : ℕ) : Ticket (value g147_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_4 : Form := ⟨268791348157956532058851378,397035922749689251724525568⟩
private theorem g147_4_ticket (n : ℕ) : Ticket (value g147_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_5 : Form := ⟨28638739692737634361139863858,42302732279955104081318510592⟩
private theorem g147_5_ticket (n : ℕ) : Ticket (value g147_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g147_6 : Form := ⟨5657035001034594441710667826,8356095265176316855569088512⟩
private theorem g147_6_ticket (n : ℕ) : Ticket (value g147_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g147_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:693:10. -/
theorem pay147 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer147 n)) : Q P (buyer147 n) := by
  apply transfer inv low (by constructor <;> unfold buyer147 <;> omega) (by unfold buyer147; omega)
  intro budget
  have paid0 : Q P (value g147_0 n) :=
    cheap (x:=buyer147 n) low (g147_0_ticket n)
      (by unfold buyer147 g147_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g147_0 ⟨666685010745333558317,984770902183611232881⟩ ⟨74076112305037062040,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g147_1 n) :=
    cheap (x:=buyer147 n) low (g147_1_ticket n)
      (by unfold buyer147 g147_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g147_1 ⟨666685010745333558317,984770902183611232881⟩ ⟨2743559715001372669,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g147_2 n) :=
    cheap (x:=buyer147 n) low (g147_2_ticket n)
      (by unfold buyer147 g147_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g147_2 ⟨6000165096708002024942,8862938119652501095929⟩ ⟨2743559715001372669,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g147_3 n) :=
    cheap (x:=buyer147 n) low (g147_3_ticket n)
      (by unfold buyer147 g147_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g147_3 ⟨74076112305037062038,109418989131512359209⟩ ⟨6000165096708002024942,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g147_4 n) :=
    cheap (x:=buyer147 n) low (g147_4_ticket n)
      (by unfold buyer147 g147_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g147_4 ⟨74076112305037062038,109418989131512359209⟩ ⟨8230679145004118005,12157665459056928801⟩
    63 63 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g147_5 n) :=
    cheap (x:=buyer147 n) low (g147_5_ticket n)
      (by unfold buyer147 g147_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g147_5 ⟨8230679145004118005,12157665459056928801⟩ ⟨18000495290124006075568,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g147_6 n) :=
    cheap (x:=buyer147 n) low (g147_6_ticket n)
      (by unfold buyer147 g147_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g147_6 ⟨18000495290124006075568,26588814358957503287787⟩ ⟨54001485870372018226927,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b147 ⟨54001485870372018226927,79766443076872509863361⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b147) ⟨74076112305037062040,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b147 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer148 (n : ℕ) : ℕ := 52314880221160536466+74793671549043867648*n
private def b148 : Form := ⟨52314880221160536466,74793671549043867648⟩
private def g148_0 : Form := ⟨51369615830828018150707762,73442243541588722363400192⟩
private theorem g148_0_ticket (n : ℕ) : Ticket (value g148_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_1 : Form := ⟨13150621652691972646632556594,18801214346646712925030449152⟩
private theorem g148_1_ticket (n : ℕ) : Ticket (value g148_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_2 : Form := ⟨3510792181938152365575971122,5019318332045454244023631872⟩
private theorem g148_2_ticket (n : ℕ) : Ticket (value g148_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_3 : Form := ⟨2773959254864712980208174898,3965881151245791007623610368⟩
private theorem g148_3_ticket (n : ℕ) : Ticket (value g148_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_4 : Form := ⟨5844720734529765620612364082,8356095265176316855569088512⟩
private theorem g148_4_ticket (n : ℕ) : Ticket (value g148_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_5 : Form := ⟨24965633293782416820891945010,35692930361212119068612493312⟩
private theorem g148_5_ticket (n : ℕ) : Ticket (value g148_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_6 : Form := ⟨4931483119759489742402335282,7050455379992517346886418432⟩
private theorem g148_6_ticket (n : ℕ) : Ticket (value g148_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_7 : Form := ⟨11689441469059531241249980210,16712190530352633711138177024⟩
private theorem g148_7_ticket (n : ℕ) : Ticket (value g148_7 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_8 : Form := ⟨5547918509729425960332988978,7931762302491582015247220736⟩
private theorem g148_8_ticket (n : ℕ) : Ticket (value g148_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_9 : Form := ⟨14043168727752609462100414258,20077273328181816976094527488⟩
private theorem g148_9_ticket (n : ℕ) : Ticket (value g148_9 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_9) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g148_10 : Form := ⟨31171843917492083310749061682,44565841414273689896368472064⟩
private theorem g148_10_ticket (n : ℕ) : Ticket (value g148_10 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g148_10) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:716:10. -/
theorem pay148 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer148 n)) : Q P (buyer148 n) := by
  apply transfer inv low (by constructor <;> unfold buyer148 <;> omega) (by unfold buyer148; omega)
  intro budget
  have paid0 : Q P (value g148_0 n) :=
    cheap (x:=buyer148 n) low (g148_0_ticket n)
      (by unfold buyer148 g148_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g148_0 ⟨8503751709025904492,12157665459056928801⟩ ⟨76533765381233140421,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g148_1 n) :=
    cheap (x:=buyer148 n) low (g148_1_ticket n)
      (by unfold buyer148 g148_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g148_1 ⟨8503751709025904492,12157665459056928801⟩ ⟨2834583903008634833,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g148_2 n) :=
    cheap (x:=buyer148 n) low (g148_2_ticket n)
      (by unfold buyer148 g148_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g148_2 ⟨18597704987639653121330,26588814358957503287787⟩ ⟨2834583903008634833,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g148_3 n) :=
    cheap (x:=buyer148 n) low (g148_3_ticket n)
      (by unfold buyer148 g148_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g148_3 ⟨8503751709025904491,12157665459056928801⟩ ⟨18597704987639653121330,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g148_4 n) :=
    cheap (x:=buyer148 n) low (g148_4_ticket n)
      (by unfold buyer148 g148_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g148_4 ⟨8503751709025904491,12157665459056928801⟩ ⟨229601296143699421243,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g148_5 n) :=
    cheap (x:=buyer148 n) low (g148_5_ticket n)
      (by unfold buyer148 g148_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g148_5 ⟨25511255127077713472,36472996377170786403⟩ ⟨229601296143699421243,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g148_6 n) :=
    cheap (x:=buyer148 n) low (g148_6_ticket n)
      (by unfold buyer148 g148_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g148_6 ⟨13557726935989307124921541,19383245667680019896796723⟩ ⟨25511255127077713472,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g148_7 n) :=
    cheap (x:=buyer148 n) low (g148_7_ticket n)
      (by unfold buyer148 g148_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g148_7 ⟨76533765381233140418,109418989131512359209⟩ ⟨13557726935989307124921541,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g148_8 n) :=
    cheap (x:=buyer148 n) low (g148_8_ticket n)
      (by unfold buyer148 g148_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g148_8 ⟨76533765381233140418,109418989131512359209⟩ ⟨229601296143699421250,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g148_9 n) :=
    cheap (x:=buyer148 n) low (g148_9_ticket n)
      (by unfold buyer148 g148_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g148_9 ⟨18597704987639653121053,26588814358957503287787⟩ ⟨229601296143699421250,328256967394537077627⟩
    75 75 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g148_10 n) :=
    cheap (x:=buyer148 n) low (g148_10_ticket n)
      (by unfold buyer148 g148_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g148_10 ⟨2066411665293294791350,2954312706550833698643⟩ ⟨18597704987639653121053,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b148 ⟨2066411665293294791350,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b148) ⟨76533765381233140421,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b148 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer149 (n : ℕ) : ℕ := 55528670795533515154+74793671549043867648*n
private def b149 : Form := ⟨55528670795533515154,74793671549043867648⟩
/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:760:10. -/
theorem pay149 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer149 n)) : Q P (buyer149 n) := by
  apply transfer inv low (by constructor <;> unfold buyer149 <;> omega) (by unfold buyer149; omega)
  intro budget
  have lo := Row314DyadicAnchor.contact inv b149 ⟨731118263134300308947,984770902183611232881⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b149) ⟨731118263134300308947,984770902183611232881⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b149 n (by decide +kernel)] at hi
  exact lo.trans hi.symm


abbrev buyer150 (n : ℕ) : ℕ := 56624281218615212434+74793671549043867648*n
private def b150 : Form := ⟨56624281218615212434,74793671549043867648⟩
private def g150_0 : Form := ⟨55601151347384399615005234,73442243541588722363400192⟩
private theorem g150_0_ticket (n : ℕ) : Ticket (value g150_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_1 : Form := ⟨15199964749591210244902735666,20077273328181816976094527488⟩
private theorem g150_1_ticket (n : ℕ) : Ticket (value g150_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_2 : Form := ⟨33739602358353555677824979506,44565841414273689896368472064⟩
private theorem g150_2_ticket (n : ℕ) : Ticket (value g150_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_3 : Form := ⟨10675421058697804726662094642,14100910759985034693772836864⟩
private theorem g150_3_ticket (n : ℕ) : Ticket (value g150_3 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_3) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_4 : Form := ⟨25304701768765166759206597426,33424381060705267422276354048⟩
private theorem g150_4_ticket (n : ℕ) : Ticket (value g150_4 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_5 : Form := ⟨18014773036552545476050886962,23795286907474746045741662208⟩
private theorem g150_5_ticket (n : ℕ) : Ticket (value g150_5 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_5) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_6 : Form := ⟨32026263176093414180151697714,42302732279955104081318510592⟩
private theorem g150_6_ticket (n : ℕ) : Ticket (value g150_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g150_7 : Form := ⟨6326175442191291689910536242,8356095265176316855569088512⟩
private theorem g150_7_ticket (n : ℕ) : Ticket (value g150_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g150_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:775:10. -/
theorem pay150 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer150 n)) : Q P (buyer150 n) := by
  apply transfer inv low (by constructor <;> unfold buyer150 <;> omega) (by unfold buyer150; omega)
  intro budget
  have paid0 : Q P (value g150_0 n) :=
    cheap (x:=buyer150 n) low (g150_0_ticket n)
      (by unfold buyer150 g150_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g150_0 ⟨248514539382251850527,328256967394537077627⟩ ⟨82838179794083950181,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g150_1 n) :=
    cheap (x:=buyer150 n) low (g150_1_ticket n)
      (by unfold buyer150 g150_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g150_1 ⟨181167099209661599032654,239299329230617529590083⟩ ⟨248514539382251850527,328256967394537077627⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g150_2 n) :=
    cheap (x:=buyer150 n) low (g150_2_ticket n)
      (by unfold buyer150 g150_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g150_2 ⟨248514539382251850539,328256967394537077627⟩ ⟨181167099209661599032654,239299329230617529590083⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g150_3 n) :=
    cheap (x:=buyer150 n) low (g150_3_ticket n)
      (by unfold buyer150 g150_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g150_3 ⟨248514539382251850539,328256967394537077627⟩ ⟨248514539382251850536,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g150_4 n) :=
    cheap (x:=buyer150 n) low (g150_4_ticket n)
      (by unfold buyer150 g150_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g150_4 ⟨745543618146755551604,984770902183611232881⟩ ⟨248514539382251850536,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g150_5 n) :=
    cheap (x:=buyer150 n) low (g150_5_ticket n)
      (by unfold buyer150 g150_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g150_5 ⟨745543618146755551604,984770902183611232881⟩ ⟨27612726598027983395,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g150_6 n) :=
    cheap (x:=buyer150 n) low (g150_6_ticket n)
      (by unfold buyer150 g150_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g150_6 ⟨27612726598027983395,36472996377170786403⟩ ⟨248514539382251850538,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g150_7 n) :=
    cheap (x:=buyer150 n) low (g150_7_ticket n)
      (by unfold buyer150 g150_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g150_7 ⟨248514539382251850538,328256967394537077627⟩ ⟨6709892563320799964537,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b150 ⟨6709892563320799964537,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b150) ⟨82838179794083950181,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b150 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer151 (n : ℕ) : ℕ := 59984153182732417426+74793671549043867648*n
private def b151 : Form := ⟨59984153182732417426,74793671549043867648⟩
private def g151_0 : Form := ⟨2120411326733251398207921970,2643920767497194005082406912⟩
private theorem g151_0_ticket (n : ℕ) : Ticket (value g151_0 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g151_0) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g151_1 : Form := ⟨33926581227732022371304677682,42302732279955104081318510592⟩
private theorem g151_1_ticket (n : ℕ) : Ticket (value g151_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g151_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g151_2 : Form := ⟨6701546909181634048656803890,8356095265176316855569088512⟩
private theorem g151_2_ticket (n : ℕ) : Ticket (value g151_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g151_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:821:10. -/
theorem pay151 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer151 n)) : Q P (buyer151 n) := by
  apply transfer inv low (by constructor <;> unfold buyer151 <;> omega) (by unfold buyer151; omega)
  intro budget
  have paid0 : Q P (value g151_0 n) :=
    cheap (x:=buyer151 n) low (g151_0_ticket n)
      (by unfold buyer151 g151_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g151_0 ⟨87753485946476106941,109418989131512359209⟩ ⟨9750387327386234105,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g151_1 n) :=
    cheap (x:=buyer151 n) low (g151_1_ticket n)
      (by unfold buyer151 g151_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g151_1 ⟨9750387327386234105,12157665459056928801⟩ ⟨63972291254981081959624,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g151_2 n) :=
    cheap (x:=buyer151 n) low (g151_2_ticket n)
      (by unfold buyer151 g151_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g151_2 ⟨63972291254981081959624,79766443076872509863361⟩ ⟨63972291254981081959847,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b151 ⟨63972291254981081959847,79766443076872509863361⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b151) ⟨87753485946476106941,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b151 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths18
