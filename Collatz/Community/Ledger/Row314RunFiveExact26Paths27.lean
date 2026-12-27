import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths27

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


abbrev buyer216 (n : ℕ) : ℕ := 12991291375078825130386+76588719666220920471552*n
private def b216 : Form := ⟨12991291375078825130386,76588719666220920471552⟩
private def g216_0 : Form := ⟨3673887841235912649035653619506,21658998927337013289635077423104⟩
private theorem g216_0_ticket (n : ℕ) : Ticket (value g216_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_1 : Form := ⟨1088559360366196340455005316402,6417481163655411345077059977216⟩
private theorem g216_1_ticket (n : ℕ) : Ticket (value g216_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_2 : Form := ⟨3923238627335420392305117979954,23129018874065453156460895666176⟩
private theorem g216_2_ticket (n : ℕ) : Ticket (value g216_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_3 : Form := ⟨5510831761853868973553330231602,32488498391005519934452616134656⟩
private theorem g216_3_ticket (n : ℕ) : Ticket (value g216_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_4 : Form := ⟨4354237441464785361819917143858,25669924654621645380308239908864⟩
private theorem g216_4_ticket (n : ℕ) : Ticket (value g216_4 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_5 : Form := ⟨181426560061032723409159718962,1069580193942568557512843329536⟩
private theorem g216_5_ticket (n : ℕ) : Ticket (value g216_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:88931:19. -/
theorem pay216 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer216 n)) : Q P (buyer216 n) := by
  apply transfer inv low (by constructor <;> unfold buyer216 <;> omega) (by unfold buyer216; omega)
  intro budget
  have paid0 : Q P (value g216_0 n) :=
    cheap (x:=buyer216 n) low (g216_0_ticket n)
      (by unfold buyer216 g216_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g216_0 ⟨121772788164272992705060,717897987691852588770249⟩ ⟨4510103265343444174262,26588814358957503287787⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g216_1 n) :=
    cheap (x:=buyer216 n) low (g216_1_ticket n)
      (by unfold buyer216 g216_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g216_1 ⟨1503367755114481391422,8862938119652501095929⟩ ⟨121772788164272992705060,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g216_2 n) :=
    cheap (x:=buyer216 n) low (g216_2_ticket n)
      (by unfold buyer216 g216_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g216_2 ⟨365318364492818978115167,2153693963075557766310747⟩ ⟨1503367755114481391422,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g216_3 n) :=
    cheap (x:=buyer216 n) low (g216_3_ticket n)
      (by unfold buyer216 g216_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g216_3 ⟨1095955093478456934345467,6461081889226673298932241⟩ ⟨365318364492818978115167,2153693963075557766310747⟩
    92 92 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g216_4 n) :=
    cheap (x:=buyer216 n) low (g216_4_ticket n)
      (by unfold buyer216 g216_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g216_4 ⟨1095955093478456934345467,6461081889226673298932241⟩ ⟨40590929388090997568351,239299329230617529590083⟩
    98 98 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g216_5 n) :=
    cheap (x:=buyer216 n) low (g216_5_ticket n)
      (by unfold buyer216 g216_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g216_5 ⟨40590929388090997568351,239299329230617529590083⟩ ⟨9863595841306112409109697,58149737003040059690390169⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b216 ⟨9863595841306112409109697,58149737003040059690390169⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b216) ⟨4510103265343444174262,26588814358957503287787⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b216 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer217 (n : ℕ) : ℕ := 15683863550844404365714+76588719666220920471552*n
private def b217 : Form := ⟨15683863550844404365714,76588719666220920471552⟩
private def g217_0 : Form := ⟨4435337022275104522499386810162,21658998927337013289635077423104⟩
private theorem g217_0_ticket (n : ℕ) : Ticket (value g217_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_1 : Form := ⟨4672618426758957850863559337266,22817710804108129226940657696768⟩
private theorem g217_1_ticket (n : ℕ) : Ticket (value g217_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_2 : Form := ⟨277208563892194032655264420402,1353687432958563330602192338944⟩
private theorem g217_2_ticket (n : ℕ) : Ticket (value g217_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_3 : Form := ⟨4989754150059492587795771128114,24366373793254139950839462100992⟩
private theorem g217_3_ticket (n : ℕ) : Ticket (value g217_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_4 : Form := ⟨123203806174308458957920275250,601638859092694813600974372864⟩
private theorem g217_4_ticket (n : ℕ) : Ticket (value g217_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_5 : Form := ⟨526263133014087108870051852850,2569890986007272572940099518464⟩
private theorem g217_5_ticket (n : ℕ) : Ticket (value g217_5 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_5) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_6 : Form := ⟨65782891626760888608759779890,321236373250909071617512439808⟩
private theorem g217_6_ticket (n : ℕ) : Ticket (value g217_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_7 : Form := ⟨4210105064112696870965473431346,20559127888058180583520796147712⟩
private theorem g217_7_ticket (n : ℕ) : Ticket (value g217_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_8 : Form := ⟨9345236853517915701725457322546,45635421608216258453881315393536⟩
private theorem g217_8_ticket (n : ℕ) : Ticket (value g217_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:107363:19. -/
theorem pay217 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer217 n)) : Q P (buyer217 n) := by
  apply transfer inv low (by constructor <;> unfold buyer217 <;> omega) (by unfold buyer217; omega)
  intro budget
  have paid0 : Q P (value g217_0 n) :=
    cheap (x:=buyer217 n) low (g217_0_ticket n)
      (by unfold buyer217 g217_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g217_0 ⟨147011389294064685279014,717897987691852588770249⟩ ⟨5444866270150543899224,26588814358957503287787⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g217_1 n) :=
    cheap (x:=buyer217 n) low (g217_1_ticket n)
      (by unfold buyer217 g217_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g217_1 ⟨147011389294064685279020,717897987691852588770249⟩ ⟨147011389294064685279014,717897987691852588770249⟩
    101 101 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g217_2 n) :=
    cheap (x:=buyer217 n) low (g217_2_ticket n)
      (by unfold buyer217 g217_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g217_2 ⟨147011389294064685279020,717897987691852588770249⟩ ⟨5444866270150543899208,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g217_3 n) :=
    cheap (x:=buyer217 n) low (g217_3_ticket n)
      (by unfold buyer217 g217_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g217_3 ⟨16334598810451631697620,79766443076872509863361⟩ ⟨5444866270150543899208,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g217_4 n) :=
    cheap (x:=buyer217 n) low (g217_4_ticket n)
      (by unfold buyer217 g217_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g217_4 ⟨7468952359602940877,36472996377170786403⟩ ⟨16334598810451631697620,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g217_5 n) :=
    cheap (x:=buyer217 n) low (g217_5_ticket n)
      (by unfold buyer217 g217_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g217_5 ⟨16334598810451631697650,79766443076872509863361⟩ ⟨7468952359602940877,36472996377170786403⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g217_6 n) :=
    cheap (x:=buyer217 n) low (g217_6_ticket n)
      (by unfold buyer217 g217_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g217_6 ⟨1814955423383514633074,8862938119652501095929⟩ ⟨16334598810451631697650,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g217_7 n) :=
    cheap (x:=buyer217 n) low (g217_7_ticket n)
      (by unfold buyer217 g217_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g217_7 ⟨3969307510939746502532545,19383245667680019896796723⟩ ⟨1814955423383514633074,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g217_8 n) :=
    cheap (x:=buyer217 n) low (g217_8_ticket n)
      (by unfold buyer217 g217_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g217_8 ⟨16334598810451631697668,79766443076872509863361⟩ ⟨3969307510939746502532545,19383245667680019896796723⟩
    102 102 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b217 ⟨16334598810451631697668,79766443076872509863361⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b217) ⟨5444866270150543899224,26588814358957503287787⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b217 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer218 (n : ℕ) : ℕ := 20919420559277475101074+76588719666220920471552*n
private def b218 : Form := ⟨20919420559277475101074,76588719666220920471552⟩
private def g218_0 : Form := ⟨5915932652073533165345534680882,21658998927337013289635077423104⟩
private theorem g218_0_ticket (n : ℕ) : Ticket (value g218_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_1 : Form := ⟨6232422876258536997236455859506,22817710804108129226940657696768⟩
private theorem g218_1_ticket (n : ℕ) : Ticket (value g218_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_2 : Form := ⟨369745790754595822833148662322,1353687432958563330602192338944⟩
private theorem g218_2_ticket (n : ℕ) : Ticket (value g218_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_3 : Form := ⟨6655424233582724810997687482674,24366373793254139950839462100992⟩
private theorem g218_3_ticket (n : ℕ) : Ticket (value g218_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_4 : Form := ⟨164331462557598143481424382770,601638859092694813600974372864⟩
private theorem g218_4_ticket (n : ℕ) : Ticket (value g218_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_5 : Form := ⟨369745790754595822833844226098,1353687432958563330602192338944⟩
private theorem g218_5_ticket (n : ℕ) : Ticket (value g218_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_6 : Form := ⟨292144822324618921745450141746,1069580193942568557512843329536⟩
private theorem g218_6_ticket (n : ℕ) : Ticket (value g218_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:143203:19. -/
theorem pay218 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer218 n)) : Q P (buyer218 n) := by
  apply transfer inv low (by constructor <;> unfold buyer218 <;> omega) (by unfold buyer218; omega)
  intro budget
  have paid0 : Q P (value g218_0 n) :=
    cheap (x:=buyer218 n) low (g218_0_ticket n)
      (by unfold buyer218 g218_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g218_0 ⟨588259341139312262518436,2153693963075557766310747⟩ ⟨588259341139312262518442,2153693963075557766310747⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g218_1 n) :=
    cheap (x:=buyer218 n) low (g218_1_ticket n)
      (by unfold buyer218 g218_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g218_1 ⟨806940111302211608393,2954312706550833698643⟩ ⟨588259341139312262518436,2153693963075557766310747⟩
    101 101 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g218_2 n) :=
    cheap (x:=buyer218 n) low (g218_2_ticket n)
      (by unfold buyer218 g218_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g218_2 ⟨806940111302211608393,2954312706550833698643⟩ ⟨2420820333906634825174,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g218_3 n) :=
    cheap (x:=buyer218 n) low (g218_3_ticket n)
      (by unfold buyer218 g218_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g218_3 ⟨588259341139312262517038,2153693963075557766310747⟩ ⟨2420820333906634825174,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g218_4 n) :=
    cheap (x:=buyer218 n) low (g218_4_ticket n)
      (by unfold buyer218 g218_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g218_4 ⟨2420820333906634825190,8862938119652501095929⟩ ⟨588259341139312262517038,2153693963075557766310747⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g218_5 n) :=
    cheap (x:=buyer218 n) low (g218_5_ticket n)
      (by unfold buyer218 g218_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g218_5 ⟨2420820333906634825190,8862938119652501095929⟩ ⟨7262461001719904475536,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g218_6 n) :=
    cheap (x:=buyer218 n) low (g218_6_ticket n)
      (by unfold buyer218 g218_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g218_6 ⟨7262461001719904475536,26588814358957503287787⟩ ⟨588259341139312262518435,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b218 ⟨588259341139312262518435,2153693963075557766310747⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b218) ⟨588259341139312262518442,2153693963075557766310747⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b218 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer219 (n : ℕ) : ℕ := 25257453509122019424658+76588719666220920471552*n
private def b219 : Form := ⟨25257453509122019424658,76588719666220920471552⟩
private def g219_0 : Form := ⟨1587269308487162485267454584114,4813110872741558508807794982912⟩
private theorem g219_0_ticket (n : ℕ) : Ticket (value g219_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_1 : Form := ⟨6779996050119969443905572949810,20559127888058180583520796147712⟩
private theorem g219_1_ticket (n : ℕ) : Ticket (value g219_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_2 : Form := ⟨15049664554544948008460621746738,45635421608216258453881315393536⟩
private theorem g219_2_ticket (n : ℕ) : Ticket (value g219_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:172899:19. -/
theorem pay219 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer219 n)) : Q P (buyer219 n) := by
  apply transfer inv low (by constructor <;> unfold buyer219 <;> omega) (by unfold buyer219; omega)
  intro budget
  have paid0 : Q P (value g219_0 n) :=
    cheap (x:=buyer219 n) low (g219_0_ticket n)
      (by unfold buyer219 g219_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g219_0 ⟨8768468065020231810197,26588814358957503287787⟩ ⟨26305404195060695430587,79766443076872509863361⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g219_1 n) :=
    cheap (x:=buyer219 n) low (g219_1_ticket n)
      (by unfold buyer219 g219_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g219_1 ⟨19176639658199246968896406,58149737003040059690390169⟩ ⟨26305404195060695430587,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g219_2 n) :=
    cheap (x:=buyer219 n) low (g219_2_ticket n)
      (by unfold buyer219 g219_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g219_2 ⟨236748637755546258875294,717897987691852588770249⟩ ⟨19176639658199246968896406,58149737003040059690390169⟩
    102 102 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b219 ⟨236748637755546258875294,717897987691852588770249⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b219) ⟨8768468065020231810197,26588814358957503287787⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b219 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer220 (n : ℕ) : ℕ := 32138471291634055248274+76588719666220920471552*n
private def b220 : Form := ⟨32138471291634055248274,76588719666220920471552⟩
private def g220_0 : Form := ⟨6059091715380110647629569875762,14439332618224675526423384948736⟩
private theorem g220_0_ticket (n : ℕ) : Ticket (value g220_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_1 : Form := ⟨448821608546674862787370551346,1069580193942568557512843329536⟩
private theorem g220_1_ticket (n : ℕ) : Ticket (value g220_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:220003:19. -/
theorem pay220 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer220 n)) : Q P (buyer220 n) := by
  apply transfer inv low (by constructor <;> unfold buyer220 <;> omega) (by unfold buyer220; omega)
  intro budget
  have paid0 : Q P (value g220_0 n) :=
    cheap (x:=buyer220 n) low (g220_0_ticket n)
      (by unfold buyer220 g220_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g220_0 ⟨33471920565248459988626,79766443076872509863361⟩ ⟨301247285087236139897615,717897987691852588770249⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g220_1 n) :=
    cheap (x:=buyer220 n) low (g220_1_ticket n)
      (by unfold buyer220 g220_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g220_1 ⟨301247285087236139897615,717897987691852588770249⟩ ⟨2711225565785125259078582,6461081889226673298932241⟩
    95 95 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b220 ⟨2711225565785125259078582,6461081889226673298932241⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b220) ⟨33471920565248459988626,79766443076872509863361⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b220 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1)).symm.trans hi.symm)


abbrev buyer221 (n : ℕ) : ℕ := 51285651208189285366162+76588719666220920471552*n
private def b221 : Form := ⟨51285651208189285366162,76588719666220920471552⟩
private def g221_0 : Form := ⟨50358983697584789214764765746,75204857386586851700121796608⟩
private theorem g221_0_ticket (n : ℕ) : Ticket (value g221_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_1 : Form := ⟨12891899826581706038979831400498,19252443490966234035231179931648⟩
private theorem g221_1_ticket (n : ℕ) : Ticket (value g221_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_2 : Form := ⟨3441721792081810437896667996466,5139781972014545145880199036928⟩
private theorem g221_2_ticket (n : ℕ) : Ticket (value g221_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_3 : Form := ⟨2719385119669578617597367306034,4061062298875689991806577016832⟩
private theorem g221_3_ticket (n : ℕ) : Ticket (value g221_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_4 : Form := ⟨1432433314064634004331125551154,2139160387885137115025686659072⟩
private theorem g221_4_ticket (n : ℕ) : Ticket (value g221_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_5 : Form := ⟨13766887168327241751586468515634,20559127888058180583520796147712⟩
private theorem g221_5_ticket (n : ℕ) : Ticket (value g221_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_6 : Form := ⟨30558577366712192092396850025010,45635421608216258453881315393536⟩
private theorem g221_6_ticket (n : ℕ) : Ticket (value g221_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:351075:19. -/
theorem pay221 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer221 n)) : Q P (buyer221 n) := by
  apply transfer inv low (by constructor <;> unfold buyer221 <;> omega) (by unfold buyer221; omega)
  intro budget
  have paid0 : Q P (value g221_0 n) :=
    cheap (x:=buyer221 n) low (g221_0_ticket n)
      (by unfold buyer221 g221_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g221_0 ⟨17804510444822195818160,26588814358957503287787⟩ ⟨5934836814940731939385,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g221_1 n) :=
    cheap (x:=buyer221 n) low (g221_1_ticket n)
      (by unfold buyer221 g221_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g221_1 ⟨17804510444822195818160,26588814358957503287787⟩ ⟨659426312771192437712,984770902183611232881⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g221_2 n) :=
    cheap (x:=buyer221 n) low (g221_2_ticket n)
      (by unfold buyer221 g221_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g221_2 ⟨116815393028478426762909055,174449211009120179071170507⟩ ⟨659426312771192437712,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g221_3 n) :=
    cheap (x:=buyer221 n) low (g221_3_ticket n)
      (by unfold buyer221 g221_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g221_3 ⟨160240594003399762363394,239299329230617529590083⟩ ⟨116815393028478426762909055,174449211009120179071170507⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g221_4 n) :=
    cheap (x:=buyer221 n) low (g221_4_ticket n)
      (by unfold buyer221 g221_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g221_4 ⟨160240594003399762363394,239299329230617529590083⟩ ⟨160240594003399762363388,239299329230617529590083⟩
    96 96 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g221_5 n) :=
    cheap (x:=buyer221 n) low (g221_5_ticket n)
      (by unfold buyer221 g221_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g221_5 ⟨38938464342826142254302440,58149737003040059690390169⟩ ⟨160240594003399762363388,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g221_6 n) :=
    cheap (x:=buyer221 n) low (g221_6_ticket n)
      (by unfold buyer221 g221_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g221_6 ⟨12979488114275380751434927,19383245667680019896796723⟩ ⟨38938464342826142254302440,58149737003040059690390169⟩
    102 102 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b221 ⟨12979488114275380751434927,19383245667680019896796723⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b221) ⟨5934836814940731939385,8862938119652501095929⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b221 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer222 (n : ℕ) : ℕ := 53978223383954864601490+76588719666220920471552*n
private def b222 : Form := ⟨53978223383954864601490,76588719666220920471552⟩
private def g222_0 : Form := ⟨15264836485943611167316925521714,21658998927337013289635077423104⟩
private theorem g222_0_ticket (n : ℕ) : Ticket (value g222_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g222_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:369507:19. -/
theorem pay222 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer222 n)) : Q P (buyer222 n) := by
  apply transfer inv low (by constructor <;> unfold buyer222 <;> omega) (by unfold buyer222; omega)
  intro budget
  have paid0 : Q P (value g222_0 n) :=
    cheap (x:=buyer222 n) low (g222_0_ticket n)
      (by unfold buyer222 g222_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g222_0 ⟨168653461046663659888046,239299329230617529590083⟩ ⟨6246424483209765181039,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b222 ⟨168653461046663659888046,239299329230617529590083⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b222) ⟨6246424483209765181039,8862938119652501095929⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b222 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer223 (n : ℕ) : ℕ := 56133216045461691038098+76588719666220920471552*n
private def b223 : Form := ⟨56133216045461691038098,76588719666220920471552⟩
private def g223_0 : Form := ⟨16723500481687402809403446486322,22817710804108129226940657696768⟩
private theorem g223_0_ticket (n : ℕ) : Ticket (value g223_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_1 : Form := ⟨992141263928232149092079014450,1353687432958563330602192338944⟩
private theorem g223_1_ticket (n : ℕ) : Ticket (value g223_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_2 : Form := ⟨17858542750708178683658433820978,24366373793254139950839462100992⟩
private theorem g223_2_ticket (n : ℕ) : Ticket (value g223_2 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_3 : Form := ⟨440951672856992066263171205938,601638859092694813600974372864⟩
private theorem g223_3_ticket (n : ℕ) : Ticket (value g223_3 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_4 : Form := ⟨6271312680632776053525827843890,8556641551540548460102746636288⟩
private theorem g223_4_ticket (n : ℕ) : Ticket (value g223_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_5 : Form := ⟨279039730479815291932400062258,380724590519595936731866595328⟩
private theorem g223_5_ticket (n : ℕ) : Ticket (value g223_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g223_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨2464009483477056396734,3361919107433565782016⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g223_6 : Form := ⟨15068145445910025764349595078450,20559127888058180583520796147712⟩
private theorem g223_6_ticket (n : ℕ) : Ticket (value g223_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_7 : Form := ⟨33447000963374805618805231620658,45635421608216258453881315393536⟩
private theorem g223_7_ticket (n : ℕ) : Ticket (value g223_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:384259:19. -/
theorem pay223 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer223 n)) : Q P (buyer223 n) := by
  apply transfer inv low (by constructor <;> unfold buyer223 <;> omega) (by unfold buyer223; omega)
  intro budget
  have paid0 : Q P (value g223_0 n) :=
    cheap (x:=buyer223 n) low (g223_0_ticket n)
      (by unfold buyer223 g223_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g223_0 ⟨6495802807987585188682,8862938119652501095929⟩ ⟨6495802807987585188683,8862938119652501095929⟩
    101 101 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g223_1 n) :=
    cheap (x:=buyer223 n) low (g223_1_ticket n)
      (by unfold buyer223 g223_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g223_1 ⟨6495802807987585188682,8862938119652501095929⟩ ⟨6495802807987585188679,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g223_2 n) :=
    cheap (x:=buyer223 n) low (g223_2_ticket n)
      (by unfold buyer223 g223_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g223_2 ⟨58462225271888266698085,79766443076872509863361⟩ ⟨6495802807987585188679,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g223_3 n) :=
    cheap (x:=buyer223 n) low (g223_3_ticket n)
      (by unfold buyer223 g223_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g223_3 ⟨240585289184725377359,328256967394537077627⟩ ⟨58462225271888266698085,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g223_4 n) :=
    cheap (x:=buyer223 n) low (g223_4_ticket n)
      (by unfold buyer223 g223_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g223_4 ⟨240585289184725377359,328256967394537077627⟩ ⟨19487408423962755566045,26588814358957503287787⟩
    98 98 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g223_5 n) :=
    cheap (x:=buyer223 n) low (g223_5_ticket n)
      (by unfold buyer223 g223_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g223_5 ⟨175386675815664800094400,239299329230617529590083⟩ ⟨19487408423962755566045,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g223_6 n) :=
    cheap (x:=buyer223 n) low (g223_6_ticket n)
      (by unfold buyer223 g223_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g223_6 ⟨1150711980026576753419341794,1570042899082081611640534563⟩ ⟨175386675815664800094400,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g223_7 n) :=
    cheap (x:=buyer223 n) low (g223_7_ticket n)
      (by unfold buyer223 g223_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g223_7 ⟨42618962223206546422940921,58149737003040059690390169⟩ ⟨1150711980026576753419341794,1570042899082081611640534563⟩
    102 102 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b223 ⟨42618962223206546422940921,58149737003040059690390169⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b223) ⟨6495802807987585188683,8862938119652501095929⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b223 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths27
