import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths6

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


abbrev buyer48 (n : ℕ) : ℕ := 80033823925127477650+299174686196175470592*n
private def b48 : Form := ⟨80033823925127477650,299174686196175470592⟩
private def g48_0 : Form := ⟨22633261322287728016849674034,84605464559910208162637021184⟩
private theorem g48_0_ticket (n : ℕ) : Ticket (value g48_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g48_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g48_1 : Form := ⟨20118454508700202681674535474,75204857386586851700121796608⟩
private theorem g48_1_ticket (n : ℕ) : Ticket (value g48_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g48_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g48_2 : Form := ⟨8941535337200090080740509746,33424381060705267422276354048⟩
private theorem g48_2_ticket (n : ℕ) : Ticket (value g48_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g48_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:547:11. -/
theorem pay48 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer48 n)) : Q P (buyer48 n) := by
  apply transfer inv low (by constructor <;> unfold buyer48 <;> omega) (by unfold buyer48; omega)
  intro budget
  have paid0 : Q P (value g48_0 n) :=
    cheap (x:=buyer48 n) low (g48_0_ticket n)
      (by unfold buyer48 g48_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g48_0 ⟨87813780853851325276,328256967394537077627⟩ ⟨790324027684661927485,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g48_1 n) :=
    cheap (x:=buyer48 n) low (g48_1_ticket n)
      (by unfold buyer48 g48_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g48_1 ⟨790324027684661927483,2954312706550833698643⟩ ⟨87813780853851325276,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g48_2 n) :=
    cheap (x:=buyer48 n) low (g48_2_ticket n)
      (by unfold buyer48 g48_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g48_2 ⟨790324027684661927483,2954312706550833698643⟩ ⟨21338748747485872042085,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b48 ⟨21338748747485872042085,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b48) ⟨790324027684661927485,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b48 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2))).symm.trans hi.symm)


abbrev buyer49 (n : ℕ) : ℕ := 89383032868757961106+299174686196175470592*n
private def b49 : Form := ⟨89383032868757961106,299174686196175470592⟩
private def g49_0 : Form := ⟨87767993367308757017334322,293768974166354889453600768⟩
private theorem g49_0_ticket (n : ℕ) : Ticket (value g49_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g49_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g49_1 : Form := ⟨22468606302031041796488955954,75204857386586851700121796608⟩
private theorem g49_1_ticket (n : ℕ) : Ticket (value g49_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g49_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g49_2 : Form := ⟨5998393796697007862491980082,20077273328181816976094527488⟩
private theorem g49_2_ticket (n : ℕ) : Ticket (value g49_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g49_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g49_3 : Form := ⟨4739471641834672879006009138,15863524604983164030494441472⟩
private theorem g49_3_ticket (n : ℕ) : Ticket (value g49_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g49_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g49_4 : Form := ⟨1248255905668391210942089522,4178047632588158427784544256⟩
private theorem g49_4_ticket (n : ℕ) : Ticket (value g49_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g49_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:611:11. -/
theorem pay49 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer49 n)) : Q P (buyer49 n) := by
  apply transfer inv low (by constructor <;> unfold buyer49 <;> omega) (by unfold buyer49; omega)
  intro budget
  have paid0 : Q P (value g49_0 n) :=
    cheap (x:=buyer49 n) low (g49_0_ticket n)
      (by unfold buyer49 g49_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g49_0 ⟨32690603694976869650,109418989131512359209⟩ ⟨7943816697879379325111,26588814358957503287787⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g49_1 n) :=
    cheap (x:=buyer49 n) low (g49_1_ticket n)
      (by unfold buyer49 g49_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g49_1 ⟨32690603694976869650,109418989131512359209⟩ ⟨3632289299441874406,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g49_2 n) :=
    cheap (x:=buyer49 n) low (g49_2_ticket n)
      (by unfold buyer49 g49_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g49_2 ⟨23831450093638137974698,79766443076872509863361⟩ ⟨3632289299441874406,12157665459056928801⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g49_3 n) :=
    cheap (x:=buyer49 n) low (g49_3_ticket n)
      (by unfold buyer49 g49_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g49_3 ⟨882646299764375480552,2954312706550833698643⟩ ⟨23831450093638137974698,79766443076872509863361⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g49_4 n) :=
    cheap (x:=buyer49 n) low (g49_4_ticket n)
      (by unfold buyer49 g49_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g49_4 ⟨7943816697879379325105,26588814358957503287787⟩ ⟨882646299764375480552,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b49 ⟨7943816697879379325105,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b49) ⟨7943816697879379325111,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b49 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer50 (n : ℕ) : ℕ := 136129077586910378386+299174686196175470592*n
private def b50 : Form := ⟨136129077586910378386,299174686196175470592⟩
private def g50_0 : Form := ⟨38496785927270892047344115506,84605464559910208162637021184⟩
private theorem g50_0_ticket (n : ℕ) : Ticket (value g50_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g50_1 : Form := ⟨40556284762886207259761272114,89131682828547379792736944128⟩
private theorem g50_1_ticket (n : ℕ) : Ticket (value g50_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g50_2 : Form := ⟨2406049120454430752011751986,5287841534994388010164813824⟩
private theorem g50_2_ticket (n : ℕ) : Ticket (value g50_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g50_3 : Form := ⟨43308884168179753537223096626,95181147629898984182966648832⟩
private theorem g50_3_ticket (n : ℕ) : Ticket (value g50_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g50_4 : Form := ⟨1069355164646413667585755954,2350151793330839115628806144⟩
private theorem g50_4_ticket (n : ℕ) : Ticket (value g50_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g50_5 : Form := ⟨2406049120454430752707315762,5287841534994388010164813824⟩
private theorem g50_5_ticket (n : ℕ) : Ticket (value g50_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g50_6 : Form := ⟨36541871016901667059823529778,80309093312727267904378109952⟩
private theorem g50_6_ticket (n : ℕ) : Ticket (value g50_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g50_7 : Form := ⟨81112569525772414517861192242,178263365657094759585473888256⟩
private theorem g50_7_ticket (n : ℕ) : Ticket (value g50_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g50_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:931:11. -/
theorem pay50 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer50 n)) : Q P (buyer50 n) := by
  apply transfer inv low (by constructor <;> unfold buyer50 <;> omega) (by unfold buyer50; omega)
  intro budget
  have paid0 : Q P (value g50_0 n) :=
    cheap (x:=buyer50 n) low (g50_0_ticket n)
      (by unfold buyer50 g50_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g50_0 ⟨49787320746775675777,109418989131512359209⟩ ⟨1344257660162943245981,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g50_1 n) :=
    cheap (x:=buyer50 n) low (g50_1_ticket n)
      (by unfold buyer50 g50_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g50_1 ⟨448085886720981081994,984770902183611232881⟩ ⟨49787320746775675777,109418989131512359209⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g50_2 n) :=
    cheap (x:=buyer50 n) low (g50_2_ticket n)
      (by unfold buyer50 g50_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g50_2 ⟨448085886720981081994,984770902183611232881⟩ ⟨5531924527419519530,12157665459056928801⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g50_3 n) :=
    cheap (x:=buyer50 n) low (g50_3_ticket n)
      (by unfold buyer50 g50_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g50_3 ⟨448085886720981081827,984770902183611232881⟩ ⟨5531924527419519530,12157665459056928801⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g50_4 n) :=
    cheap (x:=buyer50 n) low (g50_4_ticket n)
      (by unfold buyer50 g50_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g50_4 ⟨68295364536043451,150094635296999121⟩ ⟨448085886720981081827,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g50_5 n) :=
    cheap (x:=buyer50 n) low (g50_5_ticket n)
      (by unfold buyer50 g50_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g50_5 ⟨68295364536043451,150094635296999121⟩ ⟨16595773582258558592,36472996377170786403⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g50_6 n) :=
    cheap (x:=buyer50 n) low (g50_6_ticket n)
      (by unfold buyer50 g50_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g50_6 ⟨979963834258785626297414,2153693963075557766310747⟩ ⟨16595773582258558592,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g50_7 n) :=
    cheap (x:=buyer50 n) low (g50_7_ticket n)
      (by unfold buyer50 g50_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g50_7 ⟨12098318941466489213822,26588814358957503287787⟩ ⟨979963834258785626297414,2153693963075557766310747⟩
    94 94 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b50 ⟨12098318941466489213822,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b50) ⟨1344257660162943245981,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b50 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer51 (n : ℕ) : ℕ := 154827495474171345298+299174686196175470592*n
private def b51 : Form := ⟨154827495474171345298,299174686196175470592⟩
private def g51_0 : Form := ⟨7297437910377546676094855986,14100910759985034693772836864⟩
private theorem g51_0_ticket (n : ℕ) : Ticket (value g51_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g51_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g51_1 : Form := ⟨41561189348947121303847161650,80309093312727267904378109952⟩
private theorem g51_1_ticket (n : ℕ) : Ticket (value g51_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g51_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g51_2 : Form := ⟨92254029879340836991953310258,178263365657094759585473888256⟩
private theorem g51_2_ticket (n : ℕ) : Ticket (value g51_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g51_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1059:11. -/
theorem pay51 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer51 n)) : Q P (buyer51 n) := by
  apply transfer inv low (by constructor <;> unfold buyer51 <;> omega) (by unfold buyer51; omega)
  intro budget
  have paid0 : Q P (value g51_0 n) :=
    cheap (x:=buyer51 n) low (g51_0_ticket n)
      (by unfold buyer51 g51_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g51_0 ⟨169878022702485594680,328256967394537077627⟩ ⟨13760119838901333169313,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g51_1 n) :=
    cheap (x:=buyer51 n) low (g51_1_ticket n)
      (by unfold buyer51 g51_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g51_1 ⟨3343709120853023960075504,6461081889226673298932241⟩ ⟨169878022702485594680,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g51_2 n) :=
    cheap (x:=buyer51 n) low (g51_2_ticket n)
      (by unfold buyer51 g51_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g51_2 ⟨41280359516703999507925,79766443076872509863361⟩ ⟨3343709120853023960075504,6461081889226673298932241⟩
    94 94 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b51 ⟨41280359516703999507925,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b51) ⟨13760119838901333169313,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b51 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer52 (n : ℕ) : ℕ := 182875122305062795666+299174686196175470592*n
private def b52 : Form := ⟨182875122305062795666,299174686196175470592⟩
private def g52_0 : Form := ⟨179570797794294659971584562,293768974166354889453600768⟩
private theorem g52_0_ticket (n : ℕ) : Ticket (value g52_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g52_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g52_1 : Form := ⟨45970124235339432952777017394,75204857386586851700121796608⟩
private theorem g52_1_ticket (n : ℕ) : Ticket (value g52_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g52_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g52_2 : Form := ⟨12272541711753825667521519922,20077273328181816976094527488⟩
private theorem g52_2_ticket (n : ℕ) : Ticket (value g52_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g52_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g52_3 : Form := ⟨9696823080891911638535522098,15863524604983164030494441472⟩
private theorem g52_3_ticket (n : ℕ) : Ticket (value g52_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g52_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g52_4 : Form := ⟨163449330614540206055984613682,267395048485642139378210832384⟩
private theorem g52_4_ticket (n : ℕ) : Ticket (value g52_4 n) := by
  let r := Row314JointInterior.b41472_10468[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g52_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g52_5 : Form := ⟨2553895790852190719624759602,4178047632588158427784544256⟩
private theorem g52_5_ticket (n : ℕ) : Ticket (value g52_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g52_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1251:11. -/
theorem pay52 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer52 n)) : Q P (buyer52 n) := by
  apply transfer inv low (by constructor <;> unfold buyer52 <;> omega) (by unfold buyer52; omega)
  intro budget
  have paid0 : Q P (value g52_0 n) :=
    cheap (x:=buyer52 n) low (g52_0_ticket n)
      (by unfold buyer52 g52_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g52_0 ⟨601956340187170337126,984770902183611232881⟩ ⟨1805869020561511011394,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g52_1 n) :=
    cheap (x:=buyer52 n) low (g52_1_ticket n)
      (by unfold buyer52 g52_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g52_1 ⟨601956340187170337126,984770902183611232881⟩ ⟨66884037798574481906,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g52_2 n) :=
    cheap (x:=buyer52 n) low (g52_2_ticket n)
      (by unfold buyer52 g52_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g52_2 ⟨146275390665482391920996,239299329230617529590083⟩ ⟨66884037798574481906,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g52_3 n) :=
    cheap (x:=buyer52 n) low (g52_3_ticket n)
      (by unfold buyer52 g52_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g52_3 ⟨5417607061684533034133,8862938119652501095929⟩ ⟨146275390665482391920996,239299329230617529590083⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g52_4 n) :=
    cheap (x:=buyer52 n) low (g52_4_ticket n)
      (by unfold buyer52 g52_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g52_4 ⟨5417607061684533034133,8862938119652501095929⟩ ⟨48758463555160797307205,79766443076872509863361⟩
    93 93 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g52_5 n) :=
    cheap (x:=buyer52 n) low (g52_5_ticket n)
      (by unfold buyer52 g52_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g52_5 ⟨16252821185053599102539,26588814358957503287787⟩ ⟨48758463555160797307205,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b52 ⟨16252821185053599102539,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b52) ⟨1805869020561511011394,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b52 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer53 (n : ℕ) : ℕ := 192224331248693279122+299174686196175470592*n
private def b53 : Form := ⟨192224331248693279122,299174686196175470592⟩
private def g53_0 : Form := ⟨188751078236993250267009586,293768974166354889453600768⟩
private theorem g53_0_ticket (n : ℕ) : Ticket (value g53_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g53_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g53_1 : Form := ⟨48320276028670272068405823538,75204857386586851700121796608⟩
private theorem g53_1_ticket (n : ℕ) : Ticket (value g53_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g53_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g53_2 : Form := ⟨12899956503259507448024473906,20077273328181816976094527488⟩
private theorem g53_2_ticket (n : ℕ) : Ticket (value g53_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g53_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g53_3 : Form := ⟨10192558224797635514488473394,15863524604983164030494441472⟩
private theorem g53_3_ticket (n : ℕ) : Ticket (value g53_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g53_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g53_4 : Form := ⟨77399739019557044688138483250,120463639969090901856567164928⟩
private theorem g53_4_ticket (n : ℕ) : Ticket (value g53_4 n) := by
  let r := Row314JointInterior.b41472_23218[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g53_4) (r:=r) .b41472_23218Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g53_5 : Form := ⟨955552333574778329479679794,1487205431717171627858853888⟩
private theorem g53_5_ticket (n : ℕ) : Ticket (value g53_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g53_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨8437830726965960126,13132496513412366336⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g53_6 : Form := ⟨51599826013038029791894425394,80309093312727267904378109952⟩
private theorem g53_6_ticket (n : ℕ) : Ticket (value g53_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g53_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g53_7 : Form := ⟨114536950586477681940137546290,178263365657094759585473888256⟩
private theorem g53_7_ticket (n : ℕ) : Ticket (value g53_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g53_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1315:11. -/
theorem pay53 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer53 n)) : Q P (buyer53 n) := by
  apply transfer inv low (by constructor <;> unfold buyer53 <;> omega) (by unfold buyer53; omega)
  intro budget
  have paid0 : Q P (value g53_0 n) :=
    cheap (x:=buyer53 n) low (g53_0_ticket n)
      (by unfold buyer53 g53_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g53_0 ⟨210910143626802729386,328256967394537077627⟩ ⟨17083721633771021080286,26588814358957503287787⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g53_1 n) :=
    cheap (x:=buyer53 n) low (g53_1_ticket n)
      (by unfold buyer53 g53_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g53_1 ⟨210910143626802729386,328256967394537077627⟩ ⟨70303381208934243131,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g53_2 n) :=
    cheap (x:=buyer53 n) low (g53_2_ticket n)
      (by unfold buyer53 g53_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g53_2 ⟨153753494703939189720686,239299329230617529590083⟩ ⟨70303381208934243131,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g53_3 n) :=
    cheap (x:=buyer53 n) low (g53_3_ticket n)
      (by unfold buyer53 g53_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g53_3 ⟨632730430880408188154,984770902183611232881⟩ ⟨153753494703939189720686,239299329230617529590083⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g53_4 n) :=
    cheap (x:=buyer53 n) low (g53_4_ticket n)
      (by unfold buyer53 g53_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g53_4 ⟨5694573877923673693358,8862938119652501095929⟩ ⟨632730430880408188154,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g53_5 n) :=
    cheap (x:=buyer53 n) low (g53_5_ticket n)
      (by unfold buyer53 g53_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g53_5 ⟨632730430880408188151,984770902183611232881⟩ ⟨5694573877923673693358,8862938119652501095929⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g53_6 n) :=
    cheap (x:=buyer53 n) low (g53_6_ticket n)
      (by unfold buyer53 g53_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g53_6 ⟨461260484111817569160226,717897987691852588770249⟩ ⟨632730430880408188151,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g53_7 n) :=
    cheap (x:=buyer53 n) low (g53_7_ticket n)
      (by unfold buyer53 g53_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g53_7 ⟨51251164901313063240845,79766443076872509863361⟩ ⟨461260484111817569160226,717897987691852588770249⟩
    94 94 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b53 ⟨51251164901313063240845,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b53) ⟨17083721633771021080286,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b53 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer54 (n : ℕ) : ℕ := 216473841946234845586+299174686196175470592*n
private def b54 : Form := ⟨216473841946234845586,299174686196175470592⟩
private def g54_0 : Form := ⟨61217980022949903028521049906,84605464559910208162637021184⟩
private theorem g54_0_ticket (n : ℕ) : Ticket (value g54_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g54_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g54_1 : Form := ⟨64493015991255864918943556914,89131682828547379792736944128⟩
private theorem g54_1_ticket (n : ℕ) : Ticket (value g54_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g54_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g54_2 : Form := ⟨122435960045899806057071190322,169210929119820416325274042368⟩
private theorem g54_2_ticket (n : ℕ) : Ticket (value g54_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g54_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g54_3 : Form := ⟨217663928970488544101319610930,300819429546347406800487186432⟩
private theorem g54_3_ticket (n : ℕ) : Ticket (value g54_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g54_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1481:11. -/
theorem pay54 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer54 n)) : Q P (buyer54 n) := by
  apply transfer inv low (by constructor <;> unfold buyer54 <;> omega) (by unfold buyer54; omega)
  intro budget
  have paid0 : Q P (value g54_0 n) :=
    cheap (x:=buyer54 n) low (g54_0_ticket n)
      (by unfold buyer54 g54_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g54_0 ⟨712550728615993864262,984770902183611232881⟩ ⟨2137652185847981592788,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g54_1 n) :=
    cheap (x:=buyer54 n) low (g54_1_ticket n)
      (by unfold buyer54 g54_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g54_1 ⟨26390767726518291269,36472996377170786403⟩ ⟨712550728615993864262,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g54_2 n) :=
    cheap (x:=buyer54 n) low (g54_2_ticket n)
      (by unfold buyer54 g54_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g54_2 ⟨26390767726518291269,36472996377170786403⟩ ⟨2137652185847981592782,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g54_3 n) :=
    cheap (x:=buyer54 n) low (g54_3_ticket n)
      (by unfold buyer54 g54_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g54_3 ⟨57716609017895503005161,79766443076872509863361⟩ ⟨2137652185847981592782,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b54 ⟨57716609017895503005161,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b54) ⟨2137652185847981592788,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b54 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer55 (n : ℕ) : ℕ := 229621167023215212946+299174686196175470592*n
private def b55 : Form := ⟨229621167023215212946,299174686196175470592⟩
private def g55_0 : Form := ⟨64935993602242832098168184626,84605464559910208162637021184⟩
private theorem g55_0_ticket (n : ℕ) : Ticket (value g55_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g55_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g55_1 : Form := ⟨68409935646807263444991567154,89131682828547379792736944128⟩
private theorem g55_1_ticket (n : ℕ) : Ticket (value g55_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g55_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g55_2 : Form := ⟨722325734497604745447715378,941122187258522670754430976⟩
private theorem g55_2_ticket (n : ℕ) : Ticket (value g55_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g55_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g55_3 : Form := ⟨142681626567428097866215474,185900678964646453482356736⟩
private theorem g55_3_ticket (n : ℕ) : Ticket (value g55_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g55_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g55_4 : Form := ⟨129871987204485664194656244274,169210929119820416325274042368⟩
private theorem g55_4_ticket (n : ℕ) : Ticket (value g55_4 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g55_4) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g55_5 : Form := ⟨61638462677128938279941689138,80309093312727267904378109952⟩
private theorem g55_5_ticket (n : ℕ) : Ticket (value g55_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g55_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g55_6 : Form := ⟨136819871293614526888321782322,178263365657094759585473888256⟩
private theorem g55_6_ticket (n : ℕ) : Ticket (value g55_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g55_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1571:11. -/
theorem pay55 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer55 n)) : Q P (buyer55 n) := by
  apply transfer inv low (by constructor <;> unfold buyer55 <;> omega) (by unfold buyer55; omega)
  intro budget
  have paid0 : Q P (value g55_0 n) :=
    cheap (x:=buyer55 n) low (g55_0_ticket n)
      (by unfold buyer55 g55_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g55_0 ⟨755826793653359592269,984770902183611232881⟩ ⟨6802441142880236330420,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g55_1 n) :=
    cheap (x:=buyer55 n) low (g55_1_ticket n)
      (by unfold buyer55 g55_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g55_1 ⟨2267480380960078776809,2954312706550833698643⟩ ⟨755826793653359592269,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g55_2 n) :=
    cheap (x:=buyer55 n) low (g55_2_ticket n)
      (by unfold buyer55 g55_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g55_2 ⟨183665910857766380913662,239299329230617529590083⟩ ⟨2267480380960078776809,2954312706550833698643⟩
    69 69 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g55_3 n) :=
    cheap (x:=buyer55 n) low (g55_3_ticket n)
      (by unfold buyer55 g55_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g55_3 ⟨251942264551119864086,328256967394537077627⟩ ⟨183665910857766380913662,239299329230617529590083⟩
    73 73 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g55_4 n) :=
    cheap (x:=buyer55 n) low (g55_4_ticket n)
      (by unfold buyer55 g55_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g55_4 ⟨2267480380960078776782,2954312706550833698643⟩ ⟨251942264551119864086,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g55_5 n) :=
    cheap (x:=buyer55 n) low (g55_5_ticket n)
      (by unfold buyer55 g55_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g55_5 ⟨550997732573299142756507,717897987691852588770249⟩ ⟨2267480380960078776782,2954312706550833698643⟩
    77 77 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g55_6 n) :=
    cheap (x:=buyer55 n) low (g55_6_ticket n)
      (by unfold buyer55 g55_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g55_6 ⟨20407323428640708991255,26588814358957503287787⟩ ⟨550997732573299142756507,717897987691852588770249⟩
    94 94 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b55 ⟨20407323428640708991255,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b55) ⟨6802441142880236330420,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b55 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths6
