import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths1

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


abbrev buyer8 (n : ℕ) : ℕ := 2610687360687536530+9349208943630483456*n
private def b8 : Form := ⟨2610687360687536530,9349208943630483456⟩
private def g8_0 : Form := ⟨2563515508512465837920818,9180280442698590295425024⟩
private theorem g8_0_ticket (n : ℕ) : Ticket (value g8_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_1 : Form := ⟨656259970179191254559098930,2350151793330839115628806144⟩
private theorem g8_1_ticket (n : ℕ) : Ticket (value g8_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_2 : Form := ⟨164064992544797813642612530,587537948332709778907201536⟩
private theorem g8_2_ticket (n : ℕ) : Ticket (value g8_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_3 : Form := ⟨1476584932903180322841858610,5287841534994388010164813824⟩
private theorem g8_3_ticket (n : ℕ) : Ticket (value g8_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_4 : Form := ⟨700801052139595348592283442,2509659166022727122011815936⟩
private theorem g8_4_ticket (n : ℕ) : Ticket (value g8_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_5 : Form := ⟨1555579188572897788797162034,5570730176784211237046059008⟩
private theorem g8_5_ticket (n : ℕ) : Ticket (value g8_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:17:6. -/
theorem pay8 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer8 n)) : Q P (buyer8 n) := by
  apply transfer inv low (by constructor <;> unfold buyer8 <;> omega) (by unfold buyer8; omega)
  intro budget
  have paid0 : Q P (value g8_0 n) :=
    cheap (x:=buyer8 n) low (g8_0_ticket n)
      (by unfold buyer8 g8_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g8_0 ⟨377213893363095616,1350851717672992089⟩ ⟨30554325362410744913,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g8_1 n) :=
    cheap (x:=buyer8 n) low (g8_1_ticket n)
      (by unfold buyer8 g8_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g8_1 ⟨377213893363095616,1350851717672992089⟩ ⟨377213893363095617,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g8_2 n) :=
    cheap (x:=buyer8 n) low (g8_2_ticket n)
      (by unfold buyer8 g8_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g8_2 ⟨10184775120803581625,36472996377170786403⟩ ⟨377213893363095617,1350851717672992089⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g8_3 n) :=
    cheap (x:=buyer8 n) low (g8_3_ticket n)
      (by unfold buyer8 g8_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g8_3 ⟨3394925040267860542,12157665459056928801⟩ ⟨10184775120803581625,36472996377170786403⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g8_4 n) :=
    cheap (x:=buyer8 n) low (g8_4_ticket n)
      (by unfold buyer8 g8_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g8_4 ⟨7424701063065811004836,26588814358957503287787⟩ ⟨3394925040267860542,12157665459056928801⟩
    72 72 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g8_5 n) :=
    cheap (x:=buyer8 n) low (g8_5_ticket n)
      (by unfold buyer8 g8_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g8_5 ⟨274988928261696704207,984770902183611232881⟩ ⟨7424701063065811004836,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b8 ⟨274988928261696704207,984770902183611232881⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b8) ⟨30554325362410744913,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b8 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer9 (n : ℕ) : ℕ := 6116640714548967826+9349208943630483456*n
private def b9 : Form := ⟨6116640714548967826,9349208943630483456⟩
private def g9_0 : Form := ⟨1729762754263037914166894386,2643920767497194005082406912⟩
private theorem g9_0_ticket (n : ℕ) : Ticket (value g9_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_1 : Form := ⟨1822301502433488502175393074,2785365088392105618523029504⟩
private theorem g9_1_ticket (n : ℕ) : Ticket (value g9_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_2 : Form := ⟨4100178380475349129791458098,6267071448882237641676816384⟩
private theorem g9_2_ticket (n : ℕ) : Ticket (value g9_2 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_3 : Form := ⟨3644603004866977004254605874,5570730176784211237046059008⟩
private theorem g9_3_ticket (n : ℕ) : Ticket (value g9_3 n) := by
  let r := Row314JointInterior.b124416_37554[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_3) (r:=r) .b124416_37554Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_4 : Form := ⟨6150267570713023694727057970,9400607173323356462515224576⟩
private theorem g9_4_ticket (n : ℕ) : Ticket (value g9_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:41:6. -/
theorem pay9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer9 n)) : Q P (buyer9 n) := by
  apply transfer inv low (by constructor <;> unfold buyer9 <;> omega) (by unfold buyer9; omega)
  intro budget
  have paid0 : Q P (value g9_0 n) :=
    cheap (x:=buyer9 n) low (g9_0_ticket n)
      (by unfold buyer9 g9_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g9_0 ⟨214759338860183638841,328256967394537077627⟩ ⟨71586446286727879616,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g9_1 n) :=
    cheap (x:=buyer9 n) low (g9_1_ticket n)
      (by unfold buyer9 g9_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g9_1 ⟨23862148762242626540,36472996377170786403⟩ ⟨214759338860183638841,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g9_2 n) :=
    cheap (x:=buyer9 n) low (g9_2_ticket n)
      (by unfold buyer9 g9_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g9_2 ⟨23862148762242626540,36472996377170786403⟩ ⟨1932834049741652749472,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g9_3 n) :=
    cheap (x:=buyer9 n) low (g9_3_ticket n)
      (by unfold buyer9 g9_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g9_3 ⟨23862148762242626537,36472996377170786403⟩ ⟨1932834049741652749472,2954312706550833698643⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g9_4 n) :=
    cheap (x:=buyer9 n) low (g9_4_ticket n)
      (by unfold buyer9 g9_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g9_4 ⟨644278016580550916537,984770902183611232881⟩ ⟨23862148762242626537,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b9 ⟨644278016580550916537,984770902183611232881⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b9) ⟨71586446286727879616,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b9 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer10 (n : ℕ) : ℕ := 7285291832502778258+9349208943630483456*n
private def b10 : Form := ⟨7285291832502778258,9349208943630483456⟩
private def g10_0 : Form := ⟨7153655729861760985633330,9180280442698590295425024⟩
private theorem g10_0_ticket (n : ℕ) : Ticket (value g10_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_1 : Form := ⟨1627854103861876277464153906,2089023816294079213892272128⟩
private theorem g10_1_ticket (n : ℕ) : Ticket (value g10_1 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_1) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_2 : Form := ⟨686750950066729054555189810,881306922499064668360802304⟩
private theorem g10_2_ticket (n : ℕ) : Ticket (value g10_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_3 : Form := ⟨3255708207723752554910599474,4178047632588158427784544256⟩
private theorem g10_3_ticket (n : ℕ) : Ticket (value g10_3 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_3) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_4 : Form := ⟨4120505700400374327924265522,5287841534994388010164813824⟩
private theorem g10_4_ticket (n : ℕ) : Ticket (value g10_4 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_4) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_5 : Form := ⟨1955630635150958909598191410,2509659166022727122011815936⟩
private theorem g10_5_ticket (n : ℕ) : Ticket (value g10_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_6 : Form := ⟨4340944276965003407320191538,5570730176784211237046059008⟩
private theorem g10_6_ticket (n : ℕ) : Ticket (value g10_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:49:6. -/
theorem pay10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer10 n)) : Q P (buyer10 n) := by
  apply transfer inv low (by constructor <;> unfold buyer10 <;> omega) (by unfold buyer10; omega)
  intro budget
  have paid0 : Q P (value g10_0 n) :=
    cheap (x:=buyer10 n) low (g10_0_ticket n)
      (by unfold buyer10 g10_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g10_0 ⟨3157919256598774982,4052555153018976267⟩ ⟨28421273309388974839,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g10_1 n) :=
    cheap (x:=buyer10 n) low (g10_1_ticket n)
      (by unfold buyer10 g10_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g10_1 ⟨3157919256598774982,4052555153018976267⟩ ⟨1678247767646109574257359,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g10_2 n) :=
    cheap (x:=buyer10 n) low (g10_2_ticket n)
      (by unfold buyer10 g10_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g10_2 ⟨1678247767646109574257359,2153693963075557766310747⟩ ⟨9473757769796324941,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g10_3 n) :=
    cheap (x:=buyer10 n) low (g10_3_ticket n)
      (by unfold buyer10 g10_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g10_3 ⟨9473757769796324942,12157665459056928801⟩ ⟨9473757769796324941,12157665459056928801⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g10_4 n) :=
    cheap (x:=buyer10 n) low (g10_4_ticket n)
      (by unfold buyer10 g10_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g10_4 ⟨28421273309388974828,36472996377170786403⟩ ⟨9473757769796324942,12157665459056928801⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g10_5 n) :=
    cheap (x:=buyer10 n) low (g10_5_ticket n)
      (by unfold buyer10 g10_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g10_5 ⟨62157324727633687946189,79766443076872509863361⟩ ⟨28421273309388974828,36472996377170786403⟩
    72 72 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g10_6 n) :=
    cheap (x:=buyer10 n) low (g10_6_ticket n)
      (by unfold buyer10 g10_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g10_6 ⟨255791459784500773549,328256967394537077627⟩ ⟨62157324727633687946189,79766443076872509863361⟩
    89 89 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b10 ⟨255791459784500773549,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b10) ⟨28421273309388974839,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b10 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer11 (n : ℕ) : ℕ := 8453942950456588690+9349208943630483456*n
private def b11 : Form := ⟨8453942950456588690,9349208943630483456⟩
private def g11_0 : Form := ⟨8301190785199084772561458,9180280442698590295425024⟩
private theorem g11_0_ticket (n : ℕ) : Ticket (value g11_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_1 : Form := ⟨314830346816439363228350770,348170636049013202315378688⟩
private theorem g11_1_ticket (n : ℕ) : Ticket (value g11_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g11_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨8340155994003067101,9223372036854775808⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g11_2 : Form := ⟨472245520224659044843284274,522255954073519803473068032⟩
private theorem g11_2_ticket (n : ℕ) : Ticket (value g11_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_3 : Form := ⟨1195371473068668207259563058,1321960383748597002541203456⟩
private theorem g11_3_ticket (n : ℕ) : Ticket (value g11_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_4 : Form := ⟨236122760112329522421642034,261127977036759901736534016⟩
private theorem g11_4_ticket (n : ℕ) : Ticket (value g11_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:57:6. -/
theorem pay11 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer11 n)) : Q P (buyer11 n) := by
  apply transfer inv low (by constructor <;> unfold buyer11 <;> omega) (by unfold buyer11; omega)
  intro budget
  have paid0 : Q P (value g11_0 n) :=
    cheap (x:=buyer11 n) low (g11_0_ticket n)
      (by unfold buyer11 g11_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g11_0 ⟨3664488650726147015,4052555153018976267⟩ ⟨98941193569605969418,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g11_1 n) :=
    cheap (x:=buyer11 n) low (g11_1_ticket n)
      (by unfold buyer11 g11_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g11_1 ⟨3664488650726147015,4052555153018976267⟩ ⟨296823580708817908129,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g11_2 n) :=
    cheap (x:=buyer11 n) low (g11_2_ticket n)
      (by unfold buyer11 g11_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g11_2 ⟨296823580708817908129,328256967394537077627⟩ ⟨649153171010184765074666,717897987691852588770249⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g11_3 n) :=
    cheap (x:=buyer11 n) low (g11_3_ticket n)
      (by unfold buyer11 g11_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g11_3 ⟨649153171010184765074666,717897987691852588770249⟩ ⟨5842378539091662885671942,6461081889226673298932241⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g11_4 n) :=
    cheap (x:=buyer11 n) low (g11_4_ticket n)
      (by unfold buyer11 g11_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g11_4 ⟨2671412226379361174272,2954312706550833698643⟩ ⟨5842378539091662885671942,6461081889226673298932241⟩
    83 83 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b11 ⟨2671412226379361174272,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b11) ⟨98941193569605969418,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b11 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer12 (n : ℕ) : ℕ := 857710683756820882+18698417887260966912*n
private def b12 : Form := ⟨857710683756820882,18698417887260966912⟩
private def g12_0 : Form := ⟨842212925506480157528626,18360560885397180590850048⟩
private theorem g12_0_ticket (n : ℕ) : Ticket (value g12_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_1 : Form := ⟨215606508929658920378697778,4700303586661678231257612288⟩
private theorem g12_1_ticket (n : ℕ) : Ticket (value g12_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_2 : Form := ⟨272876987864099571828465970,5948821726868686511435415552⟩
private theorem g12_2_ticket (n : ℕ) : Ticket (value g12_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_3 : Form := ⟨1598888600766208428724018,34856377305871210027941888⟩
private theorem g12_3_ticket (n : ℕ) : Ticket (value g12_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_4 : Form := ⟨11978139384981051167344690,261127977036759901736534016⟩
private theorem g12_4_ticket (n : ℕ) : Ticket (value g12_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5:7. -/
theorem pay12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer12 n)) : Q P (buyer12 n) := by
  apply transfer inv low (by constructor <;> unfold buyer12 <;> omega) (by unfold buyer12; omega)
  intro budget
  have paid0 : Q P (value g12_0 n) :=
    cheap (x:=buyer12 n) low (g12_0_ticket n)
      (by unfold buyer12 g12_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g12_0 ⟨1673044150042029590,36472996377170786403⟩ ⟨15057397350378266341,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g12_1 n) :=
    cheap (x:=buyer12 n) low (g12_1_ticket n)
      (by unfold buyer12 g12_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g12_1 ⟨1673044150042029590,36472996377170786403⟩ ⟨1673044150042029599,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g12_2 n) :=
    cheap (x:=buyer12 n) low (g12_2_ticket n)
      (by unfold buyer12 g12_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g12_2 ⟨5019132450126088774,109418989131512359209⟩ ⟨1673044150042029599,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g12_3 n) :=
    cheap (x:=buyer12 n) low (g12_3_ticket n)
      (by unfold buyer12 g12_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g12_3 ⟨5019132450126088775,109418989131512359209⟩ ⟨5019132450126088774,109418989131512359209⟩
    69 69 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g12_4 n) :=
    cheap (x:=buyer12 n) low (g12_4_ticket n)
      (by unfold buyer12 g12_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g12_4 ⟨5019132450126088775,109418989131512359209⟩ ⟨45172192051134799021,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b12 ⟨45172192051134799021,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b12) ⟨15057397350378266341,328256967394537077627⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b12 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer13 (n : ℕ) : ℕ := 1442036242733726098+18698417887260966912*n
private def b13 : Form := ⟨1442036242733726098,18698417887260966912⟩
private def g13_0 : Form := ⟨1415980453175142050992690,18360560885397180590850048⟩
private theorem g13_0_ticket (n : ℕ) : Ticket (value g13_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_1 : Form := ⟨53702369779679461491816754,696341272098026404630757376⟩
private theorem g13_1_ticket (n : ℕ) : Ticket (value g13_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g13_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨1422626966361985245,18446744073709551616⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g13_2 : Form := ⟨80553554669519192238483250,1044511908147039606946136064⟩
private theorem g13_2_ticket (n : ℕ) : Ticket (value g13_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_3 : Form := ⟨203901185257220455353660466,2643920767497194005082406912⟩
private theorem g13_3_ticket (n : ℕ) : Ticket (value g13_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_4 : Form := ⟨40276777334759596119241522,522255954073519803473068032⟩
private theorem g13_4_ticket (n : ℕ) : Ticket (value g13_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:9:7. -/
theorem pay13 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer13 n)) : Q P (buyer13 n) := by
  apply transfer inv low (by constructor <;> unfold buyer13 <;> omega) (by unfold buyer13; omega)
  intro budget
  have paid0 : Q P (value g13_0 n) :=
    cheap (x:=buyer13 n) low (g13_0_ticket n)
      (by unfold buyer13 g13_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g13_0 ⟨937608428942872222,12157665459056928801⟩ ⟨8438475860485850006,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g13_1 n) :=
    cheap (x:=buyer13 n) low (g13_1_ticket n)
      (by unfold buyer13 g13_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g13_1 ⟨937608428942872222,12157665459056928801⟩ ⟨75946282744372649864,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g13_2 n) :=
    cheap (x:=buyer13 n) low (g13_2_ticket n)
      (by unfold buyer13 g13_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g13_2 ⟨75946282744372649864,984770902183611232881⟩ ⟨6151648902294184638721,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g13_3 n) :=
    cheap (x:=buyer13 n) low (g13_3_ticket n)
      (by unfold buyer13 g13_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g13_3 ⟨6151648902294184638721,79766443076872509863361⟩ ⟨1494850683257486867209142,19383245667680019896796723⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g13_4 n) :=
    cheap (x:=buyer13 n) low (g13_4_ticket n)
      (by unfold buyer13 g13_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g13_4 ⟨227838848233117950145,2954312706550833698643⟩ ⟨1494850683257486867209142,19383245667680019896796723⟩
    84 84 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b13 ⟨227838848233117950145,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b13) ⟨8438475860485850006,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b13 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer14 (n : ℕ) : ℕ := 3195012919664441746+18698417887260966912*n
private def b14 : Form := ⟨3195012919664441746,18698417887260966912⟩
private def g14_0 : Form := ⟨903537514420164787578642226,5287841534994388010164813824⟩
private theorem g14_0_ticket (n : ℕ) : Ticket (value g14_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_1 : Form := ⟨951874912310955496386946354,5570730176784211237046059008⟩
private theorem g14_1_ticket (n : ℕ) : Ticket (value g14_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_2 : Form := ⟨10050641601750185062281778,58820136703657666922151936⟩
private theorem g14_2_ticket (n : ℕ) : Ticket (value g14_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_3 : Form := ⟨1985311921333369888845874,11618792435290403342647296⟩
private theorem g14_3_ticket (n : ℕ) : Ticket (value g14_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_4 : Form := ⟨857654750016015793718021938,5019318332045454244023631872⟩
private theorem g14_4_ticket (n : ℕ) : Ticket (value g14_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_5 : Form := ⟨1903749824621910991112540722,11141460353568422474092118016⟩
private theorem g14_5_ticket (n : ℕ) : Ticket (value g14_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:21:7. -/
theorem pay14 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer14 n)) : Q P (buyer14 n) := by
  apply transfer inv low (by constructor <;> unfold buyer14 <;> omega) (by unfold buyer14; omega)
  intro budget
  have paid0 : Q P (value g14_0 n) :=
    cheap (x:=buyer14 n) low (g14_0_ticket n)
      (by unfold buyer14 g14_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g14_0 ⟨56089518274695401041,328256967394537077627⟩ ⟨56089518274695401045,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g14_1 n) :=
    cheap (x:=buyer14 n) low (g14_1_ticket n)
      (by unfold buyer14 g14_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g14_1 ⟨6232168697188377896,36472996377170786403⟩ ⟨56089518274695401041,328256967394537077627⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g14_2 n) :=
    cheap (x:=buyer14 n) low (g14_2_ticket n)
      (by unfold buyer14 g14_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g14_2 ⟨13629752940750982412888,79766443076872509863361⟩ ⟨6232168697188377896,36472996377170786403⟩
    65 65 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g14_3 n) :=
    cheap (x:=buyer14 n) low (g14_3_ticket n)
      (by unfold buyer14 g14_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g14_3 ⟨692463188576486432,4052555153018976267⟩ ⟨13629752940750982412888,79766443076872509863361⟩
    69 69 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g14_4 n) :=
    cheap (x:=buyer14 n) low (g14_4_ticket n)
      (by unfold buyer14 g14_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g14_4 ⟨13629752940750982440484,79766443076872509863361⟩ ⟨692463188576486432,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g14_5 n) :=
    cheap (x:=buyer14 n) low (g14_5_ticket n)
      (by unfold buyer14 g14_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g14_5 ⟨168268554824086203131,984770902183611232881⟩ ⟨13629752940750982440484,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b14 ⟨168268554824086203131,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b14) ⟨56089518274695401045,328256967394537077627⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b14 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer15 (n : ℕ) : ℕ := 3779338478641346962+18698417887260966912*n
private def b15 : Form := ⟨3779338478641346962,18698417887260966912⟩
private def g15_0 : Form := ⟨1068782562388739412896292658,5287841534994388010164813824⟩
private theorem g15_0_ticket (n : ℕ) : Ticket (value g15_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_1 : Form := ⟨1125960230335462097544635698,5570730176784211237046059008⟩
private theorem g15_1_ticket (n : ℕ) : Ticket (value g15_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_2 : Form := ⟨2533410518254789719372254002,12534142897764475283353632768⟩
private theorem g15_2_ticket (n : ℕ) : Ticket (value g15_2 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_3 : Form := ⟨2251920460670924194993091122,11141460353568422474092118016⟩
private theorem g15_3_ticket (n : ℕ) : Ticket (value g15_3 n) := by
  let r := Row314JointInterior.b124416_37554[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_3) (r:=r) .b124416_37554Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_4 : Form := ⟨3800115777382184579098251826,18801214346646712925030449152⟩
private theorem g15_4_ticket (n : ℕ) : Ticket (value g15_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:25:7. -/
theorem pay15 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer15 n)) : Q P (buyer15 n) := by
  apply transfer inv low (by constructor <;> unfold buyer15 <;> omega) (by unfold buyer15; omega)
  intro budget
  have paid0 : Q P (value g15_0 n) :=
    cheap (x:=buyer15 n) low (g15_0_ticket n)
      (by unfold buyer15 g15_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g15_0 ⟨22115849501924894906,109418989131512359209⟩ ⟨199042645517324054162,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g15_1 n) :=
    cheap (x:=buyer15 n) low (g15_1_ticket n)
      (by unfold buyer15 g15_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g15_1 ⟨819105537108329441,4052555153018976267⟩ ⟨22115849501924894906,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g15_2 n) :=
    cheap (x:=buyer15 n) low (g15_2_ticket n)
      (by unfold buyer15 g15_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g15_2 ⟨819105537108329441,4052555153018976267⟩ ⟨1791383809655916487217,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g15_3 n) :=
    cheap (x:=buyer15 n) low (g15_3_ticket n)
      (by unfold buyer15 g15_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g15_3 ⟨66347548505774684714,328256967394537077627⟩ ⟨1791383809655916487217,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g15_4 n) :=
    cheap (x:=buyer15 n) low (g15_4_ticket n)
      (by unfold buyer15 g15_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g15_4 ⟨1791383809655916487426,8862938119652501095929⟩ ⟨66347548505774684714,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b15 ⟨1791383809655916487426,8862938119652501095929⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b15) ⟨199042645517324054162,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b15 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths1
