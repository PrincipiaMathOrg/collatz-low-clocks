import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths3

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


abbrev buyer24 (n : ℕ) : ℕ := 1916800759402461586+9349208943630483456*n
private def b24 : Form := ⟨1916800759402461586,9349208943630483456⟩
private def g24_0 : Form := ⟨1882166569405929839432242,9180280442698590295425024⟩
private theorem g24_0_ticket (n : ℕ) : Ticket (value g24_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_1 : Form := ⟨514537285911346070005468978,2509659166022727122011815936⟩
private theorem g24_1_ticket (n : ℕ) : Ticket (value g24_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_2 : Form := ⟨1142126558264694611047649842,5570730176784211237046059008⟩
private theorem g24_2_ticket (n : ℕ) : Ticket (value g24_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:26:7. -/
theorem pay24 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer24 n)) : Q P (buyer24 n) := by
  apply transfer inv low (by constructor <;> unfold buyer24 <;> omega) (by unfold buyer24; omega)
  intro budget
  have paid0 : Q P (value g24_0 n) :=
    cheap (x:=buyer24 n) low (g24_0_ticket n)
      (by unfold buyer24 g24_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g24_0 ⟨2492598306978479108,12157665459056928801⟩ ⟨7477794920935437334,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g24_1 n) :=
    cheap (x:=buyer24 n) low (g24_1_ticket n)
      (by unfold buyer24 g24_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g24_1 ⟨5451312497361933807697,26588814358957503287787⟩ ⟨2492598306978479108,12157665459056928801⟩
    72 72 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g24_2 n) :=
    cheap (x:=buyer24 n) low (g24_2_ticket n)
      (by unfold buyer24 g24_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g24_2 ⟨605701388595770424049,2954312706550833698643⟩ ⟨5451312497361933807697,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b24 ⟨605701388595770424049,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b24) ⟨7477794920935437334,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b24 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer25 (n : ℕ) : ℕ := 2062882149146687890+9349208943630483456*n
private def b25 : Form := ⟨2062882149146687890,9349208943630483456⟩
private def g25_0 : Form := ⟨2025608451323095312798258,9180280442698590295425024⟩
private theorem g25_0_ticket (n : ℕ) : Ticket (value g25_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_1 : Form := ⟨518555763538712400127723570,2350151793330839115628806144⟩
private theorem g25_1_ticket (n : ℕ) : Ticket (value g25_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_2 : Form := ⟨138437677595112795372593458,627414791505681780502953984⟩
private theorem g25_2_ticket (n : ℕ) : Ticket (value g25_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_3 : Form := ⟨109382856371447146961061682,495735143905723875952951296⟩
private theorem g25_3_ticket (n : ℕ) : Ticket (value g25_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_4 : Form := ⟨230469228239427733276882738,1044511908147039606946136064⟩
private theorem g25_4_ticket (n : ℕ) : Ticket (value g25_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_5 : Form := ⟨984445707343024321667926066,4461616295151514883576561664⟩
private theorem g25_5_ticket (n : ℕ) : Ticket (value g25_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_6 : Form := ⟨194458411327017149963022898,881306922499064668360802304⟩
private theorem g25_6_ticket (n : ℕ) : Ticket (value g25_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_7 : Form := ⟨460938456478855466579017522,2089023816294079213892272128⟩
private theorem g25_7_ticket (n : ℕ) : Ticket (value g25_7 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_8 : Form := ⟨14404326764964233343701554,65281994259189975434133504⟩
private theorem g25_8_ticket (n : ℕ) : Ticket (value g25_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_9 : Form := ⟨553750710380451181286903602,2509659166022727122011815936⟩
private theorem g25_9_ticket (n : ℕ) : Ticket (value g25_9 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_9) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_10 : Form := ⟨1229169217276947911626494514,5570730176784211237046059008⟩
private theorem g25_10_ticket (n : ℕ) : Ticket (value g25_10 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_10) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:28:7. -/
theorem pay25 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer25 n)) : Q P (buyer25 n) := by
  apply transfer inv low (by constructor <;> unfold buyer25 <;> omega) (by unfold buyer25; omega)
  intro budget
  have paid0 : Q P (value g25_0 n) :=
    cheap (x:=buyer25 n) low (g25_0_ticket n)
      (by unfold buyer25 g25_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g25_0 ⟨298062425530693736,1350851717672992089⟩ ⟨72429169403958577847,328256967394537077627⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g25_1 n) :=
    cheap (x:=buyer25 n) low (g25_1_ticket n)
      (by unfold buyer25 g25_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g25_1 ⟨298062425530693736,1350851717672992089⟩ ⟨33118047281188193,150094635296999121⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g25_2 n) :=
    cheap (x:=buyer25 n) low (g25_2_ticket n)
      (by unfold buyer25 g25_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g25_2 ⟨217287508211875733287,984770902183611232881⟩ ⟨33118047281188193,150094635296999121⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g25_3 n) :=
    cheap (x:=buyer25 n) low (g25_3_ticket n)
      (by unfold buyer25 g25_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g25_3 ⟨2682561829776243623,12157665459056928801⟩ ⟨217287508211875733287,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g25_4 n) :=
    cheap (x:=buyer25 n) low (g25_4_ticket n)
      (by unfold buyer25 g25_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g25_4 ⟨2682561829776243623,12157665459056928801⟩ ⟨8047685489328730855,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g25_5 n) :=
    cheap (x:=buyer25 n) low (g25_5_ticket n)
      (by unfold buyer25 g25_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g25_5 ⟨2682561829776243619,12157665459056928801⟩ ⟨8047685489328730855,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g25_6 n) :=
    cheap (x:=buyer25 n) low (g25_6_ticket n)
      (by unfold buyer25 g25_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g25_6 ⟨475207780459372228232216,2153693963075557766310747⟩ ⟨2682561829776243619,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g25_7 n) :=
    cheap (x:=buyer25 n) low (g25_7_ticket n)
      (by unfold buyer25 g25_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g25_7 ⟨894187276592081207,4052555153018976267⟩ ⟨475207780459372228232216,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g25_8 n) :=
    cheap (x:=buyer25 n) low (g25_8_ticket n)
      (by unfold buyer25 g25_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g25_8 ⟨894187276592081207,4052555153018976267⟩ ⟨8047685489328730862,36472996377170786403⟩
    81 81 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g25_9 n) :=
    cheap (x:=buyer25 n) low (g25_9_ticket n)
      (by unfold buyer25 g25_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g25_9 ⟨1955587573906881598856,8862938119652501095929⟩ ⟨8047685489328730862,36472996377170786403⟩
    72 72 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g25_10 n) :=
    cheap (x:=buyer25 n) low (g25_10_ticket n)
      (by unfold buyer25 g25_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g25_10 ⟨651862524635627200591,2954312706550833698643⟩ ⟨1955587573906881598856,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b25 ⟨651862524635627200591,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b25) ⟨72429169403958577847,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b25 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer26 (n : ℕ) : ℕ := 2501126318379366802+9349208943630483456*n
private def b26 : Form := ⟨2501126318379366802,9349208943630483456⟩
private def g26_0 : Form := ⟨2455934097074591732896306,9180280442698590295425024⟩
private theorem g26_0_ticket (n : ℕ) : Ticket (value g26_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_1 : Form := ⟨628719128851095483672823858,2350151793330839115628806144⟩
private theorem g26_1_ticket (n : ℕ) : Ticket (value g26_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_2 : Form := ⟨795722647452167722247594290,2974410863434343255717707776⟩
private theorem g26_2_ticket (n : ℕ) : Ticket (value g26_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_3 : Form := ⟨157179782212773871064016178,587537948332709778907201536⟩
private theorem g26_3_ticket (n : ℕ) : Ticket (value g26_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_4 : Form := ⟨4662437387415045247586098,17428188652935605013970944⟩
private theorem g26_4_ticket (n : ℕ) : Ticket (value g26_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_5 : Form := ⟨34928840491727526905907250,130563988518379950868267008⟩
private theorem g26_5_ticket (n : ℕ) : Ticket (value g26_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:34:7. -/
theorem pay26 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer26 n)) : Q P (buyer26 n) := by
  apply transfer inv low (by constructor <;> unfold buyer26 <;> omega) (by unfold buyer26; omega)
  intro budget
  have paid0 : Q P (value g26_0 n) :=
    cheap (x:=buyer26 n) low (g26_0_ticket n)
      (by unfold buyer26 g26_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g26_0 ⟨9757357194508611473,36472996377170786403⟩ ⟨29272071583525834453,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g26_1 n) :=
    cheap (x:=buyer26 n) low (g26_1_ticket n)
      (by unfold buyer26 g26_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g26_1 ⟨9757357194508611473,36472996377170786403⟩ ⟨1084150799389845722,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g26_2 n) :=
    cheap (x:=buyer26 n) low (g26_2_ticket n)
      (by unfold buyer26 g26_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g26_2 ⟨790345932755197529879,2954312706550833698643⟩ ⟨1084150799389845722,4052555153018976267⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g26_3 n) :=
    cheap (x:=buyer26 n) low (g26_3_ticket n)
      (by unfold buyer26 g26_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g26_3 ⟨790345932755197529879,2954312706550833698643⟩ ⟨790345932755197529870,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g26_4 n) :=
    cheap (x:=buyer26 n) low (g26_4_ticket n)
      (by unfold buyer26 g26_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g26_4 ⟨29272071583525834442,109418989131512359209⟩ ⟨790345932755197529870,2954312706550833698643⟩
    68 68 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g26_5 n) :=
    cheap (x:=buyer26 n) low (g26_5_ticket n)
      (by unfold buyer26 g26_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g26_5 ⟨29272071583525834442,109418989131512359209⟩ ⟨790345932755197530214,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b26 ⟨790345932755197530214,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b26) ⟨29272071583525834453,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b26 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer27 (n : ℕ) : ℕ := 2720248402995706258+9349208943630483456*n
private def b27 : Form := ⟨2720248402995706258,9349208943630483456⟩
private def g27_0 : Form := ⟨2307827738837093713612037938,7931762302491582015247220736⟩
private theorem g27_0_ticket (n : ℕ) : Ticket (value g27_0 n) := by
  let r := Row314JointInterior.b41472_15538[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_0) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_1 : Form := ⟨303911471781016456111720498,1044511908147039606946136064⟩
private theorem g27_1_ticket (n : ℕ) : Ticket (value g27_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:37:7. -/
theorem pay27 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer27 n)) : Q P (buyer27 n) := by
  apply transfer inv low (by constructor <;> unfold buyer27 <;> omega) (by unfold buyer27; omega)
  intro budget
  have paid0 : Q P (value g27_0 n) :=
    cheap (x:=buyer27 n) low (g27_0_ticket n)
      (by unfold buyer27 g27_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g27_0 ⟨31836579141295655372,109418989131512359209⟩ ⟨286529212271660898320,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g27_1 n) :=
    cheap (x:=buyer27 n) low (g27_1_ticket n)
      (by unfold buyer27 g27_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g27_1 ⟨286529212271660898320,984770902183611232881⟩ ⟨2578762910444948085077,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b27 ⟨2578762910444948085077,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b27) ⟨31836579141295655372,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b27 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1)).symm.trans hi.symm)


abbrev buyer28 (n : ℕ) : ℕ := 3450655351716837778+9349208943630483456*n
private def b28 : Form := ⟨3450655351716837778,9349208943630483456⟩
private def g28_0 : Form := ⟨3388306329536167309775410,9180280442698590295425024⟩
private theorem g28_0_ticket (n : ℕ) : Ticket (value g28_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_1 : Form := ⟨867406420361258831353874482,2350151793330839115628806144⟩
private theorem g28_1_ticket (n : ℕ) : Ticket (value g28_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_2 : Form := ⟨231569560709237434666000690,627414791505681780502953984⟩
private theorem g28_2_ticket (n : ℕ) : Ticket (value g28_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_3 : Form := ⟨182968541794953034797827890,495735143905723875952951296⟩
private theorem g28_3_ticket (n : ℕ) : Ticket (value g28_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_4 : Form := ⟨1542055858420015700739134002,4178047632588158427784544256⟩
private theorem g28_4_ticket (n : ℕ) : Ticket (value g28_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_5 : Form := ⟨771027929210007849891151666,2089023816294079213892272128⟩
private theorem g28_5_ticket (n : ℕ) : Ticket (value g28_5 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_5) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_6 : Form := ⟨325277407635472061672829490,881306922499064668360802304⟩
private theorem g28_6_ticket (n : ℕ) : Ticket (value g28_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_7 : Form := ⟨1951664445812832370271564338,5287841534994388010164813824⟩
private theorem g28_7_ticket (n : ℕ) : Ticket (value g28_7 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_8 : Form := ⟨1951664445812832372339319090,5287841534994388010164813824⟩
private theorem g28_8_ticket (n : ℕ) : Ticket (value g28_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_9 : Form := ⟨385513964605003925404387378,1044511908147039606946136064⟩
private theorem g28_9_ticket (n : ℕ) : Ticket (value g28_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:47:7. -/
theorem pay28 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer28 n)) : Q P (buyer28 n) := by
  apply transfer inv low (by constructor <;> unfold buyer28 <;> omega) (by unfold buyer28; omega)
  intro budget
  have paid0 : Q P (value g28_0 n) :=
    cheap (x:=buyer28 n) low (g28_0_ticket n)
      (by unfold buyer28 g28_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g28_0 ⟨13461645889065019466,36472996377170786403⟩ ⟨4487215296355006493,12157665459056928801⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g28_1 n) :=
    cheap (x:=buyer28 n) low (g28_1_ticket n)
      (by unfold buyer28 g28_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g28_1 ⟨13461645889065019466,36472996377170786403⟩ ⟨166193159124259502,450283905890997363⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g28_2 n) :=
    cheap (x:=buyer28 n) low (g28_2_ticket n)
      (by unfold buyer28 g28_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g28_2 ⟨1090393317014266577002,2954312706550833698643⟩ ⟨166193159124259502,450283905890997363⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g28_3 n) :=
    cheap (x:=buyer28 n) low (g28_3_ticket n)
      (by unfold buyer28 g28_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g28_3 ⟨13461645889065019472,36472996377170786403⟩ ⟨1090393317014266577002,2954312706550833698643⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g28_4 n) :=
    cheap (x:=buyer28 n) low (g28_4_ticket n)
      (by unfold buyer28 g28_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g28_4 ⟨13461645889065019472,36472996377170786403⟩ ⟨40384937667195058409,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g28_5 n) :=
    cheap (x:=buyer28 n) low (g28_5_ticket n)
      (by unfold buyer28 g28_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g28_5 ⟨40384937667195058409,109418989131512359209⟩ ⟨264965576034466778056322,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g28_6 n) :=
    cheap (x:=buyer28 n) low (g28_6_ticket n)
      (by unfold buyer28 g28_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g28_6 ⟨264965576034466778056322,717897987691852588770249⟩ ⟨13461645889065019463,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g28_7 n) :=
    cheap (x:=buyer28 n) low (g28_7_ticket n)
      (by unfold buyer28 g28_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g28_7 ⟨13461645889065019463,36472996377170786403⟩ ⟨1495738432118335499,4052555153018976267⟩
    81 81 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g28_8 n) :=
    cheap (x:=buyer28 n) low (g28_8_ticket n)
      (by unfold buyer28 g28_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g28_8 ⟨1495738432118335499,4052555153018976267⟩ ⟨121154813001585175297,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g28_9 n) :=
    cheap (x:=buyer28 n) low (g28_9_ticket n)
      (by unfold buyer28 g28_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g28_9 ⟨121154813001585175297,328256967394537077627⟩ ⟨121154813001585175304,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b28 ⟨121154813001585175304,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b28) ⟨4487215296355006493,12157665459056928801⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b28 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer29 (n : ℕ) : ℕ := 3523696046588950930+9349208943630483456*n
private def b29 : Form := ⟨3523696046588950930,9349208943630483456⟩
private def g29_0 : Form := ⟨3543067924986624050826351154,9400607173323356462515224576⟩
private theorem g29_0_ticket (n : ℕ) : Ticket (value g29_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:48:7. -/
theorem pay29 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer29 n)) : Q P (buyer29 n) := by
  apply transfer inv low (by constructor <;> unfold buyer29 <;> omega) (by unfold buyer29; omega)
  intro budget
  have paid0 : Q P (value g29_0 n) :=
    cheap (x:=buyer29 n) low (g29_0_ticket n)
      (by unfold buyer29 g29_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g29_0 ⟨1113473885034194966006,2954312706550833698643⟩ ⟨4582197057753888749,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b29 ⟨1113473885034194966006,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b29) ⟨4582197057753888749,12157665459056928801⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b29 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer30 (n : ℕ) : ℕ := 4181062300437969298+9349208943630483456*n
private def b30 : Form := ⟨4181062300437969298,9349208943630483456⟩
private def g30_0 : Form := ⟨1182388532867134467802177330,2643920767497194005082406912⟩
private theorem g30_0_ticket (n : ℕ) : Ticket (value g30_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_1 : Form := ⟨350337343071743546012296498,783383931110279705209602048⟩
private theorem g30_1_ticket (n : ℕ) : Ticket (value g30_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_2 : Form := ⟨2364777065734268935633445170,5287841534994388010164813824⟩
private theorem g30_2_ticket (n : ℕ) : Ticket (value g30_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_3 : Form := ⟨467116457428991394697054258,1044511908147039606946136064⟩
private theorem g30_3_ticket (n : ℕ) : Ticket (value g30_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:57:7. -/
theorem pay30 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer30 n)) : Q P (buyer30 n) := by
  apply transfer inv low (by constructor <;> unfold buyer30 <;> omega) (by unfold buyer30; omega)
  intro budget
  have paid0 : Q P (value g30_0 n) :=
    cheap (x:=buyer30 n) low (g30_0_ticket n)
      (by unfold buyer30 g30_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g30_0 ⟨48933296193094461496,109418989131512359209⟩ ⟨48933296193094461499,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g30_1 n) :=
    cheap (x:=buyer30 n) low (g30_1_ticket n)
      (by unfold buyer30 g30_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g30_1 ⟨5437032910343829056,12157665459056928801⟩ ⟨48933296193094461496,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g30_2 n) :=
    cheap (x:=buyer30 n) low (g30_2_ticket n)
      (by unfold buyer30 g30_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g30_2 ⟨5437032910343829056,12157665459056928801⟩ ⟨146799888579283384486,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g30_3 n) :=
    cheap (x:=buyer30 n) low (g30_3_ticket n)
      (by unfold buyer30 g30_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g30_3 ⟨146799888579283384486,328256967394537077627⟩ ⟨1321198997213550460439,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b30 ⟨1321198997213550460439,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b30) ⟨48933296193094461499,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b30 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer31 (n : ℕ) : ℕ := 4327143690182195602+9349208943630483456*n
private def b31 : Form := ⟨4327143690182195602,9349208943630483456⟩
private def g31_0 : Form := ⟨4248957621039160149971506,9180280442698590295425024⟩
private theorem g31_0_ticket (n : ℕ) : Ticket (value g31_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_1 : Form := ⟨1087733150986024998444075058,2350151793330839115628806144⟩
private theorem g31_1_ticket (n : ℕ) : Ticket (value g31_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_2 : Form := ⟨2447399589718556248292270386,5287841534994388010164813824⟩
private theorem g31_2_ticket (n : ℕ) : Ticket (value g31_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_3 : Form := ⟨483436955993788888555587634,1044511908147039606946136064⟩
private theorem g31_3_ticket (n : ℕ) : Ticket (value g31_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:59:7. -/
theorem pay31 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer31 n)) : Q P (buyer31 n) := by
  apply transfer inv low (by constructor <;> unfold buyer31 <;> omega) (by unfold buyer31; omega)
  intro budget
  have paid0 : Q P (value g31_0 n) :=
    cheap (x:=buyer31 n) low (g31_0_ticket n)
      (by unfold buyer31 g31_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g31_0 ⟨5626996433141593564,12157665459056928801⟩ ⟨5626996433141593568,12157665459056928801⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g31_1 n) :=
    cheap (x:=buyer31 n) low (g31_1_ticket n)
      (by unfold buyer31 g31_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g31_1 ⟨5626996433141593564,12157665459056928801⟩ ⟨208407275301540503,450283905890997363⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g31_2 n) :=
    cheap (x:=buyer31 n) low (g31_2_ticket n)
      (by unfold buyer31 g31_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g31_2 ⟨208407275301540503,450283905890997363⟩ ⟨50642967898274342108,109418989131512359209⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g31_3 n) :=
    cheap (x:=buyer31 n) low (g31_3_ticket n)
      (by unfold buyer31 g31_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g31_3 ⟨50642967898274342108,109418989131512359209⟩ ⟨1367360133253407236980,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b31 ⟨1367360133253407236980,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b31) ⟨5626996433141593568,12157665459056928801⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b31 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths3
