import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths5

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


abbrev buyer40 (n : ℕ) : ℕ := 7833097044043626898+9349208943630483456*n
private def b40 : Form := ⟨7833097044043626898,9349208943630483456⟩
private def g40_0 : Form := ⟨2215170082670725876037492530,2643920767497194005082406912⟩
private theorem g40_0_ticket (n : ℕ) : Ticket (value g40_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g40_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g40_1 : Form := ⟨2492066343004566610274099506,2974410863434343255717707776⟩
private theorem g40_1_ticket (n : ℕ) : Ticket (value g40_1 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g40_1) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g40_2 : Form := ⟨4430340165341451752104075570,5287841534994388010164813824⟩
private theorem g40_2_ticket (n : ℕ) : Ticket (value g40_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g40_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g40_3 : Form := ⟨875128921548928741160388658,1044511908147039606946136064⟩
private theorem g40_3_ticket (n : ℕ) : Ticket (value g40_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g40_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:107:7. -/
theorem pay40 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer40 n)) : Q P (buyer40 n) := by
  apply transfer inv low (by constructor <;> unfold buyer40 <;> omega) (by unfold buyer40; omega)
  intro budget
  have paid0 : Q P (value g40_0 n) :=
    cheap (x:=buyer40 n) low (g40_0_ticket n)
      (by unfold buyer40 g40_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g40_0 ⟨10186120980287941868,12157665459056928801⟩ ⟨30558362940863825606,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g40_1 n) :=
    cheap (x:=buyer40 n) low (g40_1_ticket n)
      (by unfold buyer40 g40_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g40_1 ⟨10186120980287941868,12157665459056928801⟩ ⟨3395373660095980625,4052555153018976267⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g40_2 n) :=
    cheap (x:=buyer40 n) low (g40_2_ticket n)
      (by unfold buyer40 g40_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g40_2 ⟨3395373660095980625,4052555153018976267⟩ ⟨275025266467774430435,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g40_3 n) :=
    cheap (x:=buyer40 n) low (g40_3_ticket n)
      (by unfold buyer40 g40_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g40_3 ⟨275025266467774430435,328256967394537077627⟩ ⟨2475227398209969873971,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b40 ⟨2475227398209969873971,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b40) ⟨30558362940863825606,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b40 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer41 (n : ℕ) : ℕ := 7979178433787853202+9349208943630483456*n
private def b41 : Form := ⟨7979178433787853202,9349208943630483456⟩
private def g41_0 : Form := ⟨7835004668968296984121906,9180280442698590295425024⟩
private theorem g41_0_ticket (n : ℕ) : Ticket (value g41_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_1 : Form := ⟨2005761195255884027986577458,2350151793330839115628806144⟩
private theorem g41_1_ticket (n : ℕ) : Ticket (value g41_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_2 : Form := ⟨594299613409150822718376754,696341272098026404630757376⟩
private theorem g41_2_ticket (n : ℕ) : Ticket (value g41_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_3 : Form := ⟨668587065085294675609031218,783383931110279705209602048⟩
private theorem g41_3_ticket (n : ℕ) : Ticket (value g41_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_4 : Form := ⟨4958088892081500431593522,5809396217645201671323648⟩
private theorem g41_4_ticket (n : ℕ) : Ticket (value g41_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_5 : Form := ⟨25100325016162595934941746,29410068351828833461075968⟩
private theorem g41_5_ticket (n : ℕ) : Ticket (value g41_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_6 : Form := ⟨4512962689325739064762900786,5287841534994388010164813824⟩
private theorem g41_6_ticket (n : ℕ) : Ticket (value g41_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_7 : Form := ⟨891449420113726235018922034,1044511908147039606946136064⟩
private theorem g41_7_ticket (n : ℕ) : Ticket (value g41_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:109:7. -/
theorem pay41 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer41 n)) : Q P (buyer41 n) := by
  apply transfer inv low (by constructor <;> unfold buyer41 <;> omega) (by unfold buyer41; omega)
  intro budget
  have paid0 : Q P (value g41_0 n) :=
    cheap (x:=buyer41 n) low (g41_0_ticket n)
      (by unfold buyer41 g41_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g41_0 ⟨10376084503085706377,12157665459056928801⟩ ⟨93384760527771357428,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g41_1 n) :=
    cheap (x:=buyer41 n) low (g41_1_ticket n)
      (by unfold buyer41 g41_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g41_1 ⟨10376084503085706377,12157665459056928801⟩ ⟨1152898278120634043,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g41_2 n) :=
    cheap (x:=buyer41 n) low (g41_2_ticket n)
      (by unfold buyer41 g41_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g41_2 ⟨3458694834361902125,4052555153018976267⟩ ⟨1152898278120634043,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g41_3 n) :=
    cheap (x:=buyer41 n) low (g41_3_ticket n)
      (by unfold buyer41 g41_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g41_3 ⟨10376084503085706371,12157665459056928801⟩ ⟨3458694834361902125,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g41_4 n) :=
    cheap (x:=buyer41 n) low (g41_4_ticket n)
      (by unfold buyer41 g41_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g41_4 ⟨10376084503085706371,12157665459056928801⟩ ⟨2521388534249826647497,2954312706550833698643⟩
    68 68 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g41_5 n) :=
    cheap (x:=buyer41 n) low (g41_5_ticket n)
      (by unfold buyer41 g41_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g41_5 ⟨2521388534249826647497,2954312706550833698643⟩ ⟨10376084503085706382,12157665459056928801⟩
    64 64 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g41_6 n) :=
    cheap (x:=buyer41 n) low (g41_6_ticket n)
      (by unfold buyer41 g41_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g41_6 ⟨10376084503085706382,12157665459056928801⟩ ⟨2521388534249826650447,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g41_7 n) :=
    cheap (x:=buyer41 n) low (g41_7_ticket n)
      (by unfold buyer41 g41_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g41_7 ⟨2521388534249826650447,2954312706550833698643⟩ ⟨2521388534249826650512,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b41 ⟨2521388534249826650512,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b41) ⟨93384760527771357428,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b41 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer42 (n : ℕ) : ℕ := 8125259823532079506+9349208943630483456*n
private def b42 : Form := ⟨8125259823532079506,9349208943630483456⟩
private def g42_0 : Form := ⟨2297792606655013188696317746,2643920767497194005082406912⟩
private theorem g42_0_ticket (n : ℕ) : Ticket (value g42_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g42_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g42_1 : Form := ⟨680827439008892796647597362,783383931110279705209602048⟩
private theorem g42_1_ticket (n : ℕ) : Ticket (value g42_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g42_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:111:7. -/
theorem pay42 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer42 n)) : Q P (buyer42 n) := by
  apply transfer inv low (by constructor <;> unfold buyer42 <;> omega) (by unfold buyer42; omega)
  intro budget
  have paid0 : Q P (value g42_0 n) :=
    cheap (x:=buyer42 n) low (g42_0_ticket n)
      (by unfold buyer42 g42_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g42_0 ⟨3522016008627823631,4052555153018976267⟩ ⟨31698144077650412681,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g42_1 n) :=
    cheap (x:=buyer42 n) low (g42_1_ticket n)
      (by unfold buyer42 g42_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g42_1 ⟨95094432232951238039,109418989131512359209⟩ ⟨3522016008627823631,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b42 ⟨95094432232951238039,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b42) ⟨31698144077650412681,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b42 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer43 (n : ℕ) : ℕ := 8271341213276305810+9349208943630483456*n
private def b43 : Form := ⟨8271341213276305810,9349208943630483456⟩
private def g43_0 : Form := ⟨389850644774526140680989490,440653461249532334180401152⟩
private theorem g43_0_ticket (n : ℕ) : Ticket (value g43_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_1 : Form := ⟨3696361668973284889091000626,4178047632588158427784544256⟩
private theorem g43_1_ticket (n : ℕ) : Ticket (value g43_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_2 : Form := ⟨779701289549052281296368178,881306922499064668360802304⟩
private theorem g43_2_ticket (n : ℕ) : Ticket (value g43_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_3 : Form := ⟨1848180834486642444554354482,2089023816294079213892272128⟩
private theorem g43_3_ticket (n : ℕ) : Ticket (value g43_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_4 : Form := ⟨2960428333756557881613521458,3346212221363636162682421248⟩
private theorem g43_4_ticket (n : ℕ) : Ticket (value g43_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_5 : Form := ⟨4158406877594945501806119730,4700303586661678231257612288⟩
private theorem g43_5_ticket (n : ℕ) : Ticket (value g43_5 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_5) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_6 : Form := ⟨3696361668973284890508407602,4178047632588158427784544256⟩
private theorem g43_6_ticket (n : ℕ) : Ticket (value g43_6 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_6) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_7 : Form := ⟨2631491852228051450385867058,2974410863434343255717707776⟩
private theorem g43_7_ticket (n : ℕ) : Ticket (value g43_7 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_7) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_8 : Form := ⟨4678207737294313690080551218,5287841534994388010164813824⟩
private theorem g43_8_ticket (n : ℕ) : Ticket (value g43_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_9 : Form := ⟨924090417243321222735988786,1044511908147039606946136064⟩
private theorem g43_9_ticket (n : ℕ) : Ticket (value g43_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:113:7. -/
theorem pay43 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer43 n)) : Q P (buyer43 n) := by
  apply transfer inv low (by constructor <;> unfold buyer43 <;> omega) (by unfold buyer43; omega)
  intro budget
  have paid0 : Q P (value g43_0 n) :=
    cheap (x:=buyer43 n) low (g43_0_ticket n)
      (by unfold buyer43 g43_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g43_0 ⟨32268034646043706205,36472996377170786403⟩ ⟨10756011548681235406,12157665459056928801⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g43_1 n) :=
    cheap (x:=buyer43 n) low (g43_1_ticket n)
      (by unfold buyer43 g43_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g43_1 ⟨32268034646043706205,36472996377170786403⟩ ⟨96804103938131118604,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g43_2 n) :=
    cheap (x:=buyer43 n) low (g43_2_ticket n)
      (by unfold buyer43 g43_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g43_2 ⟨635131725938078269140982,717897987691852588770249⟩ ⟨96804103938131118604,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g43_3 n) :=
    cheap (x:=buyer43 n) low (g43_3_ticket n)
      (by unfold buyer43 g43_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g43_3 ⟨10756011548681235404,12157665459056928801⟩ ⟨635131725938078269140982,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g43_4 n) :=
    cheap (x:=buyer43 n) low (g43_4_ticket n)
      (by unfold buyer43 g43_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g43_4 ⟨871236935443180067737,984770902183611232881⟩ ⟨10756011548681235404,12157665459056928801⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g43_5 n) :=
    cheap (x:=buyer43 n) low (g43_5_ticket n)
      (by unfold buyer43 g43_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g43_5 ⟨871236935443180067744,984770902183611232881⟩ ⟨871236935443180067737,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g43_6 n) :=
    cheap (x:=buyer43 n) low (g43_6_ticket n)
      (by unfold buyer43 g43_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g43_6 ⟨96804103938131118640,109418989131512359209⟩ ⟨871236935443180067744,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g43_7 n) :=
    cheap (x:=buyer43 n) low (g43_7_ticket n)
      (by unfold buyer43 g43_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g43_7 ⟨96804103938131118640,109418989131512359209⟩ ⟨10756011548681235407,12157665459056928801⟩
    77 77 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g43_8 n) :=
    cheap (x:=buyer43 n) low (g43_8_ticket n)
      (by unfold buyer43 g43_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g43_8 ⟨10756011548681235407,12157665459056928801⟩ ⟨290412311814393355948,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g43_9 n) :=
    cheap (x:=buyer43 n) low (g43_9_ticket n)
      (by unfold buyer43 g43_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g43_9 ⟨290412311814393355948,328256967394537077627⟩ ⟨23523397256965861832354,26588814358957503287787⟩
    85 85 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b43 ⟨23523397256965861832354,26588814358957503287787⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b43) ⟨10756011548681235406,12157665459056928801⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b43 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer44 (n : ℕ) : ℕ := 8563503992764758418+9349208943630483456*n
private def b44 : Form := ⟨8563503992764758418,9349208943630483456⟩
private def g44_0 : Form := ⟨8408772196636958877585970,9180280442698590295425024⟩
private theorem g44_0_ticket (n : ℕ) : Ticket (value g44_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_1 : Form := ⟨2152645682339061472713377842,2350151793330839115628806144⟩
private theorem g44_1_ticket (n : ℕ) : Ticket (value g44_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_2 : Form := ⟨637820942915277473007799090,696341272098026404630757376⟩
private theorem g44_2_ticket (n : ℕ) : Ticket (value g44_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_3 : Form := ⟨717548560779687157184631346,783383931110279705209602048⟩
private theorem g44_3_ticket (n : ℕ) : Ticket (value g44_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_4 : Form := ⟨5321176155684325536051250,5809396217645201671323648⟩
private theorem g44_4_ticket (n : ℕ) : Ticket (value g44_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_5 : Form := ⟨26938454288151898026258994,29410068351828833461075968⟩
private theorem g44_5_ticket (n : ℕ) : Ticket (value g44_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_6 : Form := ⟨4843452785262888315398201650,5287841534994388010164813824⟩
private theorem g44_6_ticket (n : ℕ) : Ticket (value g44_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_7 : Form := ⟨956731414372916210453055538,1044511908147039606946136064⟩
private theorem g44_7_ticket (n : ℕ) : Ticket (value g44_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:117:7. -/
theorem pay44 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer44 n)) : Q P (buyer44 n) := by
  apply transfer inv low (by constructor <;> unfold buyer44 <;> omega) (by unfold buyer44; omega)
  intro budget
  have paid0 : Q P (value g44_0 n) :=
    cheap (x:=buyer44 n) low (g44_0_ticket n)
      (by unfold buyer44 g44_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g44_0 ⟨33407815782830293280,36472996377170786403⟩ ⟨100223447348490879878,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g44_1 n) :=
    cheap (x:=buyer44 n) low (g44_1_ticket n)
      (by unfold buyer44 g44_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g44_1 ⟨33407815782830293280,36472996377170786403⟩ ⟨412442170158398683,450283905890997363⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g44_2 n) :=
    cheap (x:=buyer44 n) low (g44_2_ticket n)
      (by unfold buyer44 g44_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g44_2 ⟨1237326510475196047,1350851717672992089⟩ ⟨412442170158398683,450283905890997363⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g44_3 n) :=
    cheap (x:=buyer44 n) low (g44_3_ticket n)
      (by unfold buyer44 g44_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g44_3 ⟨33407815782830293262,36472996377170786403⟩ ⟨1237326510475196047,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g44_4 n) :=
    cheap (x:=buyer44 n) low (g44_4_ticket n)
      (by unfold buyer44 g44_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g44_4 ⟨33407815782830293262,36472996377170786403⟩ ⟨2706033078409253753662,2954312706550833698643⟩
    68 68 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g44_5 n) :=
    cheap (x:=buyer44 n) low (g44_5_ticket n)
      (by unfold buyer44 g44_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g44_5 ⟨2706033078409253753662,2954312706550833698643⟩ ⟨1237326510475196048,1350851717672992089⟩
    64 64 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g44_6 n) :=
    cheap (x:=buyer44 n) low (g44_6_ticket n)
      (by unfold buyer44 g44_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g44_6 ⟨1237326510475196048,1350851717672992089⟩ ⟨2706033078409253756611,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g44_7 n) :=
    cheap (x:=buyer44 n) low (g44_7_ticket n)
      (by unfold buyer44 g44_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g44_7 ⟨2706033078409253756611,2954312706550833698643⟩ ⟨8118099235227761270032,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b44 ⟨8118099235227761270032,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b44) ⟨100223447348490879878,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b44 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer45 (n : ℕ) : ℕ := 8855666772253211026+9349208943630483456*n
private def b45 : Form := ⟨8855666772253211026,9349208943630483456⟩
private def g45_0 : Form := ⟨2504348916615731470343380786,2643920767497194005082406912⟩
private theorem g45_0_ticket (n : ℕ) : Ticket (value g45_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_1 : Form := ⟨742029308626883398617097522,783383931110279705209602048⟩
private theorem g45_1_ticket (n : ℕ) : Ticket (value g45_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_2 : Form := ⟨16508159362457214280519474,17428188652935605013970944⟩
private theorem g45_2_ticket (n : ℕ) : Ticket (value g45_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_3 : Form := ⟨556521981470162548915004722,587537948332709778907201536⟩
private theorem g45_3_ticket (n : ℕ) : Ticket (value g45_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_4 : Form := ⟨2817392531192697903868223794,2974410863434343255717707776⟩
private theorem g45_4_ticket (n : ℕ) : Ticket (value g45_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_5 : Form := ⟨5008697833231462940715852082,5287841534994388010164813824⟩
private theorem g45_5_ticket (n : ℕ) : Ticket (value g45_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_6 : Form := ⟨989372411502511198170122290,1044511908147039606946136064⟩
private theorem g45_6_ticket (n : ℕ) : Ticket (value g45_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:121:7. -/
theorem pay45 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer45 n)) : Q P (buyer45 n) := by
  apply transfer inv low (by constructor <;> unfold buyer45 <;> omega) (by unfold buyer45; omega)
  intro budget
  have paid0 : Q P (value g45_0 n) :=
    cheap (x:=buyer45 n) low (g45_0_ticket n)
      (by unfold buyer45 g45_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g45_0 ⟨310928372276551923302,328256967394537077627⟩ ⟨310928372276551923311,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g45_1 n) :=
    cheap (x:=buyer45 n) low (g45_1_ticket n)
      (by unfold buyer45 g45_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g45_1 ⟨3838621879957431152,4052555153018976267⟩ ⟨310928372276551923302,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g45_2 n) :=
    cheap (x:=buyer45 n) low (g45_2_ticket n)
      (by unfold buyer45 g45_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g45_2 ⟨3838621879957431152,4052555153018976267⟩ ⟨103642790758850641090,109418989131512359209⟩
    68 68 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g45_3 n) :=
    cheap (x:=buyer45 n) low (g45_3_ticket n)
      (by unfold buyer45 g45_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g45_3 ⟨310928372276551923271,328256967394537077627⟩ ⟨103642790758850641090,109418989131512359209⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g45_4 n) :=
    cheap (x:=buyer45 n) low (g45_4_ticket n)
      (by unfold buyer45 g45_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g45_4 ⟨310928372276551923271,328256967394537077627⟩ ⟨34547596919616880370,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g45_5 n) :=
    cheap (x:=buyer45 n) low (g45_5_ticket n)
      (by unfold buyer45 g45_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g45_5 ⟨34547596919616880370,36472996377170786403⟩ ⟨932785116829655769899,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g45_6 n) :=
    cheap (x:=buyer45 n) low (g45_6_ticket n)
      (by unfold buyer45 g45_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g45_6 ⟨932785116829655769899,984770902183611232881⟩ ⟨932785116829655769920,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b45 ⟨932785116829655769920,984770902183611232881⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b45) ⟨310928372276551923311,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b45 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer46 (n : ℕ) : ℕ := 9001748161997437330+9349208943630483456*n
private def b46 : Form := ⟨9001748161997437330,9349208943630483456⟩
private def g46_0 : Form := ⟨8839097842388455297684018,9180280442698590295425024⟩
private theorem g46_0_ticket (n : ℕ) : Ticket (value g46_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g46_1 : Form := ⟨2262809047651444556258478130,2350151793330839115628806144⟩
private theorem g46_1_ticket (n : ℕ) : Ticket (value g46_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g46_2 : Form := ⟨19887970145374024298320690,20655630996071828164706304⟩
private theorem g46_2_ticket (n : ℕ) : Ticket (value g46_2 n) := by
  let donor := Row314JointCheap.book729_87[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g46_2) (g:=donor) (e:=origin)
    .of729_87 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨65856410878810697,68398419340689408⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g46_3 : Form := ⟨3221851163550591936713531698,3346212221363636162682421248⟩
private theorem g46_3_ticket (n : ℕ) : Ticket (value g46_3 n) := by
  let r := Row314JointInterior.b41472_9394[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_3) (r:=r) .b41472_9394Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g46_4 : Form := ⟨5091320357215750253374677298,5287841534994388010164813824⟩
private theorem g46_4_ticket (n : ℕ) : Ticket (value g46_4 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_4) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g46_5 : Form := ⟨1005692910067308692028655666,1044511908147039606946136064⟩
private theorem g46_5_ticket (n : ℕ) : Ticket (value g46_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:123:7. -/
theorem pay46 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer46 n)) : Q P (buyer46 n) := by
  apply transfer inv low (by constructor <;> unfold buyer46 <;> omega) (by unfold buyer46; omega)
  intro budget
  have paid0 : Q P (value g46_0 n) :=
    cheap (x:=buyer46 n) low (g46_0_ticket n)
      (by unfold buyer46 g46_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g46_0 ⟨35117487488010173894,36472996377170786403⟩ ⟨35117487488010173906,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g46_1 n) :=
    cheap (x:=buyer46 n) low (g46_1_ticket n)
      (by unfold buyer46 g46_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g46_1 ⟨35117487488010173894,36472996377170786403⟩ ⟨1300647684741117554,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g46_2 n) :=
    cheap (x:=buyer46 n) low (g46_2_ticket n)
      (by unfold buyer46 g46_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g46_2 ⟨1300647684741117554,1350851717672992089⟩ ⟨35117487488010173681,36472996377170786403⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g46_3 n) :=
    cheap (x:=buyer46 n) low (g46_3_ticket n)
      (by unfold buyer46 g46_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g46_3 ⟨35117487488010173681,36472996377170786403⟩ ⟨144516409415679728,150094635296999121⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g46_4 n) :=
    cheap (x:=buyer46 n) low (g46_4_ticket n)
      (by unfold buyer46 g46_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g46_4 ⟨144516409415679728,150094635296999121⟩ ⟨316057387392091565138,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g46_5 n) :=
    cheap (x:=buyer46 n) low (g46_5_ticket n)
      (by unfold buyer46 g46_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g46_5 ⟨316057387392091565138,328256967394537077627⟩ ⟨8533549459586472258905,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b46 ⟨8533549459586472258905,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b46) ⟨35117487488010173906,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b46 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer47 (n : ℕ) : ℕ := 9074788856869550482+9349208943630483456*n
private def b47 : Form := ⟨9074788856869550482,9349208943630483456⟩
private def g47_0 : Form := ⟨760389869512280579207947570,783383931110279705209602048⟩
private theorem g47_0_ticket (n : ℕ) : Ticket (value g47_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g47_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g47_1 : Form := ⟨7698947428811840864600383282,7931762302491582015247220736⟩
private theorem g47_1_ticket (n : ℕ) : Ticket (value g47_1 n) := by
  let r := Row314JointInterior.b41472_15538[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g47_1) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g47_2 : Form := ⟨1013853159349707438957922354,1044511908147039606946136064⟩
private theorem g47_2_ticket (n : ℕ) : Ticket (value g47_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g47_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:124:7. -/
theorem pay47 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer47 n)) : Q P (buyer47 n) := by
  apply transfer inv low (by constructor <;> unfold buyer47 <;> omega) (by unfold buyer47; omega)
  intro budget
  have paid0 : Q P (value g47_0 n) :=
    cheap (x:=buyer47 n) low (g47_0_ticket n)
      (by unfold buyer47 g47_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g47_0 ⟨318621894949861386061,328256967394537077627⟩ ⟨35402432772206820674,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g47_1 n) :=
    cheap (x:=buyer47 n) low (g47_1_ticket n)
      (by unfold buyer47 g47_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g47_1 ⟨318621894949861386061,328256967394537077627⟩ ⟨955865684849584158170,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g47_2 n) :=
    cheap (x:=buyer47 n) low (g47_2_ticket n)
      (by unfold buyer47 g47_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g47_2 ⟨955865684849584158170,984770902183611232881⟩ ⟨955865684849584158191,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b47 ⟨955865684849584158191,984770902183611232881⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b47) ⟨35402432772206820674,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b47 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths5
