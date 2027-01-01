import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths10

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


abbrev buyer80 (n : ℕ) : ℕ := 2135922844018801042+37396835774521933824*n
private def b80 : Form := ⟨2135922844018801042,37396835774521933824⟩
private def g80_0 : Form := ⟨604030864977123279190400818,10575683069988776020329627648⟩
private theorem g80_0_ticket (n : ℕ) : Ticket (value g80_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_1 : Form := ⟨178972108141369860497696050,3133535724441118820838408192⟩
private theorem g80_1_ticket (n : ℕ) : Ticket (value g80_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_2 : Form := ⟨159086318347884319824153394,2785365088392105618523029504⟩
private theorem g80_2_ticket (n : ℕ) : Ticket (value g80_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_3 : Form := ⟨604030864977123277218080050,10575683069988776020329627648⟩
private theorem g80_3_ticket (n : ℕ) : Ticket (value g80_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_4 : Form := ⟨1327216256053249387016242,23237584870580806685294592⟩
private theorem g80_4_ticket (n : ℕ) : Ticket (value g80_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_5 : Form := ⟨6719032296269575021769266,117640273407315333844303872⟩
private theorem g80_5_ticket (n : ℕ) : Ticket (value g80_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_6 : Form := ⟨1208061729954246558409892146,21151366139977552040659255296⟩
private theorem g80_6_ticket (n : ℕ) : Ticket (value g80_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_7 : Form := ⟨238629477521826480677586994,4178047632588158427784544256⟩
private theorem g80_7_ticket (n : ℕ) : Ticket (value g80_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:29:9. -/
theorem pay80 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer80 n)) : Q P (buyer80 n) := by
  apply transfer inv low (by constructor <;> unfold buyer80 <;> omega) (by unfold buyer80; omega)
  intro budget
  have paid0 : Q P (value g80_0 n) :=
    cheap (x:=buyer80 n) low (g80_0_ticket n)
      (by unfold buyer80 g80_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g80_0 ⟨168735773163888897209,2954312706550833698643⟩ ⟨18748419240432099692,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g80_1 n) :=
    cheap (x:=buyer80 n) low (g80_1_ticket n)
      (by unfold buyer80 g80_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g80_1 ⟨231461965931260490,4052555153018976267⟩ ⟨168735773163888897209,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g80_2 n) :=
    cheap (x:=buyer80 n) low (g80_2_ticket n)
      (by unfold buyer80 g80_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g80_2 ⟨231461965931260490,4052555153018976267⟩ ⟨25717996214584499,450283905890997363⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g80_3 n) :=
    cheap (x:=buyer80 n) low (g80_3_ticket n)
      (by unfold buyer80 g80_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g80_3 ⟨25717996214584499,450283905890997363⟩ ⟨694385897793781468,12157665459056928801⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g80_4 n) :=
    cheap (x:=buyer80 n) low (g80_4_ticket n)
      (by unfold buyer80 g80_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g80_4 ⟨694385897793781468,12157665459056928801⟩ ⟨506207319491666689384,8862938119652501095929⟩
    70 70 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g80_5 n) :=
    cheap (x:=buyer80 n) low (g80_5_ticket n)
      (by unfold buyer80 g80_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g80_5 ⟨506207319491666689384,8862938119652501095929⟩ ⟨2083157693381344412,36472996377170786403⟩
    66 66 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g80_6 n) :=
    cheap (x:=buyer80 n) low (g80_6_ticket n)
      (by unfold buyer80 g80_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g80_6 ⟨2083157693381344412,36472996377170786403⟩ ⟨168735773163888897200,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g80_7 n) :=
    cheap (x:=buyer80 n) low (g80_7_ticket n)
      (by unfold buyer80 g80_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g80_7 ⟨168735773163888897200,2954312706550833698643⟩ ⟨4555865875425000224807,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b80 ⟨4555865875425000224807,79766443076872509863361⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b80) ⟨18748419240432099692,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b80 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer81 (n : ℕ) : ℕ := 4473225079926421906+37396835774521933824*n
private def b81 : Form := ⟨4473225079926421906,37396835774521933824⟩
private def g81_0 : Form := ⟨4392399502956325623337522,36721121770794361181700096⟩
private theorem g81_0_ticket (n : ℕ) : Ticket (value g81_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_1 : Form := ⟨1124454272756819359625775154,9400607173323356462515224576⟩
private theorem g81_1_ticket (n : ℕ) : Ticket (value g81_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_2 : Form := ⟨732066583826054228251186,6120186961799060196950016⟩
private theorem g81_2_ticket (n : ℕ) : Ticket (value g81_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_3 : Form := ⟨79063191053213856651129394,660980191874298501270601728⟩
private theorem g81_3_ticket (n : ℕ) : Ticket (value g81_3 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_4 : Form := ⟨281113568189204823648460594,2350151793330839115628806144⟩
private theorem g81_4_ticket (n : ℕ) : Ticket (value g81_4 n) := by
  let r := Row314JointInterior.b41472_41138[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_5 : Form := ⟨93704522729734931272058674,783383931110279705209602048⟩
private theorem g81_5_ticket (n : ℕ) : Ticket (value g81_5 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_5) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_6 : Form := ⟨1952177556869477728093234,16320498564797493858533376⟩
private theorem g81_6_ticket (n : ℕ) : Ticket (value g81_6 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_6) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_7 : Form := ⟨2530022113702843560951095602,21151366139977552040659255296⟩
private theorem g81_7_ticket (n : ℕ) : Ticket (value g81_7 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_7) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_8 : Form := ⟨499757454558586382414121010,4178047632588158427784544256⟩
private theorem g81_8_ticket (n : ℕ) : Ticket (value g81_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:61:9. -/
theorem pay81 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer81 n)) : Q P (buyer81 n) := by
  apply transfer inv low (by constructor <;> unfold buyer81 <;> omega) (by unfold buyer81; omega)
  intro budget
  have paid0 : Q P (value g81_0 n) :=
    cheap (x:=buyer81 n) low (g81_0_ticket n)
      (by unfold buyer81 g81_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g81_0 ⟨13088159900863555672,109418989131512359209⟩ ⟨13088159900863555681,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g81_1 n) :=
    cheap (x:=buyer81 n) low (g81_1_ticket n)
      (by unfold buyer81 g81_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g81_1 ⟨13088159900863555672,109418989131512359209⟩ ⟨484746662994946508,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g81_2 n) :=
    cheap (x:=buyer81 n) low (g81_2_ticket n)
      (by unfold buyer81 g81_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g81_2 ⟨484746662994946508,4052555153018976267⟩ ⟨39264479702590664744,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g81_3 n) :=
    cheap (x:=buyer81 n) low (g81_3_ticket n)
      (by unfold buyer81 g81_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g81_3 ⟨13088159900863554914,109418989131512359209⟩ ⟨39264479702590664744,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g81_4 n) :=
    cheap (x:=buyer81 n) low (g81_4_ticket n)
      (by unfold buyer81 g81_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g81_4 ⟨17953580110923944,150094635296999121⟩ ⟨13088159900863554914,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g81_5 n) :=
    cheap (x:=buyer81 n) low (g81_5_ticket n)
      (by unfold buyer81 g81_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g81_5 ⟨17953580110923944,150094635296999121⟩ ⟨484746662994946427,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g81_6 n) :=
    cheap (x:=buyer81 n) low (g81_6_ticket n)
      (by unfold buyer81 g81_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g81_6 ⟨484746662994946507,4052555153018976267⟩ ⟨484746662994946427,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g81_7 n) :=
    cheap (x:=buyer81 n) low (g81_7_ticket n)
      (by unfold buyer81 g81_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g81_7 ⟨484746662994946507,4052555153018976267⟩ ⟨117793439107772001122,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g81_8 n) :=
    cheap (x:=buyer81 n) low (g81_8_ticket n)
      (by unfold buyer81 g81_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g81_8 ⟨117793439107772001122,984770902183611232881⟩ ⟨28623805703188596273800,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b81 ⟨28623805703188596273800,239299329230617529590083⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b81) ⟨13088159900863555681,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b81 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8))))))))).symm.trans hi.symm)


abbrev buyer82 (n : ℕ) : ℕ := 4911469249159100818+37396835774521933824*n
private def b82 : Form := ⟨4911469249159100818,37396835774521933824⟩
private def g82_0 : Form := ⟨4822725148707822043435570,36721121770794361181700096⟩
private theorem g82_0_ticket (n : ℕ) : Ticket (value g82_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_1 : Form := ⟨520854316060444780747592242,3965881151245791007623610368⟩
private theorem g82_1_ticket (n : ℕ) : Ticket (value g82_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_2 : Form := ⟨1097437900505957727061819186,8356095265176316855569088512⟩
private theorem g82_2_ticket (n : ℕ) : Ticket (value g82_2 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_3 : Form := ⟨462981614275950916104204850,3525227689996258673443209216⟩
private theorem g82_3_ticket (n : ℕ) : Ticket (value g82_3 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_4 : Form := ⟨2194875801011915454105930034,16712190530352633711138177024⟩
private theorem g82_4_ticket (n : ℕ) : Ticket (value g82_4 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_4) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_5 : Form := ⟨154327204758650305373627698,1175075896665419557814403072⟩
private theorem g82_5_ticket (n : ℕ) : Ticket (value g82_5 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_5) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_6 : Form := ⟨520854316060444780641274162,3965881151245791007623610368⟩
private theorem g82_6_ticket (n : ℕ) : Ticket (value g82_6 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_6) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_7 : Form := ⟨2777889685655705496859816498,21151366139977552040659255296⟩
private theorem g82_7_ticket (n : ℕ) : Ticket (value g82_7 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_8 : Form := ⟨2777889685655705498927571250,21151366139977552040659255296⟩
private theorem g82_8_ticket (n : ℕ) : Ticket (value g82_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_9 : Form := ⟨548718950252978863989721138,4178047632588158427784544256⟩
private theorem g82_9_ticket (n : ℕ) : Ticket (value g82_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:67:9. -/
theorem pay82 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer82 n)) : Q P (buyer82 n) := by
  apply transfer inv low (by constructor <;> unfold buyer82 <;> omega) (by unfold buyer82; omega)
  intro budget
  have paid0 : Q P (value g82_0 n) :=
    cheap (x:=buyer82 n) low (g82_0_ticket n)
      (by unfold buyer82 g82_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g82_0 ⟨1596712631083162904,12157665459056928801⟩ ⟨4790137893249488714,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g82_1 n) :=
    cheap (x:=buyer82 n) low (g82_1_ticket n)
      (by unfold buyer82 g82_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g82_1 ⟨14370413679748466135,109418989131512359209⟩ ⟨1596712631083162904,12157665459056928801⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g82_2 n) :=
    cheap (x:=buyer82 n) low (g82_2_ticket n)
      (by unfold buyer82 g82_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g82_2 ⟨14370413679748466135,109418989131512359209⟩ ⟨848558557375467176366266,6461081889226673298932241⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g82_3 n) :=
    cheap (x:=buyer82 n) low (g82_3_ticket n)
      (by unfold buyer82 g82_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g82_3 ⟨848558557375467176366266,6461081889226673298932241⟩ ⟨129333723117736195153,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g82_4 n) :=
    cheap (x:=buyer82 n) low (g82_4_ticket n)
      (by unfold buyer82 g82_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g82_4 ⟨177412514564795879,1350851717672992089⟩ ⟨129333723117736195153,984770902183611232881⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g82_5 n) :=
    cheap (x:=buyer82 n) low (g82_5_ticket n)
      (by unfold buyer82 g82_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g82_5 ⟨129333723117736195156,984770902183611232881⟩ ⟨177412514564795879,1350851717672992089⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g82_6 n) :=
    cheap (x:=buyer82 n) low (g82_6_ticket n)
      (by unfold buyer82 g82_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g82_6 ⟨14370413679748466129,109418989131512359209⟩ ⟨129333723117736195156,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g82_7 n) :=
    cheap (x:=buyer82 n) low (g82_7_ticket n)
      (by unfold buyer82 g82_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g82_7 ⟨14370413679748466129,109418989131512359209⟩ ⟨1596712631083162906,12157665459056928801⟩
    83 83 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g82_8 n) :=
    cheap (x:=buyer82 n) low (g82_8_ticket n)
      (by unfold buyer82 g82_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g82_8 ⟨1596712631083162906,12157665459056928801⟩ ⟨43111241039245398419,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g82_9 n) :=
    cheap (x:=buyer82 n) low (g82_9_ticket n)
      (by unfold buyer82 g82_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g82_9 ⟨43111241039245398419,328256967394537077627⟩ ⟨1164003508059625757360,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b82 ⟨1164003508059625757360,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b82) ⟨4790137893249488714,36472996377170786403⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b82 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer83 (n : ℕ) : ℕ := 5203632028647553426+37396835774521933824*n
private def b83 : Form := ⟨5203632028647553426,37396835774521933824⟩
private def g83_0 : Form := ⟨5109608912542152990167602,36721121770794361181700096⟩
private theorem g83_0_ticket (n : ℕ) : Ticket (value g83_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_1 : Form := ⟨1396839336466211073837748018,10038636664090908488047263744⟩
private theorem g83_1_ticket (n : ℕ) : Ticket (value g83_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_2 : Form := ⟨3100586386040393874071654962,22282920707136844948184236032⟩
private theorem g83_2_ticket (n : ℕ) : Ticket (value g83_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_3 : Form := ⟨1703202970847384326818610,12240373923598120393900032⟩
private theorem g83_3_ticket (n : ℕ) : Ticket (value g83_3 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_4 : Form := ⟨367891841703035014592820274,2643920767497194005082406912⟩
private theorem g83_4_ticket (n : ℕ) : Ticket (value g83_4 n) := by
  let r := Row314JointInterior.b41472_28338[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_4) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_5 : Form := ⟨206939160957957195909187378,1487205431717171627858853888⟩
private theorem g83_5_ticket (n : ℕ) : Ticket (value g83_5 n) := by
  let r := Row314JointInterior.b41472_19684[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_5) (r:=r) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_6 : Form := ⟨2943134733624280124245221682,21151366139977552040659255296⟩
private theorem g83_6_ticket (n : ℕ) : Ticket (value g83_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_7 : Form := ⟨581359947382573851706787890,4178047632588158427784544256⟩
private theorem g83_7_ticket (n : ℕ) : Ticket (value g83_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:71:9. -/
theorem pay83 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer83 n)) : Q P (buyer83 n) := by
  apply transfer inv low (by constructor <;> unfold buyer83 <;> omega) (by unfold buyer83; omega)
  intro budget
  have paid0 : Q P (value g83_0 n) :=
    cheap (x:=buyer83 n) low (g83_0_ticket n)
      (by unfold buyer83 g83_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g83_0 ⟨15225249532338406439,109418989131512359209⟩ ⟨45675748597015219346,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g83_1 n) :=
    cheap (x:=buyer83 n) low (g83_1_ticket n)
      (by unfold buyer83 g83_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g83_1 ⟨33297620727224094878944,239299329230617529590083⟩ ⟨15225249532338406439,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g83_2 n) :=
    cheap (x:=buyer83 n) low (g83_2_ticket n)
      (by unfold buyer83 g83_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g83_2 ⟨45675748597015219340,328256967394537077627⟩ ⟨33297620727224094878944,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g83_3 n) :=
    cheap (x:=buyer83 n) low (g83_3_ticket n)
      (by unfold buyer83 g83_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g83_3 ⟨45675748597015219340,328256967394537077627⟩ ⟨899035759635050559925646,6461081889226673298932241⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g83_4 n) :=
    cheap (x:=buyer83 n) low (g83_4_ticket n)
      (by unfold buyer83 g83_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g83_4 ⟨899035759635050559925646,6461081889226673298932241⟩ ⟨563898130827348386,4052555153018976267⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g83_5 n) :=
    cheap (x:=buyer83 n) low (g83_5_ticket n)
      (by unfold buyer83 g83_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g83_5 ⟨187966043609116129,1350851717672992089⟩ ⟨563898130827348386,4052555153018976267⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g83_6 n) :=
    cheap (x:=buyer83 n) low (g83_6_ticket n)
      (by unfold buyer83 g83_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g83_6 ⟨187966043609116129,1350851717672992089⟩ ⟨5075083177446135482,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g83_7 n) :=
    cheap (x:=buyer83 n) low (g83_7_ticket n)
      (by unfold buyer83 g83_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g83_7 ⟨5075083177446135482,36472996377170786403⟩ ⟨137027245791045658019,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b83 ⟨137027245791045658019,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b83) ⟨45675748597015219346,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b83 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer84 (n : ℕ) : ℕ := 5568835503008119186+37396835774521933824*n
private def b84 : Form := ⟨5568835503008119186,37396835774521933824⟩
private def g84_0 : Form := ⟨5468213617335066673582642,36721121770794361181700096⟩
private theorem g84_0_ticket (n : ℕ) : Ticket (value g84_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_1 : Form := ⟨1399862686037777068488525874,9400607173323356462515224576⟩
private theorem g84_1_ticket (n : ℕ) : Ticket (value g84_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_2 : Form := ⟨373718224409743463061201202,2509659166022727122011815936⟩
private theorem g84_2_ticket (n : ℕ) : Ticket (value g84_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_3 : Form := ⟨295283535336093600443418418,1982940575622895503811805184⟩
private theorem g84_3_ticket (n : ℕ) : Ticket (value g84_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_4 : Form := ⟨622161193794567585881683762,4178047632588158427784544256⟩
private theorem g84_4_ticket (n : ℕ) : Ticket (value g84_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_5 : Form := ⟨2657551818024842403009136690,17846465180606059534306246656⟩
private theorem g84_5_ticket (n : ℕ) : Ticket (value g84_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_6 : Form := ⟨524948507264166400598323762,3525227689996258673443209216⟩
private theorem g84_6_ticket (n : ℕ) : Ticket (value g84_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_7 : Form := ⟨1244322387589135171788619570,8356095265176316855569088512⟩
private theorem g84_7_ticket (n : ℕ) : Ticket (value g84_7 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_8 : Form := ⟨590567070672187200803476018,3965881151245791007623610368⟩
private theorem g84_8_ticket (n : ℕ) : Ticket (value g84_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_9 : Form := ⟨1494872897638973852041334578,10038636664090908488047263744⟩
private theorem g84_9_ticket (n : ℕ) : Ticket (value g84_9 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_9) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_10 : Form := ⟨3318193033571027125518766642,22282920707136844948184236032⟩
private theorem g84_10_ticket (n : ℕ) : Ticket (value g84_10 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_10) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:76:9. -/
theorem pay84 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer84 n)) : Q P (buyer84 n) := by
  apply transfer inv low (by constructor <;> unfold buyer84 <;> omega) (by unfold buyer84; omega)
  intro budget
  have paid0 : Q P (value g84_0 n) :=
    cheap (x:=buyer84 n) low (g84_0_ticket n)
      (by unfold buyer84 g84_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g84_0 ⟨603473864743549327,4052555153018976267⟩ ⟨16293794348075831830,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g84_1 n) :=
    cheap (x:=buyer84 n) low (g84_1_ticket n)
      (by unfold buyer84 g84_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g84_1 ⟨603473864743549327,4052555153018976267⟩ ⟨603473864743549331,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g84_2 n) :=
    cheap (x:=buyer84 n) low (g84_2_ticket n)
      (by unfold buyer84 g84_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g84_2 ⟨439932447398047459214,2954312706550833698643⟩ ⟨603473864743549331,4052555153018976267⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g84_3 n) :=
    cheap (x:=buyer84 n) low (g84_3_ticket n)
      (by unfold buyer84 g84_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g84_3 ⟨16293794348075831828,109418989131512359209⟩ ⟨439932447398047459214,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g84_4 n) :=
    cheap (x:=buyer84 n) low (g84_4_ticket n)
      (by unfold buyer84 g84_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g84_4 ⟨16293794348075831828,109418989131512359209⟩ ⟨5431264782691943939,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g84_5 n) :=
    cheap (x:=buyer84 n) low (g84_5_ticket n)
      (by unfold buyer84 g84_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g84_5 ⟨1810421594230647980,12157665459056928801⟩ ⟨5431264782691943939,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g84_6 n) :=
    cheap (x:=buyer84 n) low (g84_6_ticket n)
      (by unfold buyer84 g84_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g84_6 ⟨2886396787378589378847178,19383245667680019896796723⟩ ⟨1810421594230647980,12157665459056928801⟩
    82 82 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g84_7 n) :=
    cheap (x:=buyer84 n) low (g84_7_ticket n)
      (by unfold buyer84 g84_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g84_7 ⟨16293794348075831824,109418989131512359209⟩ ⟨2886396787378589378847178,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g84_8 n) :=
    cheap (x:=buyer84 n) low (g84_8_ticket n)
      (by unfold buyer84 g84_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g84_8 ⟨16293794348075831824,109418989131512359209⟩ ⟨16293794348075831822,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g84_9 n) :=
    cheap (x:=buyer84 n) low (g84_9_ticket n)
      (by unfold buyer84 g84_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g84_9 ⟨11878176079747281397117,79766443076872509863361⟩ ⟨16293794348075831822,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g84_10 n) :=
    cheap (x:=buyer84 n) low (g84_10_ticket n)
      (by unfold buyer84 g84_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g84_10 ⟨439932447398047459396,2954312706550833698643⟩ ⟨11878176079747281397117,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b84 ⟨439932447398047459396,2954312706550833698643⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b84) ⟨16293794348075831830,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b84 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer85 (n : ℕ) : ℕ := 5934038977368684946+37396835774521933824*n
private def b85 : Form := ⟨5934038977368684946,37396835774521933824⟩
private def g85_0 : Form := ⟨3356247353545716687539347762,21151366139977552040659255296⟩
private theorem g85_0_ticket (n : ℕ) : Ticket (value g85_0 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_0) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_1 : Form := ⟨662962440206561320999454770,4178047632588158427784544256⟩
private theorem g85_1_ticket (n : ℕ) : Ticket (value g85_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:81:9. -/
theorem pay85 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer85 n)) : Q P (buyer85 n) := by
  apply transfer inv low (by constructor <;> unfold buyer85 <;> omega) (by unfold buyer85; omega)
  intro budget
  have paid0 : Q P (value g85_0 n) :=
    cheap (x:=buyer85 n) low (g85_0_ticket n)
      (by unfold buyer85 g85_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g85_0 ⟨5787446387937752405,36472996377170786403⟩ ⟨156261052474319314907,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g85_1 n) :=
    cheap (x:=buyer85 n) low (g85_1_ticket n)
      (by unfold buyer85 g85_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g85_1 ⟨156261052474319314907,984770902183611232881⟩ ⟨1406349472268873834201,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b85 ⟨1406349472268873834201,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b85) ⟨5787446387937752405,36472996377170786403⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b85 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1)).symm.trans hi.symm)


abbrev buyer86 (n : ℕ) : ℕ := 6007079672240798098+37396835774521933824*n
private def b86 : Form := ⟨6007079672240798098,37396835774521933824⟩
private def g86_0 : Form := ⟨5898539263086563093680690,36721121770794361181700096⟩
private theorem g86_0_ticket (n : ℕ) : Ticket (value g86_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_1 : Form := ⟨637042240413348814235012914,3965881151245791007623610368⟩
private theorem g86_1_ticket (n : ℕ) : Ticket (value g86_1 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g86_1) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨5625285399519503683,35019990702432976896⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g86_2 : Form := ⟨1612513171046289185885638450,10038636664090908488047263744⟩
private theorem g86_2_ticket (n : ℕ) : Ticket (value g86_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_3 : Form := ⟨3579321010607787027255300658,22282920707136844948184236032⟩
private theorem g86_3_ticket (n : ℕ) : Ticket (value g86_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:82:9. -/
theorem pay86 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer86 n)) : Q P (buyer86 n) := by
  apply transfer inv low (by constructor <;> unfold buyer86 <;> omega) (by unfold buyer86; omega)
  intro budget
  have paid0 : Q P (value g86_0 n) :=
    cheap (x:=buyer86 n) low (g86_0_ticket n)
      (by unfold buyer86 g86_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g86_0 ⟨5858682708986914094,36472996377170786403⟩ ⟨52728144380882226868,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g86_1 n) :=
    cheap (x:=buyer86 n) low (g86_1_ticket n)
      (by unfold buyer86 g86_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g86_1 ⟨5858682708986914094,36472996377170786403⟩ ⟨17576048126960742284,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g86_2 n) :=
    cheap (x:=buyer86 n) low (g86_2_ticket n)
      (by unfold buyer86 g86_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g86_2 ⟨12812939084554381122079,79766443076872509863361⟩ ⟨17576048126960742284,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g86_3 n) :=
    cheap (x:=buyer86 n) low (g86_3_ticket n)
      (by unfold buyer86 g86_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g86_3 ⟨1423659898283820125404,8862938119652501095929⟩ ⟨12812939084554381122079,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b86 ⟨1423659898283820125404,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b86) ⟨52728144380882226868,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b86 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer87 (n : ℕ) : ℕ := 6591405231217703314+37396835774521933824*n
private def b87 : Form := ⟨6591405231217703314,37396835774521933824⟩
private def g87_0 : Form := ⟨6472306790755224987144754,36721121770794361181700096⟩
private theorem g87_0_ticket (n : ℕ) : Ticket (value g87_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_1 : Form := ⟨2945618734992600171598465330,16712190530352633711138177024⟩
private theorem g87_1_ticket (n : ℕ) : Ticket (value g87_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_2 : Form := ⟨3728048711475009592794845746,21151366139977552040659255296⟩
private theorem g87_2_ticket (n : ℕ) : Ticket (value g87_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_3 : Form := ⟨1769366868922709631011376946,10038636664090908488047263744⟩
private theorem g87_3_ticket (n : ℕ) : Ticket (value g87_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_4 : Form := ⟨3927491646656800229570679346,22282920707136844948184236032⟩
private theorem g87_4_ticket (n : ℕ) : Ticket (value g87_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:90:9. -/
theorem pay87 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer87 n)) : Q P (buyer87 n) := by
  apply transfer inv low (by constructor <;> unfold buyer87 <;> omega) (by unfold buyer87; omega)
  intro budget
  have paid0 : Q P (value g87_0 n) :=
    cheap (x:=buyer87 n) low (g87_0_ticket n)
      (by unfold buyer87 g87_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g87_0 ⟨714285919708911959,4052555153018976267⟩ ⟨173571478489265606117,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g87_1 n) :=
    cheap (x:=buyer87 n) low (g87_1_ticket n)
      (by unfold buyer87 g87_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g87_1 ⟨19285719832140622892,109418989131512359209⟩ ⟨714285919708911959,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g87_2 n) :=
    cheap (x:=buyer87 n) low (g87_2_ticket n)
      (by unfold buyer87 g87_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g87_2 ⟨19285719832140622895,109418989131512359209⟩ ⟨19285719832140622892,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g87_3 n) :=
    cheap (x:=buyer87 n) low (g87_3_ticket n)
      (by unfold buyer87 g87_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g87_3 ⟨14059289757630514088693,79766443076872509863361⟩ ⟨19285719832140622895,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g87_4 n) :=
    cheap (x:=buyer87 n) low (g87_4_ticket n)
      (by unfold buyer87 g87_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g87_4 ⟨1562143306403390455028,8862938119652501095929⟩ ⟨14059289757630514088693,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b87 ⟨1562143306403390455028,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b87) ⟨173571478489265606117,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b87 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths10
