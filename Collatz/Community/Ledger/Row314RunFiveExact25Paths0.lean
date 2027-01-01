import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths0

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


abbrev buyer0 (n : ℕ) : ℕ := 455986861960198546+584325558976905216*n
private def b0 : Form := ⟨455986861960198546,584325558976905216⟩
private def g0_0 : Form := ⟨447747750234275105772082,573767527668661893464064⟩
private theorem g0_0_ticket (n : ℕ) : Ticket (value g0_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_1 : Form := ⟨171935136089961640672137778,220326730624766167090200576⟩
private theorem g0_1_ticket (n : ℕ) : Ticket (value g0_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_2 : Form := ⟨275406842745663653430595378,352920820221946001532911616⟩
private theorem g0_2_ticket (n : ℕ) : Ticket (value g0_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g0_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨2431929930454392374,3116402981210161152⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g0_3 : Form := ⟨25471872013327650465933106,32640997129594987717066752⟩
private theorem g0_3_ticket (n : ℕ) : Ticket (value g0_3 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_4 : Form := ⟨64475676033735615241892914,82622523984287312658825216⟩
private theorem g0_4_ticket (n : ℕ) : Ticket (value g0_4 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_5 : Form := ⟨12735936006663825232966450,16320498564797493858533376⟩
private theorem g0_5_ticket (n : ℕ) : Ticket (value g0_5 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:6:3. -/
theorem pay0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer0 n)) : Q P (buyer0 n) := by
  apply transfer inv low (by constructor <;> unfold buyer0 <;> omega) (by unfold buyer0; omega)
  intro budget
  have paid0 : Q P (value g0_0 n) :=
    cheap (x:=buyer0 n) low (g0_0_ticket n)
      (by unfold buyer0 g0_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g0_0 ⟨3162469754671114571,4052555153018976267⟩ ⟨28462227792040031336,36472996377170786403⟩
    71 71 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g0_1 n) :=
    cheap (x:=buyer0 n) low (g0_1_ticket n)
      (by unfold buyer0 g0_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g0_1 ⟨768480150385080840185,984770902183611232881⟩ ⟨3162469754671114571,4052555153018976267⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g0_2 n) :=
    cheap (x:=buyer0 n) low (g0_2_ticket n)
      (by unfold buyer0 g0_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g0_2 ⟨9487409264013343706,12157665459056928801⟩ ⟨768480150385080840185,984770902183611232881⟩
    66 66 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g0_3 n) :=
    cheap (x:=buyer0 n) low (g0_3_ticket n)
      (by unfold buyer0 g0_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g0_3 ⟨9487409264013343706,12157665459056928801⟩ ⟨20748964060397182681549,26588814358957503287787⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g0_4 n) :=
    cheap (x:=buyer0 n) low (g0_4_ticket n)
      (by unfold buyer0 g0_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g0_4 ⟨20748964060397182681549,26588814358957503287787⟩ ⟨62246892181191548044643,79766443076872509863361⟩
    75 75 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g0_5 n) :=
    cheap (x:=buyer0 n) low (g0_5_ticket n)
      (by unfold buyer0 g0_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g0_5 ⟨85386683376120094006,109418989131512359209⟩ ⟨62246892181191548044643,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b0 ⟨85386683376120094006,109418989131512359209⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b0) ⟨28462227792040031336,36472996377170786403⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b0 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer1 (n : ℕ) : ℕ := 309905472215972242+1168651117953810432*n
private def b1 : Form := ⟨309905472215972242,1168651117953810432⟩
private def g1_0 : Form := ⟨304305868317109632406066,1147535055337323786928128⟩
private theorem g1_0_ticket (n : ℕ) : Ticket (value g1_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_1 : Form := ⟨83189616751189845909688114,313707395752840890251476992⟩
private theorem g1_1_ticket (n : ℕ) : Ticket (value g1_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_2 : Form := ⟨184657309129908304680358450,696341272098026404630757376⟩
private theorem g1_2_ticket (n : ℕ) : Ticket (value g1_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4:4. -/
theorem pay1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer1 n)) : Q P (buyer1 n) := by
  apply transfer inv low (by constructor <;> unfold buyer1 <;> omega) (by unfold buyer1; omega)
  intro budget
  have paid0 : Q P (value g1_0 n) :=
    cheap (x:=buyer1 n) low (g1_0_ticket n)
      (by unfold buyer1 g1_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g1_0 ⟨358221827736061751,1350851717672992089⟩ ⟨1074665483208185263,4052555153018976267⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g1_1 n) :=
    cheap (x:=buyer1 n) low (g1_1_ticket n)
      (by unfold buyer1 g1_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g1_1 ⟨261143712419589016328,984770902183611232881⟩ ⟨358221827736061751,1350851717672992089⟩
    69 69 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g1_2 n) :=
    cheap (x:=buyer1 n) low (g1_2_ticket n)
      (by unfold buyer1 g1_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g1_2 ⟨29015968046621002102,109418989131512359209⟩ ⟨261143712419589016328,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b1 ⟨29015968046621002102,109418989131512359209⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b1) ⟨1074665483208185263,4052555153018976267⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b1 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer2 (n : ℕ) : ℕ := 17742692727519634+2337302235907620864*n
private def b2 : Form := ⟨17742692727519634,2337302235907620864⟩
private def g2_0 : Form := ⟨5017566091040262413918002,660980191874298501270601728⟩
private theorem g2_0_ticket (n : ℕ) : Ticket (value g2_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_1 : Form := ⟨5285995552700852592010546,696341272098026404630757376⟩
private theorem g2_1_ticket (n : ℕ) : Ticket (value g2_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_2 : Form := ⟨1982248332262819257415474,261127977036759901736534016⟩
private theorem g2_2_ticket (n : ℕ) : Ticket (value g2_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_3 : Form := ⟨165187361021901598347058,21760664753063325144711168⟩
private theorem g2_3_ticket (n : ℕ) : Ticket (value g2_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_4 : Form := ⟨991124166131409678133042,130563988518379950868267008⟩
private theorem g2_4_ticket (n : ℕ) : Ticket (value g2_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_5 : Form := ⟨2508783045520130747774002,330490095937149250635300864⟩
private theorem g2_5_ticket (n : ℕ) : Ticket (value g2_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_6 : Form := ⟨495562083065704839066418,65281994259189975434133504⟩
private theorem g2_6_ticket (n : ℕ) : Ticket (value g2_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:0:5. -/
theorem pay2 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer2 n)) : Q P (buyer2 n) := by
  apply transfer inv low (by constructor <;> unfold buyer2 <;> omega) (by unfold buyer2; omega)
  intro budget
  have paid0 : Q P (value g2_0 n) :=
    cheap (x:=buyer2 n) low (g2_0_ticket n)
      (by unfold buyer2 g2_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g2_0 ⟨830610381871456145,109418989131512359209⟩ ⟨276870127290485384,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g2_1 n) :=
    cheap (x:=buyer2 n) low (g2_1_ticket n)
      (by unfold buyer2 g2_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g2_1 ⟨3418149719635622,450283905890997363⟩ ⟨830610381871456145,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g2_2 n) :=
    cheap (x:=buyer2 n) low (g2_2_ticket n)
      (by unfold buyer2 g2_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g2_2 ⟨3418149719635622,450283905890997363⟩ ⟨30763347476720591,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g2_3 n) :=
    cheap (x:=buyer2 n) low (g2_3_ticket n)
      (by unfold buyer2 g2_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g2_3 ⟨10254449158906864,1350851717672992089⟩ ⟨30763347476720591,4052555153018976267⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g2_4 n) :=
    cheap (x:=buyer2 n) low (g2_4_ticket n)
      (by unfold buyer2 g2_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g2_4 ⟨10254449158906864,1350851717672992089⟩ ⟨605514968384291411782,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g2_5 n) :=
    cheap (x:=buyer2 n) low (g2_5_ticket n)
      (by unfold buyer2 g2_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g2_5 ⟨605514968384291411782,79766443076872509863361⟩ ⟨201838322794763803927,26588814358957503287787⟩
    77 77 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g2_6 n) :=
    cheap (x:=buyer2 n) low (g2_6_ticket n)
      (by unfold buyer2 g2_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g2_6 ⟨830610381871456150,109418989131512359209⟩ ⟨201838322794763803927,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b2 ⟨830610381871456150,109418989131512359209⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b2) ⟨276870127290485384,36472996377170786403⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b2 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer3 (n : ℕ) : ℕ := 602068251704424850+2337302235907620864*n
private def b3 : Form := ⟨602068251704424850,2337302235907620864⟩
private def g3_0 : Form := ⟨591189632151440579138098,2295070110674647573856256⟩
private theorem g3_0_ticket (n : ℕ) : Ticket (value g3_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_1 : Form := ⟨161616465689400068472557362,627414791505681780502953984⟩
private theorem g3_1_ticket (n : ℕ) : Ticket (value g3_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_2 : Form := ⟨358742627154414905838047794,1392682544196052809261514752⟩
private theorem g3_2_ticket (n : ℕ) : Ticket (value g3_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:8:5. -/
theorem pay3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer3 n)) : Q P (buyer3 n) := by
  apply transfer inv low (by constructor <;> unfold buyer3 <;> omega) (by unfold buyer3; omega)
  intro budget
  have paid0 : Q P (value g3_0 n) :=
    cheap (x:=buyer3 n) low (g3_0_ticket n)
      (by unfold buyer3 g3_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g3_0 ⟨1043902135731464660,4052555153018976267⟩ ⟨28185357664749545954,109418989131512359209⟩
    73 73 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g3_1 n) :=
    cheap (x:=buyer3 n) low (g3_1_ticket n)
      (by unfold buyer3 g3_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g3_1 ⟨2283013970844713210468,8862938119652501095929⟩ ⟨1043902135731464660,4052555153018976267⟩
    70 70 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g3_2 n) :=
    cheap (x:=buyer3 n) low (g3_2_ticket n)
      (by unfold buyer3 g3_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g3_2 ⟨9395119221583181984,36472996377170786403⟩ ⟨2283013970844713210468,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b3 ⟨9395119221583181984,36472996377170786403⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b3) ⟨28185357664749545954,109418989131512359209⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b3 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer4 (n : ℕ) : ℕ := 675108946576538002+2337302235907620864*n
private def b4 : Form := ⟨675108946576538002,2337302235907620864⟩
private def g4_0 : Form := ⟨190918245055686715896274738,660980191874298501270601728⟩
private theorem g4_0_ticket (n : ℕ) : Ticket (value g4_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_1 : Form := ⟨56568368905388656558695730,195845982777569926302400512⟩
private theorem g4_1_ticket (n : ℕ) : Ticket (value g4_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_2 : Form := ⟨572754735167060147776708402,1982940575622895503811805184⟩
private theorem g4_2_ticket (n : ℕ) : Ticket (value g4_2 n) := by
  let r := Row314JointInterior.b41472_15538[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_2) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_3 : Form := ⟨75424491873851542092253234,261127977036759901736534016⟩
private theorem g4_3_ticket (n : ℕ) : Ticket (value g4_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:9:5. -/
theorem pay4 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer4 n)) : Q P (buyer4 n) := by
  apply transfer inv low (by constructor <;> unfold buyer4 <;> omega) (by unfold buyer4; omega)
  intro budget
  have paid0 : Q P (value g4_0 n) :=
    cheap (x:=buyer4 n) low (g4_0_ticket n)
      (by unfold buyer4 g4_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g4_0 ⟨94814103225327921512,328256967394537077627⟩ ⟨3511633452789923020,12157665459056928801⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g4_1 n) :=
    cheap (x:=buyer4 n) low (g4_1_ticket n)
      (by unfold buyer4 g4_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g4_1 ⟨390181494754435891,1350851717672992089⟩ ⟨94814103225327921512,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g4_2 n) :=
    cheap (x:=buyer4 n) low (g4_2_ticket n)
      (by unfold buyer4 g4_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g4_2 ⟨390181494754435891,1350851717672992089⟩ ⟨94814103225327921503,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g4_3 n) :=
    cheap (x:=buyer4 n) low (g4_3_ticket n)
      (by unfold buyer4 g4_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g4_3 ⟨94814103225327921503,328256967394537077627⟩ ⟨94814103225327921532,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b4 ⟨94814103225327921532,328256967394537077627⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b4) ⟨3511633452789923020,12157665459056928801⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b4 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer5 (n : ℕ) : ℕ := 1697678674786122130+2337302235907620864*n
private def b5 : Form := ⟨1697678674786122130,2337302235907620864⟩
private def g5_0 : Form := ⟨1138007890964603994467650354,1566767862220559410419204096⟩
private theorem g5_0_ticket (n : ℕ) : Ticket (value g5_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_1 : Form := ⟨569003945482301997233825074,783383931110279705209602048⟩
private theorem g5_1_ticket (n : ℕ) : Ticket (value g5_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_2 : Form := ⟨189667981827433999101986866,261127977036759901736534016⟩
private theorem g5_2_ticket (n : ℕ) : Ticket (value g5_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:23:5. -/
theorem pay5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer5 n)) : Q P (buyer5 n) := by
  apply transfer inv low (by constructor <;> unfold buyer5 <;> omega) (by unfold buyer5; omega)
  intro budget
  have paid0 : Q P (value g5_0 n) :=
    cheap (x:=buyer5 n) low (g5_0_ticket n)
      (by unfold buyer5 g5_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g5_0 ⟨981179121236369930,1350851717672992089⟩ ⟨6437516214431823109172,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g5_1 n) :=
    cheap (x:=buyer5 n) low (g5_1_ticket n)
      (by unfold buyer5 g5_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g5_1 ⟨6437516214431823109172,8862938119652501095929⟩ ⟨8830612091127329369,12157665459056928801⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g5_2 n) :=
    cheap (x:=buyer5 n) low (g5_2_ticket n)
      (by unfold buyer5 g5_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g5_2 ⟨8830612091127329369,12157665459056928801⟩ ⟨238426526460437892994,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b5 ⟨238426526460437892994,328256967394537077627⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b5) ⟨981179121236369930,1350851717672992089⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b5 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer6 (n : ℕ) : ℕ := 163824082471745938+4674604471815241728*n
private def b6 : Form := ⟨163824082471745938,4674604471815241728⟩
private def g6_0 : Form := ⟨160863986399944159040050,4590140221349295147712512⟩
private theorem g6_0_ticket (n : ℕ) : Ticket (value g6_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_1 : Form := ⟨41181180518385704765622322,1175075896665419557814403072⟩
private theorem g6_1_ticket (n : ℕ) : Ticket (value g6_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_2 : Form := ⟨52119931593581908318167346,1487205431717171627858853888⟩
private theorem g6_2_ticket (n : ℕ) : Ticket (value g6_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_3 : Form := ⟨10295295129596426337215794,293768974166354889453600768⟩
private theorem g6_3_ticket (n : ℕ) : Ticket (value g6_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_4 : Form := ⟨305390224181143994093362,8714094326467802506985472⟩
private theorem g6_4_ticket (n : ℕ) : Ticket (value g6_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_5 : Form := ⟨39089948695186431297341746,1115404073787878720894140416⟩
private theorem g6_5_ticket (n : ℕ) : Ticket (value g6_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_6 : Form := ⟨2287843362132539188840498,65281994259189975434133504⟩
private theorem g6_6_ticket (n : ℕ) : Ticket (value g6_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2:6. -/
theorem pay6 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer6 n)) : Q P (buyer6 n) := by
  apply transfer inv low (by constructor <;> unfold buyer6 <;> omega) (by unfold buyer6; omega)
  intro budget
  have paid0 : Q P (value g6_0 n) :=
    cheap (x:=buyer6 n) low (g6_0_ticket n)
      (by unfold buyer6 g6_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g6_0 ⟨1278216200431829744,36472996377170786403⟩ ⟨1278216200431829767,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g6_1 n) :=
    cheap (x:=buyer6 n) low (g6_1_ticket n)
      (by unfold buyer6 g6_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g6_1 ⟨1278216200431829744,36472996377170786403⟩ ⟨142024022270203310,4052555153018976267⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g6_2 n) :=
    cheap (x:=buyer6 n) low (g6_2_ticket n)
      (by unfold buyer6 g6_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g6_2 ⟨11503945803886467826,328256967394537077627⟩ ⟨142024022270203310,4052555153018976267⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g6_3 n) :=
    cheap (x:=buyer6 n) low (g6_3_ticket n)
      (by unfold buyer6 g6_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g6_3 ⟨11503945803886467826,328256967394537077627⟩ ⟨11503945803886467824,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g6_4 n) :=
    cheap (x:=buyer6 n) low (g6_4_ticket n)
      (by unfold buyer6 g6_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g6_4 ⟨3834648601295489279,109418989131512359209⟩ ⟨11503945803886467824,328256967394537077627⟩
    67 67 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g6_5 n) :=
    cheap (x:=buyer6 n) low (g6_5_ticket n)
      (by unfold buyer6 g6_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g6_5 ⟨11503945803886467839,328256967394537077627⟩ ⟨3834648601295489279,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g6_6 n) :=
    cheap (x:=buyer6 n) low (g6_6_ticket n)
      (by unfold buyer6 g6_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g6_6 ⟨11503945803886467839,328256967394537077627⟩ ⟨34511837411659403702,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b6 ⟨34511837411659403702,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b6) ⟨1278216200431829767,36472996377170786403⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b6 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer7 (n : ℕ) : ℕ := 821190336320764306+4674604471815241728*n
private def b7 : Form := ⟨821190336320764306,4674604471815241728⟩
private def g7_0 : Form := ⟨806352455027188789187122,4590140221349295147712512⟩
private theorem g7_0_ticket (n : ℕ) : Ticket (value g7_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_1 : Form := ⟨206426228486960330083272754,1175075896665419557814403072⟩
private theorem g7_1_ticket (n : ℕ) : Ticket (value g7_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_2 : Form := ⟨55109150598264433899544882,313707395752840890251476992⟩
private theorem g7_2_ticket (n : ℕ) : Ticket (value g7_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_3 : Form := ⟨43543032571468194686060338,247867571952861937976475648⟩
private theorem g7_3_ticket (n : ℕ) : Ticket (value g7_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_4 : Form := ⟨366979961754596142924730930,2089023816294079213892272128⟩
private theorem g7_4_ticket (n : ℕ) : Ticket (value g7_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_5 : Form := ⟨87086065142936389349707570,495735143905723875952951296⟩
private theorem g7_5_ticket (n : ℕ) : Ticket (value g7_5 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g7_5) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨768997626330555715,4377498837804122112⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g7_6 : Form := ⟨183489980877298070983950130,1044511908147039606946136064⟩
private theorem g7_6_ticket (n : ℕ) : Ticket (value g7_6 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_7 : Form := ⟨77409835682610123696353842,440653461249532334180401152⟩
private theorem g7_7_ticket (n : ℕ) : Ticket (value g7_7 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_8 : Form := ⟨366979961754596141950191922,2089023816294079213892272128⟩
private theorem g7_8_ticket (n : ℕ) : Ticket (value g7_8 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_8) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_9 : Form := ⟨261258195428809168485818674,1487205431717171627858853888⟩
private theorem g7_9_ticket (n : ℕ) : Ticket (value g7_9 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_9) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_10 : Form := ⟨464459014095660744480465202,2643920767497194005082406912⟩
private theorem g7_10_ticket (n : ℕ) : Ticket (value g7_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_11 : Form := ⟨91744990438649035950786610,522255954073519803473068032⟩
private theorem g7_11_ticket (n : ℕ) : Ticket (value g7_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:11:6. -/
theorem pay7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer7 n)) : Q P (buyer7 n) := by
  apply transfer inv low (by constructor <;> unfold buyer7 <;> omega) (by unfold buyer7; omega)
  intro budget
  have paid0 : Q P (value g7_0 n) :=
    cheap (x:=buyer7 n) low (g7_0_ticket n)
      (by unfold buyer7 g7_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g7_0 ⟨2135743771990490527,12157665459056928801⟩ ⟨711914590663496845,4052555153018976267⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g7_1 n) :=
    cheap (x:=buyer7 n) low (g7_1_ticket n)
      (by unfold buyer7 g7_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g7_1 ⟨2135743771990490527,12157665459056928801⟩ ⟨79101621184832984,450283905890997363⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g7_2 n) :=
    cheap (x:=buyer7 n) low (g7_2_ticket n)
      (by unfold buyer7 g7_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g7_2 ⟨1556957209781067595550,8862938119652501095929⟩ ⟨79101621184832984,450283905890997363⟩
    69 69 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g7_3 n) :=
    cheap (x:=buyer7 n) low (g7_3_ticket n)
      (by unfold buyer7 g7_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g7_3 ⟨2135743771990490531,12157665459056928801⟩ ⟨1556957209781067595550,8862938119652501095929⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g7_4 n) :=
    cheap (x:=buyer7 n) low (g7_4_ticket n)
      (by unfold buyer7 g7_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g7_4 ⟨2135743771990490531,12157665459056928801⟩ ⟨19221693947914414763,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g7_5 n) :=
    cheap (x:=buyer7 n) low (g7_5_ticket n)
      (by unfold buyer7 g7_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g7_5 ⟨711914590663496843,4052555153018976267⟩ ⟨19221693947914414763,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g7_6 n) :=
    cheap (x:=buyer7 n) low (g7_6_ticket n)
      (by unfold buyer7 g7_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g7_6 ⟨711914590663496843,4052555153018976267⟩ ⟨126113533992266474929379,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g7_7 n) :=
    cheap (x:=buyer7 n) low (g7_7_ticket n)
      (by unfold buyer7 g7_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g7_7 ⟨126113533992266474929379,717897987691852588770249⟩ ⟨2135743771990490524,12157665459056928801⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g7_8 n) :=
    cheap (x:=buyer7 n) low (g7_8_ticket n)
      (by unfold buyer7 g7_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g7_8 ⟨237304863554498948,1350851717672992089⟩ ⟨2135743771990490524,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g7_9 n) :=
    cheap (x:=buyer7 n) low (g7_9_ticket n)
      (by unfold buyer7 g7_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g7_9 ⟨237304863554498948,1350851717672992089⟩ ⟨79101621184832983,450283905890997363⟩
    76 76 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g7_10 n) :=
    cheap (x:=buyer7 n) low (g7_10_ticket n)
      (by unfold buyer7 g7_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g7_10 ⟨79101621184832983,450283905890997363⟩ ⟨6407231315971471603,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g7_11 n) :=
    cheap (x:=buyer7 n) low (g7_11_ticket n)
      (by unfold buyer7 g7_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g7_11 ⟨6407231315971471603,36472996377170786403⟩ ⟨1556957209781067599933,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b7 ⟨1556957209781067599933,8862938119652501095929⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b7) ⟨711914590663496845,4052555153018976267⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b7 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths0
