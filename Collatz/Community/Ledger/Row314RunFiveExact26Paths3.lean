import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths3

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


abbrev buyer24 (n : ℕ) : ℕ := 28613174735159818642+37396835774521933824*n
private def b24 : Form := ⟨28613174735159818642,37396835774521933824⟩
private def g24_0 : Form := ⟨8091697101053160988896436018,10575683069988776020329627648⟩
private theorem g24_0_ticket (n : ℕ) : Ticket (value g24_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_1 : Form := ⟨18206318477369612225008993330,23795286907474746045741662208⟩
private theorem g24_1_ticket (n : ℕ) : Ticket (value g24_1 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_1) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_2 : Form := ⟨3196719842391372242536761394,4178047632588158427784544256⟩
private theorem g24_2_ticket (n : ℕ) : Ticket (value g24_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:195:8. -/
theorem pay24 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer24 n)) : Q P (buyer24 n) := by
  apply transfer inv low (by constructor <;> unfold buyer24 <;> omega) (by unfold buyer24; omega)
  intro budget
  have paid0 : Q P (value g24_0 n) :=
    cheap (x:=buyer24 n) low (g24_0_ticket n)
      (by unfold buyer24 g24_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g24_0 ⟨27906324073702457830,36472996377170786403⟩ ⟨251156916663322120472,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g24_1 n) :=
    cheap (x:=buyer24 n) low (g24_1_ticket n)
      (by unfold buyer24 g24_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g24_1 ⟨27906324073702457830,36472996377170786403⟩ ⟨753470749989966361409,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g24_2 n) :=
    cheap (x:=buyer24 n) low (g24_2_ticket n)
      (by unfold buyer24 g24_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g24_2 ⟨753470749989966361409,984770902183611232881⟩ ⟨6781236749909697252728,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b24 ⟨6781236749909697252728,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b24) ⟨251156916663322120472,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b24 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer25 (n : ℕ) : ℕ := 31826965309532797330+37396835774521933824*n
private def b25 : Form := ⟨31826965309532797330,37396835774521933824⟩
private def g25_0 : Form := ⟨31251891891945560511124018,36721121770794361181700096⟩
private theorem g25_0_ticket (n : ℕ) : Ticket (value g25_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_1 : Form := ⟨8000484324338063490899118130,9400607173323356462515224576⟩
private theorem g25_1_ticket (n : ℕ) : Ticket (value g25_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_2 : Form := ⟨2000121081084515872727617330,2350151793330839115628806144⟩
private theorem g25_2_ticket (n : ℕ) : Ticket (value g25_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_3 : Form := ⟨18001089729760642854606901810,21151366139977552040659255296⟩
private theorem g25_3_ticket (n : ℕ) : Ticket (value g25_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_4 : Form := ⟨8543485945960617604879208242,10038636664090908488047263744⟩
private theorem g25_4_ticket (n : ℕ) : Ticket (value g25_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_5 : Form := ⟨18964110991023557904566096434,22282920707136844948184236032⟩
private theorem g25_5_ticket (n : ℕ) : Ticket (value g25_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:217:8. -/
theorem pay25 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer25 n)) : Q P (buyer25 n) := by
  apply transfer inv low (by constructor <;> unfold buyer25 <;> omega) (by unfold buyer25; omega)
  intro budget
  have paid0 : Q P (value g25_0 n) :=
    cheap (x:=buyer25 n) low (g25_0_ticket n)
      (by unfold buyer25 g25_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g25_0 ⟨3448969133318396921,4052555153018976267⟩ ⟨838099499396370451742,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g25_1 n) :=
    cheap (x:=buyer25 n) low (g25_1_ticket n)
      (by unfold buyer25 g25_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g25_1 ⟨3448969133318396921,4052555153018976267⟩ ⟨1149656377772798974,1350851717672992089⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g25_2 n) :=
    cheap (x:=buyer25 n) low (g25_2_ticket n)
      (by unfold buyer25 g25_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g25_2 ⟨93122166599596716851,109418989131512359209⟩ ⟨1149656377772798974,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g25_3 n) :=
    cheap (x:=buyer25 n) low (g25_3_ticket n)
      (by unfold buyer25 g25_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g25_3 ⟨838099499396370451667,984770902183611232881⟩ ⟨93122166599596716851,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g25_4 n) :=
    cheap (x:=buyer25 n) low (g25_4_ticket n)
      (by unfold buyer25 g25_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g25_4 ⟨610974535059954059259401,717897987691852588770249⟩ ⟨838099499396370451667,984770902183611232881⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g25_5 n) :=
    cheap (x:=buyer25 n) low (g25_5_ticket n)
      (by unfold buyer25 g25_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g25_5 ⟨67886059451106006590939,79766443076872509863361⟩ ⟨610974535059954059259401,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b25 ⟨67886059451106006590939,79766443076872509863361⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b25) ⟨838099499396370451742,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b25 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer26 (n : ℕ) : ℕ := 35917244222371133842+37396835774521933824*n
private def b26 : Form := ⟨35917244222371133842,37396835774521933824⟩
private def g26_0 : Form := ⟨10157260200660343805367066418,10575683069988776020329627648⟩
private theorem g26_0_ticket (n : ℕ) : Ticket (value g26_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_1 : Form := ⟨10700652721683325161217549618,11141460353568422474092118016⟩
private theorem g26_1_ticket (n : ℕ) : Ticket (value g26_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_2 : Form := ⟨112985880833151102176047666,117640273407315333844303872⟩
private theorem g26_2_ticket (n : ℕ) : Ticket (value g26_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_3 : Form := ⟨22318198683091575738478642,23237584870580806685294592⟩
private theorem g26_3_ticket (n : ℕ) : Ticket (value g26_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_4 : Form := ⟨9641461831095560720759377714,10038636664090908488047263744⟩
private theorem g26_4_ticket (n : ℕ) : Ticket (value g26_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_5 : Form := ⟨21401305443366650320773747250,22282920707136844948184236032⟩
private theorem g26_5_ticket (n : ℕ) : Ticket (value g26_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:245:8. -/
theorem pay26 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer26 n)) : Q P (buyer26 n) := by
  apply transfer inv low (by constructor <;> unfold buyer26 <;> omega) (by unfold buyer26; omega)
  intro budget
  have paid0 : Q P (value g26_0 n) :=
    cheap (x:=buyer26 n) low (g26_0_ticket n)
      (by unfold buyer26 g26_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g26_0 ⟨105089868535855881148,109418989131512359209⟩ ⟨105089868535855881149,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g26_1 n) :=
    cheap (x:=buyer26 n) low (g26_1_ticket n)
      (by unfold buyer26 g26_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g26_1 ⟨3892217353179847450,4052555153018976267⟩ ⟨105089868535855881148,109418989131512359209⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g26_2 n) :=
    cheap (x:=buyer26 n) low (g26_2_ticket n)
      (by unfold buyer26 g26_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g26_2 ⟨689494627463750436031964,717897987691852588770249⟩ ⟨3892217353179847450,4052555153018976267⟩
    66 66 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g26_3 n) :=
    cheap (x:=buyer26 n) low (g26_3_ticket n)
      (by unfold buyer26 g26_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g26_3 ⟨11676652059539542349,12157665459056928801⟩ ⟨689494627463750436031964,717897987691852588770249⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g26_4 n) :=
    cheap (x:=buyer26 n) low (g26_4_ticket n)
      (by unfold buyer26 g26_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g26_4 ⟨76610514162638937350683,79766443076872509863361⟩ ⟨11676652059539542349,12157665459056928801⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g26_5 n) :=
    cheap (x:=buyer26 n) low (g26_5_ticket n)
      (by unfold buyer26 g26_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g26_5 ⟨8512279351404326373028,8862938119652501095929⟩ ⟨76610514162638937350683,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b26 ⟨8512279351404326373028,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b26) ⟨105089868535855881149,109418989131512359209⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b26 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer27 (n : ℕ) : ℕ := 565547904268368274+74793671549043867648*n
private def b27 : Form := ⟨565547904268368274,74793671549043867648⟩
private def g27_0 : Form := ⟨555329161672149210796594,73442243541588722363400192⟩
private theorem g27_0_ticket (n : ℕ) : Ticket (value g27_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_1 : Form := ⟨142164265388070198015297586,18801214346646712925030449152⟩
private theorem g27_1_ticket (n : ℕ) : Ticket (value g27_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_2 : Form := ⟨37953277393030947713917234,5019318332045454244023631872⟩
private theorem g27_2_ticket (n : ℕ) : Ticket (value g27_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_3 : Form := ⟨29987774730296057452971826,3965881151245791007623610368⟩
private theorem g27_3_ticket (n : ℕ) : Ticket (value g27_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_4 : Form := ⟨252736471801013685914997298,33424381060705267422276354048⟩
private theorem g27_4_ticket (n : ℕ) : Ticket (value g27_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_5 : Form := ⟨2811353880965255382601522,371801357929292906964713472⟩
private theorem g27_5_ticket (n : ℕ) : Ticket (value g27_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g27_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨24825148061162942,3283124128353091584⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g27_6 : Form := ⟨151813109572123790652198706,20077273328181816976094527488⟩
private theorem g27_6_ticket (n : ℕ) : Ticket (value g27_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_7 : Form := ⟨336981962401351580693336626,44565841414273689896368472064⟩
private theorem g27_7_ticket (n : ℕ) : Ticket (value g27_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3:9. -/
theorem pay27 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer27 n)) : Q P (buyer27 n) := by
  apply transfer inv low (by constructor <;> unfold buyer27 <;> omega) (by unfold buyer27; omega)
  intro budget
  have paid0 : Q P (value g27_0 n) :=
    cheap (x:=buyer27 n) low (g27_0_ticket n)
      (by unfold buyer27 g27_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g27_0 ⟨91929465137394671,12157665459056928801⟩ ⟨22338860028386905133,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g27_1 n) :=
    cheap (x:=buyer27 n) low (g27_1_ticket n)
      (by unfold buyer27 g27_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g27_1 ⟨91929465137394671,12157665459056928801⟩ ⟨30643155045798224,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g27_2 n) :=
    cheap (x:=buyer27 n) low (g27_2_ticket n)
      (by unfold buyer27 g27_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g27_2 ⟨603149220766446436052,79766443076872509863361⟩ ⟨30643155045798224,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g27_3 n) :=
    cheap (x:=buyer27 n) low (g27_3_ticket n)
      (by unfold buyer27 g27_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g27_3 ⟨2482095558709656119,328256967394537077627⟩ ⟨603149220766446436052,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g27_4 n) :=
    cheap (x:=buyer27 n) low (g27_4_ticket n)
      (by unfold buyer27 g27_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g27_4 ⟨2482095558709656119,328256967394537077627⟩ ⟨2482095558709656116,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g27_5 n) :=
    cheap (x:=buyer27 n) low (g27_5_ticket n)
      (by unfold buyer27 g27_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g27_5 ⟨7446286676128968341,984770902183611232881⟩ ⟨2482095558709656116,328256967394537077627⟩
    74 74 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g27_6 n) :=
    cheap (x:=buyer27 n) low (g27_6_ticket n)
      (by unfold buyer27 g27_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g27_6 ⟨603149220766446435238,79766443076872509863361⟩ ⟨7446286676128968341,984770902183611232881⟩
    75 75 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g27_7 n) :=
    cheap (x:=buyer27 n) low (g27_7_ticket n)
      (by unfold buyer27 g27_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g27_7 ⟨201049740255482146172,26588814358957503287787⟩ ⟨603149220766446435238,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b27 ⟨201049740255482146172,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b27) ⟨22338860028386905133,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b27 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer28 (n : ℕ) : ℕ := 7869617391479683474+74793671549043867648*n
private def b28 : Form := ⟨7869617391479683474,74793671549043867648⟩
private def g28_0 : Form := ⟨7727423257530422879097394,73442243541588722363400192⟩
private theorem g28_0_ticket (n : ℕ) : Ticket (value g28_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_1 : Form := ⟨2112484333027379354723929906,20077273328181816976094527488⟩
private theorem g28_1_ticket (n : ℕ) : Ticket (value g28_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_2 : Form := ⟨4689114913014016609635570226,44565841414273689896368472064⟩
private theorem g28_2_ticket (n : ℕ) : Ticket (value g28_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:53:9. -/
theorem pay28 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer28 n)) : Q P (buyer28 n) := by
  apply transfer inv low (by constructor <;> unfold buyer28 <;> omega) (by unfold buyer28; omega)
  intro budget
  have paid0 : Q P (value g28_0 n) :=
    cheap (x:=buyer28 n) low (g28_0_ticket n)
      (by unfold buyer28 g28_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g28_0 ⟨11512813343610805868,109418989131512359209⟩ ⟨11512813343610805871,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g28_1 n) :=
    cheap (x:=buyer28 n) low (g28_1_ticket n)
      (by unfold buyer28 g28_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g28_1 ⟨2797613642497425825527,26588814358957503287787⟩ ⟨11512813343610805868,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g28_2 n) :=
    cheap (x:=buyer28 n) low (g28_2_ticket n)
      (by unfold buyer28 g28_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g28_2 ⟨932537880832475275541,8862938119652501095929⟩ ⟨2797613642497425825527,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b28 ⟨932537880832475275541,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b28) ⟨11512813343610805871,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b28 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer29 (n : ℕ) : ℕ := 9914756847898851730+74793671549043867648*n
private def b29 : Form := ⟨9914756847898851730,74793671549043867648⟩
private def g29_0 : Form := ⟨9735609604370739506221618,73442243541588722363400192⟩
private theorem g29_0_ticket (n : ℕ) : Ticket (value g29_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_1 : Form := ⟨2492316058718909313644103730,18801214346646712925030449152⟩
private theorem g29_1_ticket (n : ℕ) : Ticket (value g29_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_2 : Form := ⟨3154337511816119600804995378,23795286907474746045741662208⟩
private theorem g29_2_ticket (n : ℕ) : Ticket (value g29_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_3 : Form := ⟨2365753133862089700662462770,17846465180606059534306246656⟩
private theorem g29_3_ticket (n : ℕ) : Ticket (value g29_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_4 : Form := ⟨138462003262161628570978354,1044511908147039606946136064⟩
private theorem g29_4_ticket (n : ℕ) : Ticket (value g29_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:67:9. -/
theorem pay29 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer29 n)) : Q P (buyer29 n) := by
  apply transfer inv low (by constructor <;> unfold buyer29 <;> omega) (by unfold buyer29; omega)
  intro budget
  have paid0 : Q P (value g29_0 n) :=
    cheap (x:=buyer29 n) low (g29_0_ticket n)
      (by unfold buyer29 g29_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g29_0 ⟨537212549173170257,4052555153018976267⟩ ⟨14504738827675596943,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g29_1 n) :=
    cheap (x:=buyer29 n) low (g29_1_ticket n)
      (by unfold buyer29 g29_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g29_1 ⟨537212549173170257,4052555153018976267⟩ ⟨1611637647519510773,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g29_2 n) :=
    cheap (x:=buyer29 n) low (g29_2_ticket n)
      (by unfold buyer29 g29_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g29_2 ⟨43514216483026790825,328256967394537077627⟩ ⟨1611637647519510773,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g29_3 n) :=
    cheap (x:=buyer29 n) low (g29_3_ticket n)
      (by unfold buyer29 g29_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g29_3 ⟨130542649449080372477,984770902183611232881⟩ ⟨43514216483026790825,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g29_4 n) :=
    cheap (x:=buyer29 n) low (g29_4_ticket n)
      (by unfold buyer29 g29_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g29_4 ⟨130542649449080372477,984770902183611232881⟩ ⟨10573954605375510171437,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b29 ⟨10573954605375510171437,79766443076872509863361⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b29) ⟨14504738827675596943,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b29 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer30 (n : ℕ) : ℕ := 45266453166001617298+74793671549043867648*n
private def b30 : Form := ⟨45266453166001617298,74793671549043867648⟩
private def g30_0 : Form := ⟨12801180968157537810449473330,21151366139977552040659255296⟩
private theorem g30_0_ticket (n : ℕ) : Ticket (value g30_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_1 : Form := ⟨13486017810075430779740579122,22282920707136844948184236032⟩
private theorem g30_1_ticket (n : ℕ) : Ticket (value g30_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_2 : Form := ⟨142395949184979935637123634,235280546814630667688607744⟩
private theorem g30_2_ticket (n : ℕ) : Ticket (value g30_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_3 : Form := ⟨28127594900736777409802290,46475169741161613370589184⟩
private theorem g30_3_ticket (n : ℕ) : Ticket (value g30_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_4 : Form := ⟨12151120997118287842771193650,20077273328181816976094527488⟩
private theorem g30_4_ticket (n : ℕ) : Ticket (value g30_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_5 : Form := ⟨26972035620150861557819806258,44565841414273689896368472064⟩
private theorem g30_5_ticket (n : ℕ) : Ticket (value g30_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:309:9. -/
theorem pay30 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer30 n)) : Q P (buyer30 n) := by
  apply transfer inv low (by constructor <;> unfold buyer30 <;> omega) (by unfold buyer30; omega)
  intro budget
  have paid0 : Q P (value g30_0 n) :=
    cheap (x:=buyer30 n) low (g30_0_ticket n)
      (by unfold buyer30 g30_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g30_0 ⟨596000771184302869277,984770902183611232881⟩ ⟨198666923728100956427,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g30_1 n) :=
    cheap (x:=buyer30 n) low (g30_1_ticket n)
      (by unfold buyer30 g30_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g30_1 ⟨22074102636455661826,36472996377170786403⟩ ⟨596000771184302869277,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g30_2 n) :=
    cheap (x:=buyer30 n) low (g30_2_ticket n)
      (by unfold buyer30 g30_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g30_2 ⟨144828187397785597204088,239299329230617529590083⟩ ⟨22074102636455661826,36472996377170786403⟩
    67 67 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g30_3 n) :=
    cheap (x:=buyer30 n) low (g30_3_ticket n)
      (by unfold buyer30 g30_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g30_3 ⟨22074102636455661824,36472996377170786403⟩ ⟨144828187397785597204088,239299329230617529590083⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g30_4 n) :=
    cheap (x:=buyer30 n) low (g30_4_ticket n)
      (by unfold buyer30 g30_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g30_4 ⟨48276062465928532408262,79766443076872509863361⟩ ⟨22074102636455661824,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g30_5 n) :=
    cheap (x:=buyer30 n) low (g30_5_ticket n)
      (by unfold buyer30 g30_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g30_5 ⟨1788002313552908607835,2954312706550833698643⟩ ⟨48276062465928532408262,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b30 ⟨1788002313552908607835,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b30) ⟨198666923728100956427,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b30 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer31 (n : ℕ) : ℕ := 47311592622420785554+74793671549043867648*n
private def b31 : Form := ⟨47311592622420785554,74793671549043867648⟩
private def g31_0 : Form := ⟨46456731375165100687921714,73442243541588722363400192⟩
private theorem g31_0_ticket (n : ℕ) : Ticket (value g31_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_1 : Form := ⟨11892923232042265776159328306,18801214346646712925030449152⟩
private theorem g31_1_ticket (n : ℕ) : Ticket (value g31_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_2 : Form := ⟨15051980965553492623675826482,23795286907474746045741662208⟩
private theorem g31_2_ticket (n : ℕ) : Ticket (value g31_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_3 : Form := ⟨88195200970039995841892146,139425509223484840111767552⟩
private theorem g31_3_ticket (n : ℕ) : Ticket (value g31_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_4 : Form := ⟨47571692928169063107684766258,75204857386586851700121796608⟩
private theorem g31_4_ticket (n : ℕ) : Ticket (value g31_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:323:9. -/
theorem pay31 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer31 n)) : Q P (buyer31 n) := by
  apply transfer inv low (by constructor <;> unfold buyer31 <;> omega) (by unfold buyer31; omega)
  intro budget
  have paid0 : Q P (value g31_0 n) :=
    cheap (x:=buyer31 n) low (g31_0_ticket n)
      (by unfold buyer31 g31_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g31_0 ⟨7690470377047975172,12157665459056928801⟩ ⟨207642700180295329643,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g31_1 n) :=
    cheap (x:=buyer31 n) low (g31_1_ticket n)
      (by unfold buyer31 g31_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g31_1 ⟨7690470377047975172,12157665459056928801⟩ ⟨2563490125682658391,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g31_2 n) :=
    cheap (x:=buyer31 n) low (g31_2_ticket n)
      (by unfold buyer31 g31_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g31_2 ⟨69214233393431776546,109418989131512359209⟩ ⟨2563490125682658391,4052555153018976267⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g31_3 n) :=
    cheap (x:=buyer31 n) low (g31_3_ticket n)
      (by unfold buyer31 g31_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g31_3 ⟨69214233393431776547,109418989131512359209⟩ ⟨69214233393431776546,109418989131512359209⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g31_4 n) :=
    cheap (x:=buyer31 n) low (g31_4_ticket n)
      (by unfold buyer31 g31_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g31_4 ⟨16819058714603921701039,26588814358957503287787⟩ ⟨69214233393431776547,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b31 ⟨16819058714603921701039,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b31) ⟨207642700180295329643,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b31 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths3
