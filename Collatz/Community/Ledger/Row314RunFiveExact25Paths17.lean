import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths17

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


abbrev buyer136 (n : ℕ) : ℕ := 36830252908272548242+74793671549043867648*n
private def b136 : Form := ⟨36830252908272548242,74793671549043867648⟩
private def g136_0 : Form := ⟨36164776347608477973910066,73442243541588722363400192⟩
private theorem g136_0_ticket (n : ℕ) : Ticket (value g136_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_1 : Form := ⟨9258182744987770361372346418,18801214346646712925030449152⟩
private theorem g136_1_ticket (n : ℕ) : Ticket (value g136_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_2 : Form := ⟨20830911176222483312813126194,42302732279955104081318510592⟩
private theorem g136_2_ticket (n : ℕ) : Ticket (value g136_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_3 : Form := ⟨25025318889257027529914766130,50820598111960224220739272704⟩
private theorem g136_3_ticket (n : ℕ) : Ticket (value g136_3 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_383[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g136_3) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_383 (List.getElem_mem (by decide +kernel))
    ⟨883926069798541158390,1795048117177052823552⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g136_4 : Form := ⟨2057373943330615635853338418,4178047632588158427784544256⟩
private theorem g136_4_ticket (n : ℕ) : Ticket (value g136_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_5 : Form := ⟨5207727794055620828253762610,10575683069988776020329627648⟩
private theorem g136_5_ticket (n : ℕ) : Ticket (value g136_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g136_6 : Form := ⟨1028686971665307817926669106,2089023816294079213892272128⟩
private theorem g136_6_ticket (n : ℕ) : Ticket (value g136_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g136_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:504:10. -/
theorem pay136 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer136 n)) : Q P (buyer136 n) := by
  apply transfer inv low (by constructor <;> unfold buyer136 <;> omega) (by unfold buyer136; omega)
  intro budget
  have paid0 : Q P (value g136_0 n) :=
    cheap (x:=buyer136 n) low (g136_0_ticket n)
      (by unfold buyer136 g136_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g136_0 ⟨1995578343985174900,4052555153018976267⟩ ⟨4364329838295577506542,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g136_1 n) :=
    cheap (x:=buyer136 n) low (g136_1_ticket n)
      (by unfold buyer136 g136_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g136_1 ⟨1995578343985174900,4052555153018976267⟩ ⟨1995578343985174901,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g136_2 n) :=
    cheap (x:=buyer136 n) low (g136_2_ticket n)
      (by unfold buyer136 g136_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g136_2 ⟨161641845862799166893,328256967394537077627⟩ ⟨1995578343985174901,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g136_3 n) :=
    cheap (x:=buyer136 n) low (g136_3_ticket n)
      (by unfold buyer136 g136_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g136_3 ⟨161641845862799166893,328256967394537077627⟩ ⟨161641845862799166895,328256967394537077627⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g136_4 n) :=
    cheap (x:=buyer136 n) low (g136_4_ticket n)
      (by unfold buyer136 g136_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g136_4 ⟨161641845862799166895,328256967394537077627⟩ ⟨353510716901941777994921,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g136_5 n) :=
    cheap (x:=buyer136 n) low (g136_5_ticket n)
      (by unfold buyer136 g136_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g136_5 ⟨353510716901941777994921,717897987691852588770249⟩ ⟨39278968544660197554992,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g136_6 n) :=
    cheap (x:=buyer136 n) low (g136_6_ticket n)
      (by unfold buyer136 g136_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g136_6 ⟨1454776612765192502180,2954312706550833698643⟩ ⟨39278968544660197554992,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b136 ⟨1454776612765192502180,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b136) ⟨4364329838295577506542,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b136 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer137 (n : ℕ) : ℕ := 37779781941610019218+74793671549043867648*n
private def b137 : Form := ⟨37779781941610019218,74793671549043867648⟩
private def g137_0 : Form := ⟨37097148580070053550789170,73442243541588722363400192⟩
private theorem g137_0_ticket (n : ℕ) : Ticket (value g137_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_1 : Form := ⟨12662493381997244945460400690,25068285795528950566707265536⟩
private theorem g137_1_ticket (n : ℕ) : Ticket (value g137_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_2 : Form := ⟨18029214209914046025331509298,35692930361212119068612493312⟩
private theorem g137_2_ticket (n : ℕ) : Ticket (value g137_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_3 : Form := ⟨4220831127332414981688293170,8356095265176316855569088512⟩
private theorem g137_3_ticket (n : ℕ) : Ticket (value g137_3 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_3) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_4 : Form := ⟨12019476139942697351244882226,23795286907474746045741662208⟩
private theorem g137_4_ticket (n : ℕ) : Ticket (value g137_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_5 : Form := ⟨21367957582120350847163244850,42302732279955104081318510592⟩
private theorem g137_5_ticket (n : ℕ) : Ticket (value g137_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g137_6 : Form := ⟨4220831127332414982159730738,8356095265176316855569088512⟩
private theorem g137_6_ticket (n : ℕ) : Ticket (value g137_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g137_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:517:10. -/
theorem pay137 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer137 n)) : Q P (buyer137 n) := by
  apply transfer inv low (by constructor <;> unfold buyer137 <;> omega) (by unfold buyer137; omega)
  intro budget
  have paid0 : Q P (value g137_0 n) :=
    cheap (x:=buyer137 n) low (g137_0_ticket n)
      (by unfold buyer137 g137_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g137_0 ⟨497427511932525377666,984770902183611232881⟩ ⟨1492282535797576133120,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g137_1 n) :=
    cheap (x:=buyer137 n) low (g137_1_ticket n)
      (by unfold buyer137 g137_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g137_1 ⟨55269723548058375296,109418989131512359209⟩ ⟨497427511932525377666,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g137_2 n) :=
    cheap (x:=buyer137 n) low (g137_2_ticket n)
      (by unfold buyer137 g137_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g137_2 ⟨55269723548058375296,109418989131512359209⟩ ⟨165809170644175125884,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g137_3 n) :=
    cheap (x:=buyer137 n) low (g137_3_ticket n)
      (by unfold buyer137 g137_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g137_3 ⟨18423241182686125100,36472996377170786403⟩ ⟨165809170644175125884,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g137_4 n) :=
    cheap (x:=buyer137 n) low (g137_4_ticket n)
      (by unfold buyer137 g137_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g137_4 ⟨18423241182686125100,36472996377170786403⟩ ⟨682342266025412041,1350851717672992089⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g137_5 n) :=
    cheap (x:=buyer137 n) low (g137_5_ticket n)
      (by unfold buyer137 g137_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g137_5 ⟨682342266025412041,1350851717672992089⟩ ⟨40291628466534555593942,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g137_6 n) :=
    cheap (x:=buyer137 n) low (g137_6_ticket n)
      (by unfold buyer137 g137_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g137_6 ⟨40291628466534555593942,79766443076872509863361⟩ ⟨13430542822178185198055,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b137 ⟨13430542822178185198055,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b137) ⟨1492282535797576133120,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b137 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer138 (n : ℕ) : ℕ := 37925863331354245522+74793671549043867648*n
private def b138 : Form := ⟨37925863331354245522,74793671549043867648⟩
private def g138_0 : Form := ⟨37240590461987219024155186,73442243541588722363400192⟩
private theorem g138_0_ticket (n : ℕ) : Ticket (value g138_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_1 : Form := ⟨9533591158268728070235097138,18801214346646712925030449152⟩
private theorem g138_1_ticket (n : ℕ) : Ticket (value g138_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_2 : Form := ⟨2545161604386439000270643506,5019318332045454244023631872⟩
private theorem g138_2_ticket (n : ℕ) : Ticket (value g138_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_3 : Form := ⟨2010991884947309827374335794,3965881151245791007623610368⟩
private theorem g138_3_ticket (n : ℕ) : Ticket (value g138_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_4 : Form := ⟨16948606503588849903637508914,33424381060705267422276354048⟩
private theorem g138_4_ticket (n : ℕ) : Ticket (value g138_4 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_5 : Form := ⟨12065951309683858964615471410,23795286907474746045741662208⟩
private theorem g138_5_ticket (n : ℕ) : Ticket (value g138_5 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_5) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_6 : Form := ⟨21450580106104638159822070066,42302732279955104081318510592⟩
private theorem g138_6_ticket (n : ℕ) : Ticket (value g138_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g138_7 : Form := ⟨4237151625897212476018264114,8356095265176316855569088512⟩
private theorem g138_7_ticket (n : ℕ) : Ticket (value g138_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g138_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:519:10. -/
theorem pay138 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer138 n)) : Q P (buyer138 n) := by
  apply transfer inv low (by constructor <;> unfold buyer138 <;> omega) (by unfold buyer138; omega)
  intro budget
  have paid0 : Q P (value g138_0 n) :=
    cheap (x:=buyer138 n) low (g138_0_ticket n)
      (by unfold buyer138 g138_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g138_0 ⟨18494477503735286791,36472996377170786403⟩ ⟨166450297533617581136,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g138_1 n) :=
    cheap (x:=buyer138 n) low (g138_1_ticket n)
      (by unfold buyer138 g138_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g138_1 ⟨18494477503735286791,36472996377170786403⟩ ⟨2054941944859476314,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g138_2 n) :=
    cheap (x:=buyer138 n) low (g138_2_ticket n)
      (by unfold buyer138 g138_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g138_2 ⟨121342266902007216637573,239299329230617529590083⟩ ⟨2054941944859476314,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g138_3 n) :=
    cheap (x:=buyer138 n) low (g138_3_ticket n)
      (by unfold buyer138 g138_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g138_3 ⟨18494477503735286792,36472996377170786403⟩ ⟨121342266902007216637573,239299329230617529590083⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g138_4 n) :=
    cheap (x:=buyer138 n) low (g138_4_ticket n)
      (by unfold buyer138 g138_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g138_4 ⟨1498052677802558230151,2954312706550833698643⟩ ⟨18494477503735286792,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g138_5 n) :=
    cheap (x:=buyer138 n) low (g138_5_ticket n)
      (by unfold buyer138 g138_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g138_5 ⟨1498052677802558230151,2954312706550833698643⟩ ⟨18494477503735286794,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g138_6 n) :=
    cheap (x:=buyer138 n) low (g138_6_ticket n)
      (by unfold buyer138 g138_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g138_6 ⟨18494477503735286794,36472996377170786403⟩ ⟨55483432511205860377,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g138_7 n) :=
    cheap (x:=buyer138 n) low (g138_7_ticket n)
      (by unfold buyer138 g138_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g138_7 ⟨55483432511205860377,109418989131512359209⟩ ⟨40447422300669072214994,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b138 ⟨40447422300669072214994,79766443076872509863361⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b138) ⟨166450297533617581136,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b138 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer139 (n : ℕ) : ℕ := 39824921398029187474+74793671549043867648*n
private def b139 : Form := ⟨39824921398029187474,74793671549043867648⟩
private def g139_0 : Form := ⟨39105334926910370177913394,73442243541588722363400192⟩
private theorem g139_0_ticket (n : ℕ) : Ticket (value g139_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_1 : Form := ⟨10010965741289054765597198386,18801214346646712925030449152⟩
private theorem g139_1_ticket (n : ℕ) : Ticket (value g139_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_2 : Form := ⟨6673977160859369822367255346,12534142897764475283353632768⟩
private theorem g139_2_ticket (n : ℕ) : Ticket (value g139_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_3 : Form := ⟨563752666528108017884381746,1058762460665838004598734848⟩
private theorem g139_3_ticket (n : ℕ) : Ticket (value g139_3 n) := by
  let r := Row314JointInterior.b124416_44722[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_3) (r:=r) .b124416_44722Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_4 : Form := ⟨5932424142986106508766122546,11141460353568422474092118016⟩
private theorem g139_4_ticket (n : ℕ) : Ticket (value g139_4 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_4) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_5 : Form := ⟨250556740679159119052146738,470561093629261335377215488⟩
private theorem g139_5_ticket (n : ℕ) : Ticket (value g139_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_6 : Form := ⟨370776508936631656785671986,696341272098026404630757376⟩
private theorem g139_6_ticket (n : ℕ) : Ticket (value g139_6 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_6) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_7 : Form := ⟨9502596387239219921904818482,17846465180606059534306246656⟩
private theorem g139_7_ticket (n : ℕ) : Ticket (value g139_7 n) := by
  let r := Row314JointInterior.b124416_8370[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_7) (r:=r) .b124416_8370Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_8 : Form := ⟨2224659053619789940367962930,4178047632588158427784544256⟩
private theorem g139_8_ticket (n : ℕ) : Ticket (value g139_8 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_8) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_9 : Form := ⟨2224659053619789941645300530,4178047632588158427784544256⟩
private theorem g139_9_ticket (n : ℕ) : Ticket (value g139_9 n) :=
  Row314FloorTable.direct (a:=⟨64302142258,57982058496⟩) (x:=g139_9)
    (fun u => Row314DirectSupport.Donors.gate2 u) ⟨38368059212200307,72057594037927936⟩
    (by decide +kernel) (by decide +kernel) n

private def g139_10 : Form := ⟨296956137101225622938417458,557702036893939360447070208⟩
private theorem g139_10_ticket (n : ℕ) : Ticket (value g139_10 n) := by
  let r := Row314JointInterior.b124416_106674[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_10) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_11 : Form := ⟨1187824548404902491753670450,2230808147575757441788280832⟩
private theorem g139_11_ticket (n : ℕ) : Ticket (value g139_11 n) := by
  let r := Row314JointInterior.b124416_106674[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_11) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_12 : Form := ⟨3666125149397847196770610,6885210332023942721568768⟩
private theorem g139_12_ticket (n : ℕ) : Ticket (value g139_12 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_12) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_13 : Form := ⟨1407792057368773323977279794,2643920767497194005082406912⟩
private theorem g139_13_ticket (n : ℕ) : Ticket (value g139_13 n) := by
  let r := Row314JointInterior.b41472_10468[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_13) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_14 : Form := ⟨556164763404947486015263282,1044511908147039606946136064⟩
private theorem g139_14_ticket (n : ℕ) : Ticket (value g139_14 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_14) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_15 : Form := ⟨22524672917900373224386797874,42302732279955104081318510592⟩
private theorem g139_15_ticket (n : ℕ) : Ticket (value g139_15 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_15) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g139_16 : Form := ⟨4449318107239579896179198002,8356095265176316855569088512⟩
private theorem g139_16_ticket (n : ℕ) : Ticket (value g139_16 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g139_16) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:545:10. -/
theorem pay139 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer139 n)) : Q P (buyer139 n) := by
  apply transfer inv low (by constructor <;> unfold buyer139 <;> omega) (by unfold buyer139; omega)
  intro budget
  have paid0 : Q P (value g139_0 n) :=
    cheap (x:=buyer139 n) low (g139_0_ticket n)
      (by unfold buyer139 g139_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g139_0 ⟨524354841289108497313,984770902183611232881⟩ ⟨19420549677374388791,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g139_1 n) :=
    cheap (x:=buyer139 n) low (g139_1_ticket n)
      (by unfold buyer139 g139_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g139_1 ⟨524354841289108497313,984770902183611232881⟩ ⟨6473516559124796266,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g139_2 n) :=
    cheap (x:=buyer139 n) low (g139_2_ticket n)
      (by unfold buyer139 g139_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g139_2 ⟨6473516559124796266,12157665459056928801⟩ ⟨58261649032123166182,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g139_3 n) :=
    cheap (x:=buyer139 n) low (g139_3_ticket n)
      (by unfold buyer139 g139_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g139_3 ⟨174784947096369498547,328256967394537077627⟩ ⟨58261649032123166182,109418989131512359209⟩
    66 66 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g139_4 n) :=
    cheap (x:=buyer139 n) low (g139_4_ticket n)
      (by unfold buyer139 g139_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g139_4 ⟨58261649032123166186,109418989131512359209⟩ ⟨174784947096369498547,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g139_5 n) :=
    cheap (x:=buyer139 n) low (g139_5_ticket n)
      (by unfold buyer139 g139_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g139_5 ⟨524354841289108495615,984770902183611232881⟩ ⟨58261649032123166186,109418989131512359209⟩
    68 68 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g139_6 n) :=
    cheap (x:=buyer139 n) low (g139_6_ticket n)
      (by unfold buyer139 g139_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g139_6 ⟨79919957520059213,150094635296999121⟩ ⟨524354841289108495615,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g139_7 n) :=
    cheap (x:=buyer139 n) low (g139_7_ticket n)
      (by unfold buyer139 g139_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g139_7 ⟨6473516559124796243,12157665459056928801⟩ ⟨79919957520059213,150094635296999121⟩
    78 78 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g139_8 n) :=
    cheap (x:=buyer139 n) low (g139_8_ticket n)
      (by unfold buyer139 g139_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g139_8 ⟨6473516559124796246,12157665459056928801⟩ ⟨6473516559124796243,12157665459056928801⟩
    87 87 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g139_9 n) :=
    cheap (x:=buyer139 n) low (g139_9_ticket n)
      (by unfold buyer139 g139_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g139_9 ⟨2157838853041598750,4052555153018976267⟩ ⟨6473516559124796246,12157665459056928801⟩
    87 87 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g139_10 n) :=
    cheap (x:=buyer139 n) low (g139_10_ticket n)
      (by unfold buyer139 g139_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g139_10 ⟨14157580714805929398749,26588814358957503287787⟩ ⟨2157838853041598750,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g139_11 n) :=
    cheap (x:=buyer139 n) low (g139_11_ticket n)
      (by unfold buyer139 g139_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g139_11 ⟨174784947096369498763,328256967394537077627⟩ ⟨14157580714805929398749,26588814358957503287787⟩
    75 75 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g139_12 n) :=
    cheap (x:=buyer139 n) low (g139_12_ticket n)
      (by unfold buyer139 g139_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g139_12 ⟨2157838853041598753,4052555153018976267⟩ ⟨174784947096369498763,328256967394537077627⟩
    73 73 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g139_13 n) :=
    cheap (x:=buyer139 n) low (g139_13_ticket n)
      (by unfold buyer139 g139_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g139_13 ⟨2157838853041598753,4052555153018976267⟩ ⟨58261649032123166267,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid13
  have paid14 : Q P (value g139_14 n) :=
    cheap (x:=buyer139 n) low (g139_14_ticket n)
      (by unfold buyer139 g139_14 value; norm_num <;> omega) budget
  have edge14 := Row314DyadicAnchor.align inv g139_14 ⟨6473516559124796264,12157665459056928801⟩ ⟨58261649032123166267,109418989131512359209⟩
    85 85 0 0 n (by decide +kernel) paid14
  have paid15 : Q P (value g139_15 n) :=
    cheap (x:=buyer139 n) low (g139_15_ticket n)
      (by unfold buyer139 g139_15 value; norm_num <;> omega) budget
  have edge15 := Row314DyadicAnchor.align inv g139_15 ⟨6473516559124796264,12157665459056928801⟩ ⟨174784947096369499118,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid15
  have paid16 : Q P (value g139_16 n) :=
    cheap (x:=buyer139 n) low (g139_16_ticket n)
      (by unfold buyer139 g139_16 value; norm_num <;> omega) budget
  have edge16 := Row314DyadicAnchor.align inv g139_16 ⟨174784947096369499118,328256967394537077627⟩ ⟨14157580714805929428580,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid16
  have lo := Row314DyadicAnchor.contact inv b139 ⟨14157580714805929428580,26588814358957503287787⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b139) ⟨19420549677374388791,36472996377170786403⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b139 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm.trans (edge10.symm.trans (edge11.symm.trans (edge12.symm.trans (edge13.trans (edge14.symm.trans (edge15.trans (edge16))))))))))))))))).symm.trans hi.symm)


abbrev buyer140 (n : ℕ) : ℕ := 40993572515982997906+74793671549043867648*n
private def b140 : Form := ⟨40993572515982997906,74793671549043867648⟩
private def g140_0 : Form := ⟨40252869982247693964841522,73442243541588722363400192⟩
private theorem g140_0_ticket (n : ℕ) : Ticket (value g140_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_1 : Form := ⟨10304734715455409655050799154,18801214346646712925030449152⟩
private theorem g140_1_ticket (n : ℕ) : Ticket (value g140_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_2 : Form := ⟨18319528383031838947624556338,33424381060705267422276354048⟩
private theorem g140_2_ticket (n : ℕ) : Ticket (value g140_2 n) := by
  let r := Row314JointInterior.b124416_79026[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_2) (r:=r) .b124416_79026Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_3 : Form := ⟨13739646287273879210718417202,25068285795528950566707265536⟩
private theorem g140_3_ticket (n : ℕ) : Ticket (value g140_3 n) := by
  let r := Row314JointInterior.b124416_79026[14]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_3) (r:=r) .b124416_79026Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_4 : Form := ⟨20126434991123846505039922,36721121770794361181700096⟩
private theorem g140_4_ticket (n : ℕ) : Ticket (value g140_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_5 : Form := ⟨372711759094886026053682,680020773533228910772224⟩
private theorem g140_5_ticket (n : ℕ) : Ticket (value g140_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_6 : Form := ⟨1677202915926987214983730,3060093480899530098475008⟩
private theorem g140_6_ticket (n : ℕ) : Ticket (value g140_6 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_6) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_7 : Form := ⟨10304734715455409465913545266,18801214346646712925030449152⟩
private theorem g140_7_ticket (n : ℕ) : Ticket (value g140_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_8 : Form := ⟨214681973238654363891806770,391691965555139852604801024⟩
private theorem g140_8_ticket (n : ℕ) : Ticket (value g140_8 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_8) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_9 : Form := ⟨17890164436554530324317234,32640997129594987717066752⟩
private theorem g140_9_ticket (n : ℕ) : Ticket (value g140_9 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_9) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_10 : Form := ⟨23185653109774671725657399602,42302732279955104081318510592⟩
private theorem g140_10_ticket (n : ℕ) : Ticket (value g140_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g140_11 : Form := ⟨4579882095757959847047465010,8356095265176316855569088512⟩
private theorem g140_11_ticket (n : ℕ) : Ticket (value g140_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g140_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:561:10. -/
theorem pay140 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer140 n)) : Q P (buyer140 n) := by
  apply transfer inv low (by constructor <;> unfold buyer140 <;> omega) (by unfold buyer140; omega)
  intro budget
  have paid0 : Q P (value g140_0 n) :=
    cheap (x:=buyer140 n) low (g140_0_ticket n)
      (by unfold buyer140 g140_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g140_0 ⟨539741886635727422828,984770902183611232881⟩ ⟨59971320737303046986,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g140_1 n) :=
    cheap (x:=buyer140 n) low (g140_1_ticket n)
      (by unfold buyer140 g140_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g140_1 ⟨539741886635727422828,984770902183611232881⟩ ⟨740386675769173420,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g140_2 n) :=
    cheap (x:=buyer140 n) low (g140_2_ticket n)
      (by unfold buyer140 g140_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g140_2 ⟨740386675769173420,1350851717672992089⟩ ⟨31871218663953067826321819,58149737003040059690390169⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g140_3 n) :=
    cheap (x:=buyer140 n) low (g140_3_ticket n)
      (by unfold buyer140 g140_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g140_3 ⟨31871218663953067826321819,58149737003040059690390169⟩ ⟨6663480081922560622,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g140_4 n) :=
    cheap (x:=buyer140 n) low (g140_4_ticket n)
      (by unfold buyer140 g140_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g140_4 ⟨6663480081922560622,12157665459056928801⟩ ⟨82265186196574829,150094635296999121⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g140_5 n) :=
    cheap (x:=buyer140 n) low (g140_5_ticket n)
      (by unfold buyer140 g140_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g140_5 ⟨82265186196574829,150094635296999121⟩ ⟨3046858748021290,5559060566555523⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g140_6 n) :=
    cheap (x:=buyer140 n) low (g140_6_ticket n)
      (by unfold buyer140 g140_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g140_6 ⟨3046858748021290,5559060566555523⟩ ⟨740386675769173406,1350851717672992089⟩
    75 75 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g140_7 n) :=
    cheap (x:=buyer140 n) low (g140_7_ticket n)
      (by unfold buyer140 g140_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g140_7 ⟨6663480081922560662,12157665459056928801⟩ ⟨740386675769173406,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g140_8 n) :=
    cheap (x:=buyer140 n) low (g140_8_ticket n)
      (by unfold buyer140 g140_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g140_8 ⟨6663480081922560662,12157665459056928801⟩ ⟨6663480081922560656,12157665459056928801⟩
    82 82 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g140_9 n) :=
    cheap (x:=buyer140 n) low (g140_9_ticket n)
      (by unfold buyer140 g140_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g140_9 ⟨19990440245767682330,36472996377170786403⟩ ⟨6663480081922560656,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g140_10 n) :=
    cheap (x:=buyer140 n) low (g140_10_ticket n)
      (by unfold buyer140 g140_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g140_10 ⟨19990440245767682330,36472996377170786403⟩ ⟨539741886635727422866,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g140_11 n) :=
    cheap (x:=buyer140 n) low (g140_11_ticket n)
      (by unfold buyer140 g140_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g140_11 ⟨539741886635727422866,984770902183611232881⟩ ⟨4857676979721546805817,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b140 ⟨4857676979721546805817,8862938119652501095929⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b140) ⟨59971320737303046986,109418989131512359209⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b140 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer141 (n : ℕ) : ℕ := 41504857380087789970+74793671549043867648*n
private def b141 : Form := ⟨41504857380087789970,74793671549043867648⟩
private def g141_0 : Form := ⟨40754916568957773121622578,73442243541588722363400192⟩
private theorem g141_0_ticket (n : ℕ) : Ticket (value g141_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g141_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g141_1 : Form := ⟨10433258641653189919186749490,18801214346646712925030449152⟩
private theorem g141_1_ticket (n : ℕ) : Ticket (value g141_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g141_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g141_2 : Form := ⟨13204592968342318492194906418,23795286907474746045741662208⟩
private theorem g141_2_ticket (n : ℕ) : Ticket (value g141_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g141_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g141_3 : Form := ⟨579625480091843884434458674,1044511908147039606946136064⟩
private theorem g141_3_ticket (n : ℕ) : Ticket (value g141_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g141_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:568:10. -/
theorem pay141 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer141 n)) : Q P (buyer141 n) := by
  apply transfer inv low (by constructor <;> unfold buyer141 <;> omega) (by unfold buyer141; omega)
  intro budget
  have paid0 : Q P (value g141_0 n) :=
    cheap (x:=buyer141 n) low (g141_0_ticket n)
      (by unfold buyer141 g141_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g141_0 ⟨20239767369439748252,36472996377170786403⟩ ⟨182157906324957734261,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g141_1 n) :=
    cheap (x:=buyer141 n) low (g141_1_ticket n)
      (by unfold buyer141 g141_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g141_1 ⟨20239767369439748252,36472996377170786403⟩ ⟨249873671227651213,450283905890997363⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g141_2 n) :=
    cheap (x:=buyer141 n) low (g141_2_ticket n)
      (by unfold buyer141 g141_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g141_2 ⟨546473718974873202770,984770902183611232881⟩ ⟨249873671227651213,450283905890997363⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g141_3 n) :=
    cheap (x:=buyer141 n) low (g141_3_ticket n)
      (by unfold buyer141 g141_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g141_3 ⟨546473718974873202770,984770902183611232881⟩ ⟨1639421156924619608344,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b141 ⟨1639421156924619608344,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b141) ⟨182157906324957734261,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b141 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer142 (n : ℕ) : ℕ := 43476956141634845074+74793671549043867648*n
private def b142 : Form := ⟨43476956141634845074,74793671549043867648⟩
private def g142_0 : Form := ⟨29143983428157103455710923570,50136571591057901133414531072⟩
private theorem g142_0_ticket (n : ℕ) : Ticket (value g142_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_1 : Form := ⟨14571991714078551727855461682,25068285795528950566707265536⟩
private theorem g142_1_ticket (n : ℕ) : Ticket (value g142_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_2 : Form := ⟨13832007759848000272697860402,23795286907474746045741662208⟩
private theorem g142_2_ticket (n : ℕ) : Ticket (value g142_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_3 : Form := ⟨24590236017507556040857428274,42302732279955104081318510592⟩
private theorem g142_3_ticket (n : ℕ) : Ticket (value g142_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g142_4 : Form := ⟨4857330571359517242642532402,8356095265176316855569088512⟩
private theorem g142_4_ticket (n : ℕ) : Ticket (value g142_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g142_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:595:10. -/
theorem pay142 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer142 n)) : Q P (buyer142 n) := by
  apply transfer inv low (by constructor <;> unfold buyer142 <;> omega) (by unfold buyer142; omega)
  intro budget
  have paid0 : Q P (value g142_0 n) :=
    cheap (x:=buyer142 n) low (g142_0_ticket n)
      (by unfold buyer142 g142_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g142_0 ⟨190813119332430879863,328256967394537077627⟩ ⟨139102763993342111417825,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g142_1 n) :=
    cheap (x:=buyer142 n) low (g142_1_ticket n)
      (by unfold buyer142 g142_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g142_1 ⟨139102763993342111417825,239299329230617529590083⟩ ⟨63604373110810293287,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g142_2 n) :=
    cheap (x:=buyer142 n) low (g142_2_ticket n)
      (by unfold buyer142 g142_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g142_2 ⟨63604373110810293287,109418989131512359209⟩ ⟨7067152567867810366,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g142_3 n) :=
    cheap (x:=buyer142 n) low (g142_3_ticket n)
      (by unfold buyer142 g142_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g142_3 ⟨7067152567867810366,12157665459056928801⟩ ⟨5151954221975633756246,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g142_4 n) :=
    cheap (x:=buyer142 n) low (g142_4_ticket n)
      (by unfold buyer142 g142_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g142_4 ⟨5151954221975633756246,8862938119652501095929⟩ ⟨1717318073991877918756,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b142 ⟨1717318073991877918756,2954312706550833698643⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b142) ⟨190813119332430879863,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b142 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer143 (n : ℕ) : ℕ := 44499525869844429202+74793671549043867648*n
private def b143 : Form := ⟨44499525869844429202,74793671549043867648⟩
private def g143_0 : Form := ⟨2097382807116463935630043954,3525227689996258673443209216⟩
private theorem g143_0_ticket (n : ℕ) : Ticket (value g143_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_1 : Form := ⟨19886296245252398796756109618,33424381060705267422276354048⟩
private theorem g143_1_ticket (n : ℕ) : Ticket (value g143_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_2 : Form := ⟨4194765614232927871194477106,7050455379992517346886418432⟩
private theorem g143_2_ticket (n : ℕ) : Ticket (value g143_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_3 : Form := ⟨9943148122626199398386908978,16712190530352633711138177024⟩
private theorem g143_3_ticket (n : ℕ) : Ticket (value g143_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g143_4 : Form := ⟨4971574061313099699652266034,8356095265176316855569088512⟩
private theorem g143_4_ticket (n : ℕ) : Ticket (value g143_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g143_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:609:10. -/
theorem pay143 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer143 n)) : Q P (buyer143 n) := by
  apply transfer inv low (by constructor <;> unfold buyer143 <;> omega) (by unfold buyer143; omega)
  intro budget
  have paid0 : Q P (value g143_0 n) :=
    cheap (x:=buyer143 n) low (g143_0_ticket n)
      (by unfold buyer143 g143_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g143_0 ⟨65100335852842688819,109418989131512359209⟩ ⟨195301007558528066471,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g143_1 n) :=
    cheap (x:=buyer143 n) low (g143_1_ticket n)
      (by unfold buyer143 g143_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g143_1 ⟨65100335852842688819,109418989131512359209⟩ ⟨195301007558528066453,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g143_2 n) :=
    cheap (x:=buyer143 n) low (g143_2_ticket n)
      (by unfold buyer143 g143_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g143_2 ⟨3844109731774507931953909,6461081889226673298932241⟩ ⟨195301007558528066453,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g143_3 n) :=
    cheap (x:=buyer143 n) low (g143_3_ticket n)
      (by unfold buyer143 g143_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g143_3 ⟨21700111950947562941,36472996377170786403⟩ ⟨3844109731774507931953909,6461081889226673298932241⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g143_4 n) :=
    cheap (x:=buyer143 n) low (g143_4_ticket n)
      (by unfold buyer143 g143_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g143_4 ⟨21700111950947562941,36472996377170786403⟩ ⟨47458144836722320152200,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b143 ⟨47458144836722320152200,79766443076872509863361⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b143) ⟨195301007558528066471,328256967394537077627⟩
    47 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b143 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths17
