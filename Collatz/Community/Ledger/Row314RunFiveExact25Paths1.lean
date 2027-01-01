import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths1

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


abbrev buyer8 (n : ℕ) : ℕ := 1186393810681330066+4674604471815241728*n
private def b8 : Form := ⟨1186393810681330066,4674604471815241728⟩
private def g8_0 : Form := ⟨1164957159820102472602162,4590140221349295147712512⟩
private theorem g8_0_ticket (n : ℕ) : Ticket (value g8_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_1 : Form := ⟨298229032913946233037522994,1175075896665419557814403072⟩
private theorem g8_1_ticket (n : ℕ) : Ticket (value g8_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_2 : Form := ⟨132546236850642770125682482,522255954073519803473068032⟩
private theorem g8_2_ticket (n : ℕ) : Ticket (value g8_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_3 : Form := ⟨11045519737553564170702642,43521329506126650289422336⟩
private theorem g8_3_ticket (n : ℕ) : Ticket (value g8_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_4 : Form := ⟨66273118425321385112266546,261127977036759901736534016⟩
private theorem g8_4_ticket (n : ℕ) : Ticket (value g8_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_5 : Form := ⟨167753831014094756065424434,660980191874298501270601728⟩
private theorem g8_5_ticket (n : ℕ) : Ticket (value g8_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g8_6 : Form := ⟨33136559212660692556133170,130563988518379950868267008⟩
private theorem g8_6_ticket (n : ℕ) : Ticket (value g8_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:16:6. -/
theorem pay8 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer8 n)) : Q P (buyer8 n) := by
  apply transfer inv low (by constructor <;> unfold buyer8 <;> omega) (by unfold buyer8; omega)
  intro budget
  have paid0 : Q P (value g8_0 n) :=
    cheap (x:=buyer8 n) low (g8_0_ticket n)
      (by unfold buyer8 g8_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g8_0 ⟨3085561385979313090,12157665459056928801⟩ ⟨9256684157937939293,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g8_1 n) :=
    cheap (x:=buyer8 n) low (g8_1_ticket n)
      (by unfold buyer8 g8_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g8_1 ⟨3085561385979313090,12157665459056928801⟩ ⟨114280051332567152,450283905890997363⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g8_2 n) :=
    cheap (x:=buyer8 n) low (g8_2_ticket n)
      (by unfold buyer8 g8_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g8_2 ⟨114280051332567152,450283905890997363⟩ ⟨342840153997701454,1350851717672992089⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g8_3 n) :=
    cheap (x:=buyer8 n) low (g8_3_ticket n)
      (by unfold buyer8 g8_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g8_3 ⟨1028520461993104363,4052555153018976267⟩ ⟨342840153997701454,1350851717672992089⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g8_4 n) :=
    cheap (x:=buyer8 n) low (g8_4_ticket n)
      (by unfold buyer8 g8_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g8_4 ⟨1028520461993104363,4052555153018976267⟩ ⟨60733104760230819515194,239299329230617529590083⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g8_5 n) :=
    cheap (x:=buyer8 n) low (g8_5_ticket n)
      (by unfold buyer8 g8_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g8_5 ⟨60733104760230819515194,239299329230617529590083⟩ ⟨20244368253410273171731,79766443076872509863361⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g8_6 n) :=
    cheap (x:=buyer8 n) low (g8_6_ticket n)
      (by unfold buyer8 g8_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g8_6 ⟨83310157421441453632,328256967394537077627⟩ ⟨20244368253410273171731,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b8 ⟨83310157421441453632,328256967394537077627⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b8) ⟨9256684157937939293,36472996377170786403⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b8 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer9 (n : ℕ) : ℕ := 1843760064530348434+4674604471815241728*n
private def b9 : Form := ⟨1843760064530348434,4674604471815241728⟩
private def g9_0 : Form := ⟨86901390165472660931963698,220326730624766167090200576⟩
private theorem g9_0_ticket (n : ℕ) : Ticket (value g9_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_1 : Form := ⟨57934260110315107271664946,146884487083177444726800384⟩
private theorem g9_1_ticket (n : ℕ) : Ticket (value g9_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_2 : Form := ⟨173802780330945321798316594,440653461249532334180401152⟩
private theorem g9_2_ticket (n : ℕ) : Ticket (value g9_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_3 : Form := ⟨411976960784462985003417394,1044511908147039606946136064⟩
private theorem g9_3_ticket (n : ℕ) : Ticket (value g9_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_4 : Form := ⟨195528127872313487153467954,495735143905723875952951296⟩
private theorem g9_4_ticket (n : ℕ) : Ticket (value g9_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_5 : Form := ⟨9165380994014694710611762,23237584870580806685294592⟩
private theorem g9_5_ticket (n : ℕ) : Ticket (value g9_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g9_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨80933226426572222,205195258022068224⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g9_6 : Form := ⟨137325653594820994679442226,348170636049013202315378688⟩
private theorem g9_6_ticket (n : ℕ) : Ticket (value g9_6 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_6) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_7 : Form := ⟨3437017872755510520041266,8714094326467802506985472⟩
private theorem g9_7_ticket (n : ℕ) : Ticket (value g9_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_8 : Form := ⟨115868520220630214734603570,293768974166354889453600768⟩
private theorem g9_8_ticket (n : ℕ) : Ticket (value g9_8 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_8) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_9 : Form := ⟨586584383616940462079942962,1487205431717171627858853888⟩
private theorem g9_9_ticket (n : ℕ) : Ticket (value g9_9 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_9) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_10 : Form := ⟨1042816681985671933092241714,2643920767497194005082406912⟩
private theorem g9_10_ticket (n : ℕ) : Ticket (value g9_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g9_11 : Form := ⟨205988480392231492960520242,522255954073519803473068032⟩
private theorem g9_11_ticket (n : ℕ) : Ticket (value g9_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:25:6. -/
theorem pay9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer9 n)) : Q P (buyer9 n) := by
  apply transfer inv low (by constructor <;> unfold buyer9 <;> omega) (by unfold buyer9; omega)
  intro budget
  have paid0 : Q P (value g9_0 n) :=
    cheap (x:=buyer9 n) low (g9_0_ticket n)
      (by unfold buyer9 g9_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g9_0 ⟨4795233091159193702,12157665459056928801⟩ ⟨14385699273477581131,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g9_1 n) :=
    cheap (x:=buyer9 n) low (g9_1_ticket n)
      (by unfold buyer9 g9_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g9_1 ⟨14385699273477581099,36472996377170786403⟩ ⟨4795233091159193702,12157665459056928801⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g9_2 n) :=
    cheap (x:=buyer9 n) low (g9_2_ticket n)
      (by unfold buyer9 g9_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g9_2 ⟨283153718799859228722872,717897987691852588770249⟩ ⟨14385699273477581099,36472996377170786403⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g9_3 n) :=
    cheap (x:=buyer9 n) low (g9_3_ticket n)
      (by unfold buyer9 g9_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g9_3 ⟨4795233091159193705,12157665459056928801⟩ ⟨283153718799859228722872,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g9_4 n) :=
    cheap (x:=buyer9 n) low (g9_4_ticket n)
      (by unfold buyer9 g9_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g9_4 ⟨4795233091159193705,12157665459056928801⟩ ⟨14385699273477581108,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g9_5 n) :=
    cheap (x:=buyer9 n) low (g9_5_ticket n)
      (by unfold buyer9 g9_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g9_5 ⟨14385699273477581108,36472996377170786403⟩ ⟨532803676795465967,1350851717672992089⟩
    70 70 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g9_6 n) :=
    cheap (x:=buyer9 n) low (g9_6_ticket n)
      (by unfold buyer9 g9_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g9_6 ⟨532803676795465967,1350851717672992089⟩ ⟨1598411030386397903,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g9_7 n) :=
    cheap (x:=buyer9 n) low (g9_7_ticket n)
      (by unfold buyer9 g9_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g9_7 ⟨1598411030386397903,4052555153018976267⟩ ⟨14385699273477581122,36472996377170786403⟩
    67 67 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g9_8 n) :=
    cheap (x:=buyer9 n) low (g9_8_ticket n)
      (by unfold buyer9 g9_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g9_8 ⟨43157097820432743367,109418989131512359209⟩ ⟨14385699273477581122,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g9_9 n) :=
    cheap (x:=buyer9 n) low (g9_9_ticket n)
      (by unfold buyer9 g9_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g9_9 ⟨43157097820432743367,109418989131512359209⟩ ⟨14385699273477581135,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g9_10 n) :=
    cheap (x:=buyer9 n) low (g9_10_ticket n)
      (by unfold buyer9 g9_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g9_10 ⟨14385699273477581135,36472996377170786403⟩ ⟨43157097820432743386,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g9_11 n) :=
    cheap (x:=buyer9 n) low (g9_11_ticket n)
      (by unfold buyer9 g9_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g9_11 ⟨43157097820432743386,109418989131512359209⟩ ⟨1165241641151684071556,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b9 ⟨1165241641151684071556,2954312706550833698643⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b9) ⟨14385699273477581131,36472996377170786403⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b9 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer10 (n : ℕ) : ℕ := 2282004233763027346+4674604471815241728*n
private def b10 : Form := ⟨2282004233763027346,4674604471815241728⟩
private def g10_0 : Form := ⟨1529699856519743847072451378,3133535724441118820838408192⟩
private theorem g10_0_ticket (n : ℕ) : Ticket (value g10_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_1 : Form := ⟨764849928259871923536225586,1566767862220559410419204096⟩
private theorem g10_1_ticket (n : ℕ) : Ticket (value g10_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_2 : Form := ⟨254949976086623974536120370,522255954073519803473068032⟩
private theorem g10_2_ticket (n : ℕ) : Ticket (value g10_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:31:6. -/
theorem pay10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer10 n)) : Q P (buyer10 n) := by
  apply transfer inv low (by constructor <;> unfold buyer10 <;> omega) (by unfold buyer10; omega)
  intro budget
  have paid0 : Q P (value g10_0 n) :=
    cheap (x:=buyer10 n) low (g10_0_ticket n)
      (by unfold buyer10 g10_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g10_0 ⟨5935014227945780786,12157665459056928801⟩ ⟨4326625372172474191577,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g10_1 n) :=
    cheap (x:=buyer10 n) low (g10_1_ticket n)
      (by unfold buyer10 g10_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g10_1 ⟨4326625372172474191577,8862938119652501095929⟩ ⟨17805042683837342354,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g10_2 n) :=
    cheap (x:=buyer10 n) low (g10_2_ticket n)
      (by unfold buyer10 g10_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g10_2 ⟨17805042683837342354,36472996377170786403⟩ ⟨480736152463608243602,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b10 ⟨480736152463608243602,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b10) ⟨5935014227945780786,12157665459056928801⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b10 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer11 (n : ℕ) : ℕ := 2574167013251479954+4674604471815241728*n
private def b11 : Form := ⟨2574167013251479954,4674604471815241728⟩
private def g11_0 : Form := ⟨2527655038033174469579314,4590140221349295147712512⟩
private theorem g11_0_ticket (n : ℕ) : Ticket (value g11_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_1 : Form := ⟨272986744107582842771116594,495735143905723875952951296⟩
private theorem g11_1_ticket (n : ℕ) : Ticket (value g11_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_2 : Form := ⟨575181946432437923588751154,1044511908147039606946136064⟩
private theorem g11_2_ticket (n : ℕ) : Ticket (value g11_2 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_3 : Form := ⟨242654883651184749014004274,440653461249532334180401152⟩
private theorem g11_3_ticket (n : ℕ) : Ticket (value g11_3 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_4 : Form := ⟨1150363892864875847159793970,2089023816294079213892272128⟩
private theorem g11_4_ticket (n : ℕ) : Ticket (value g11_4 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_4) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_5 : Form := ⟨1455929301907108496386367794,2643920767497194005082406912⟩
private theorem g11_5_ticket (n : ℕ) : Ticket (value g11_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_6 : Form := ⟨287590973216218962253187122,522255954073519803473068032⟩
private theorem g11_6_ticket (n : ℕ) : Ticket (value g11_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:35:6. -/
theorem pay11 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer11 n)) : Q P (buyer11 n) := by
  apply transfer inv low (by constructor <;> unfold buyer11 <;> omega) (by unfold buyer11; omega)
  intro budget
  have paid0 : Q P (value g11_0 n) :=
    cheap (x:=buyer11 n) low (g11_0_ticket n)
      (by unfold buyer11 g11_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g11_0 ⟨6694868319136838828,12157665459056928801⟩ ⟨20084604957410516507,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g11_1 n) :=
    cheap (x:=buyer11 n) low (g11_1_ticket n)
      (by unfold buyer11 g11_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g11_1 ⟨20084604957410516489,36472996377170786403⟩ ⟨6694868319136838828,12157665459056928801⟩
    76 76 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g11_2 n) :=
    cheap (x:=buyer11 n) low (g11_2_ticket n)
      (by unfold buyer11 g11_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g11_2 ⟨20084604957410516489,36472996377170786403⟩ ⟨1185975838130133587154668,2153693963075557766310747⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g11_3 n) :=
    cheap (x:=buyer11 n) low (g11_3_ticket n)
      (by unfold buyer11 g11_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g11_3 ⟨1185975838130133587154668,2153693963075557766310747⟩ ⟨60253814872231549420,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g11_4 n) :=
    cheap (x:=buyer11 n) low (g11_4_ticket n)
      (by unfold buyer11 g11_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g11_4 ⟨247958085893956994,450283905890997363⟩ ⟨60253814872231549420,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g11_5 n) :=
    cheap (x:=buyer11 n) low (g11_5_ticket n)
      (by unfold buyer11 g11_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g11_5 ⟨247958085893956994,450283905890997363⟩ ⟨180761444616694648538,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g11_6 n) :=
    cheap (x:=buyer11 n) low (g11_6_ticket n)
      (by unfold buyer11 g11_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g11_6 ⟨180761444616694648538,328256967394537077627⟩ ⟨180761444616694648552,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b11 ⟨180761444616694648552,328256967394537077627⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b11) ⟨20084604957410516507,36472996377170786403⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b11 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer12 (n : ℕ) : ℕ := 2866329792739932562+4674604471815241728*n
private def b12 : Form := ⟨2866329792739932562,4674604471815241728⟩
private def g12_0 : Form := ⟨810587174937841560837463858,1321960383748597002541203456⟩
private theorem g12_0_ticket (n : ℕ) : Ticket (value g12_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_1 : Form := ⟨240173977759360462467196210,391691965555139852604801024⟩
private theorem g12_1_ticket (n : ℕ) : Ticket (value g12_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_2 : Form := ⟨101323396867230195107880754,165245047968574625317650432⟩
private theorem g12_2_ticket (n : ℕ) : Ticket (value g12_2 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_2) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_3 : Form := ⟨320231970345813949970253874,522255954073519803473068032⟩
private theorem g12_3_ticket (n : ℕ) : Ticket (value g12_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:39:6. -/
theorem pay12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer12 n)) : Q P (buyer12 n) := by
  apply transfer inv low (by constructor <;> unfold buyer12 <;> omega) (by unfold buyer12; omega)
  intro budget
  have paid0 : Q P (value g12_0 n) :=
    cheap (x:=buyer12 n) low (g12_0_ticket n)
      (by unfold buyer12 g12_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g12_0 ⟨7454722410327896885,12157665459056928801⟩ ⟨2484907470109298962,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g12_1 n) :=
    cheap (x:=buyer12 n) low (g12_1_ticket n)
      (by unfold buyer12 g12_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g12_1 ⟨67092501692951071967,109418989131512359209⟩ ⟨7454722410327896885,12157665459056928801⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g12_2 n) :=
    cheap (x:=buyer12 n) low (g12_2_ticket n)
      (by unfold buyer12 g12_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g12_2 ⟨67092501692951071967,109418989131512359209⟩ ⟨67092501692951071964,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g12_3 n) :=
    cheap (x:=buyer12 n) low (g12_3_ticket n)
      (by unfold buyer12 g12_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g12_3 ⟨67092501692951071964,109418989131512359209⟩ ⟨1811497545709678943135,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b12 ⟨1811497545709678943135,2954312706550833698643⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b12) ⟨2484907470109298962,4052555153018976267⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b12 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer13 (n : ℕ) : ℕ := 3085451877356272018+4674604471815241728*n
private def b13 : Form := ⟨3085451877356272018,4674604471815241728⟩
private def g13_0 : Form := ⟨3029701624743253626360370,4590140221349295147712512⟩
private theorem g13_0_ticket (n : ℕ) : Ticket (value g13_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_1 : Form := ⟨828244681664186960256945970,1254829583011363561005907968⟩
private theorem g13_1_ticket (n : ℕ) : Ticket (value g13_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_2 : Form := ⟨1838467830362721015678407218,2785365088392105618523029504⟩
private theorem g13_2_ticket (n : ℕ) : Ticket (value g13_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:42:6. -/
theorem pay13 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer13 n)) : Q P (buyer13 n) := by
  apply transfer inv low (by constructor <;> unfold buyer13 <;> omega) (by unfold buyer13; omega)
  intro budget
  have paid0 : Q P (value g13_0 n) :=
    cheap (x:=buyer13 n) low (g13_0_ticket n)
      (by unfold buyer13 g13_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g13_0 ⟨2674870992907063472,4052555153018976267⟩ ⟨216664550425472141420,328256967394537077627⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g13_1 n) :=
    cheap (x:=buyer13 n) low (g13_1_ticket n)
      (by unfold buyer13 g13_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g13_1 ⟨5849942861487747812447,8862938119652501095929⟩ ⟨2674870992907063472,4052555153018976267⟩
    71 71 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g13_2 n) :=
    cheap (x:=buyer13 n) low (g13_2_ticket n)
      (by unfold buyer13 g13_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g13_2 ⟨649993651276416424253,984770902183611232881⟩ ⟨5849942861487747812447,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b13 ⟨649993651276416424253,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b13) ⟨216664550425472141420,328256967394537077627⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b13 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer14 (n : ℕ) : ℕ := 3231533267100498322+4674604471815241728*n
private def b14 : Form := ⟨3231533267100498322,4674604471815241728⟩
private def g14_0 : Form := ⟨3173143506660419099726386,4590140221349295147712512⟩
private theorem g14_0_ticket (n : ℕ) : Ticket (value g14_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_1 : Form := ⟨812324737705067289581324338,1175075896665419557814403072⟩
private theorem g14_1_ticket (n : ℕ) : Ticket (value g14_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_2 : Form := ⟨216864526533323017935462706,313707395752840890251476992⟩
private theorem g14_2_ticket (n : ℕ) : Ticket (value g14_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_3 : Form := ⟨171349749359662631455180594,247867571952861937976475648⟩
private theorem g14_3_ticket (n : ℕ) : Ticket (value g14_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_4 : Form := ⟨361033216757807684145149746,522255954073519803473068032⟩
private theorem g14_4_ticket (n : ℕ) : Ticket (value g14_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_5 : Form := ⟨1542147744236963682114996274,2230808147575757441788280832⟩
private theorem g14_5_ticket (n : ℕ) : Ticket (value g14_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_6 : Form := ⟨1444132867031230736613394738,2089023816294079213892272128⟩
private theorem g14_6_ticket (n : ℕ) : Ticket (value g14_6 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_6) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_7 : Form := ⟨180516608378903842122000178,261127977036759901736534016⟩
private theorem g14_7_ticket (n : ℕ) : Ticket (value g14_7 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_7) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_8 : Form := ⟨456932664959100350371312690,660980191874298501270601728⟩
private theorem g14_8_ticket (n : ℕ) : Ticket (value g14_8 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_8) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_9 : Form := ⟨90258304189451921060999986,130563988518379950868267008⟩
private theorem g14_9_ticket (n : ℕ) : Ticket (value g14_9 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_9) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:44:6. -/
theorem pay14 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer14 n)) : Q P (buyer14 n) := by
  apply transfer inv low (by constructor <;> unfold buyer14 <;> omega) (by unfold buyer14; omega)
  intro budget
  have paid0 : Q P (value g14_0 n) :=
    cheap (x:=buyer14 n) low (g14_0_ticket n)
      (by unfold buyer14 g14_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g14_0 ⟨2801513341438906481,4052555153018976267⟩ ⟨8404540024316719448,12157665459056928801⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g14_1 n) :=
    cheap (x:=buyer14 n) low (g14_1_ticket n)
      (by unfold buyer14 g14_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g14_1 ⟨2801513341438906481,4052555153018976267⟩ ⟨34586584462208722,50031545098999707⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g14_2 n) :=
    cheap (x:=buyer14 n) low (g14_2_ticket n)
      (by unfold buyer14 g14_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g14_2 ⟨75640860218850474977,109418989131512359209⟩ ⟨34586584462208722,50031545098999707⟩
    69 69 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g14_3 n) :=
    cheap (x:=buyer14 n) low (g14_3_ticket n)
      (by unfold buyer14 g14_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g14_3 ⟨8404540024316719445,12157665459056928801⟩ ⟨75640860218850474977,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g14_4 n) :=
    cheap (x:=buyer14 n) low (g14_4_ticket n)
      (by unfold buyer14 g14_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g14_4 ⟨8404540024316719445,12157665459056928801⟩ ⟨75640860218850474932,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g14_5 n) :=
    cheap (x:=buyer14 n) low (g14_5_ticket n)
      (by unfold buyer14 g14_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g14_5 ⟨933837780479635493,1350851717672992089⟩ ⟨75640860218850474932,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g14_6 n) :=
    cheap (x:=buyer14 n) low (g14_6_ticket n)
      (by unfold buyer14 g14_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g14_6 ⟨8404540024316719439,12157665459056928801⟩ ⟨933837780479635493,1350851717672992089⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g14_7 n) :=
    cheap (x:=buyer14 n) low (g14_7_ticket n)
      (by unfold buyer14 g14_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g14_7 ⟨8404540024316719439,12157665459056928801⟩ ⟨55142187099541996236952,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g14_8 n) :=
    cheap (x:=buyer14 n) low (g14_8_ticket n)
      (by unfold buyer14 g14_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g14_8 ⟨55142187099541996236952,79766443076872509863361⟩ ⟨18380729033180665412317,26588814358957503287787⟩
    78 78 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g14_9 n) :=
    cheap (x:=buyer14 n) low (g14_9_ticket n)
      (by unfold buyer14 g14_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g14_9 ⟨680767741969654275281,984770902183611232881⟩ ⟨18380729033180665412317,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b14 ⟨680767741969654275281,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b14) ⟨8404540024316719448,12157665459056928801⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b14 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.trans (edge8.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer15 (n : ℕ) : ℕ := 3669777436333177234+4674604471815241728*n
private def b15 : Form := ⟨3669777436333177234,4674604471815241728⟩
private def g15_0 : Form := ⟨3603469152411915519824434,4590140221349295147712512⟩
private theorem g15_0_ticket (n : ℕ) : Ticket (value g15_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_1 : Form := ⟨922488103017450373126424626,1175075896665419557814403072⟩
private theorem g15_1_ticket (n : ℕ) : Ticket (value g15_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_2 : Form := ⟨1167524005381460629212307762,1487205431717171627858853888⟩
private theorem g15_2_ticket (n : ℕ) : Ticket (value g15_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_3 : Form := ⟨230622025754362593427416370,293768974166354889453600768⟩
private theorem g15_3_ticket (n : ℕ) : Ticket (value g15_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_4 : Form := ⟨6840960969031995874332466,8714094326467802506985472⟩
private theorem g15_4_ticket (n : ℕ) : Ticket (value g15_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_5 : Form := ⟨51249339056525020764440626,65281994259189975434133504⟩
private theorem g15_5_ticket (n : ℕ) : Ticket (value g15_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:50:6. -/
theorem pay15 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer15 n)) : Q P (buyer15 n) := by
  apply transfer inv low (by constructor <;> unfold buyer15 <;> omega) (by unfold buyer15; omega)
  intro budget
  have paid0 : Q P (value g15_0 n) :=
    cheap (x:=buyer15 n) low (g15_0_ticket n)
      (by unfold buyer15 g15_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g15_0 ⟨3181440387034435505,4052555153018976267⟩ ⟨9544321161103306523,12157665459056928801⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g15_1 n) :=
    cheap (x:=buyer15 n) low (g15_1_ticket n)
      (by unfold buyer15 g15_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g15_1 ⟨3181440387034435505,4052555153018976267⟩ ⟨353493376337159501,450283905890997363⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g15_2 n) :=
    cheap (x:=buyer15 n) low (g15_2_ticket n)
      (by unfold buyer15 g15_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g15_2 ⟨85898890449929758682,109418989131512359209⟩ ⟨353493376337159501,450283905890997363⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g15_3 n) :=
    cheap (x:=buyer15 n) low (g15_3_ticket n)
      (by unfold buyer15 g15_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g15_3 ⟨85898890449929758682,109418989131512359209⟩ ⟨773090014049367828133,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g15_4 n) :=
    cheap (x:=buyer15 n) low (g15_4_ticket n)
      (by unfold buyer15 g15_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g15_4 ⟨28632963483309919562,36472996377170786403⟩ ⟨773090014049367828133,984770902183611232881⟩
    67 67 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g15_5 n) :=
    cheap (x:=buyer15 n) low (g15_5_ticket n)
      (by unfold buyer15 g15_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g15_5 ⟨28632963483309919562,36472996377170786403⟩ ⟨6957810126444310455266,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b15 ⟨6957810126444310455266,8862938119652501095929⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b15) ⟨9544321161103306523,12157665459056928801⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b15 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths1
