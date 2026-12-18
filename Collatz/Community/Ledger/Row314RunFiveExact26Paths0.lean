import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths0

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


abbrev buyer0 (n : ℕ) : ℕ := 419466514524141970+584325558976905216*n
private def b0 : Form := ⟨419466514524141970,584325558976905216⟩
private def g0_0 : Form := ⟨411887279754983737430578,573767527668661893464064⟩
private theorem g0_0_ticket (n : ℕ) : Ticket (value g0_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_1 : Form := ⟨15621206461818642488572210,21760664753063325144711168⟩
private theorem g0_1_ticket (n : ℕ) : Ticket (value g0_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g0_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨413820649830994141,576460752303423488⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g0_2 : Form := ⟨23431809692727963733616434,32640997129594987717066752⟩
private theorem g0_2_ticket (n : ℕ) : Ticket (value g0_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_3 : Form := ⟨59311768284717658200716338,82622523984287312658825216⟩
private theorem g0_3_ticket (n : ℕ) : Ticket (value g0_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_4 : Form := ⟨11715904846363981866808114,16320498564797493858533376⟩
private theorem g0_4_ticket (n : ℕ) : Ticket (value g0_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2:2. -/
theorem pay0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer0 n)) : Q P (buyer0 n) := by
  apply transfer inv low (by constructor <;> unfold buyer0 <;> omega) (by unfold buyer0; omega)
  intro budget
  have paid0 : Q P (value g0_0 n) :=
    cheap (x:=buyer0 n) low (g0_0_ticket n)
      (by unfold buyer0 g0_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g0_0 ⟨323242784178603173,450283905890997363⟩ ⟨2909185057607428576,4052555153018976267⟩
    71 71 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g0_1 n) :=
    cheap (x:=buyer0 n) low (g0_1_ticket n)
      (by unfold buyer0 g0_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g0_1 ⟨323242784178603173,450283905890997363⟩ ⟨8727555172822285655,12157665459056928801⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g0_2 n) :=
    cheap (x:=buyer0 n) low (g0_2_ticket n)
      (by unfold buyer0 g0_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g0_2 ⟨8727555172822285655,12157665459056928801⟩ ⟨57261489488887016178188,79766443076872509863361⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g0_3 n) :=
    cheap (x:=buyer0 n) low (g0_3_ticket n)
      (by unfold buyer0 g0_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g0_3 ⟨57261489488887016178188,79766443076872509863361⟩ ⟨57261489488887016178182,79766443076872509863361⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g0_4 n) :=
    cheap (x:=buyer0 n) low (g0_4_ticket n)
      (by unfold buyer0 g0_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g0_4 ⟨235643989666201714666,328256967394537077627⟩ ⟨57261489488887016178182,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b0 ⟨235643989666201714666,328256967394537077627⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b0) ⟨2909185057607428576,4052555153018976267⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b0 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer1 (n : ℕ) : ℕ := 127303735035689362+1168651117953810432*n
private def b1 : Form := ⟨127303735035689362,1168651117953810432⟩
private def g1_0 : Form := ⟨125003515920652790698546,1147535055337323786928128⟩
private theorem g1_0_ticket (n : ℕ) : Ticket (value g1_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_1 : Form := ⟨32000900075687114470197298,293768974166354889453600768⟩
private theorem g1_1_ticket (n : ℕ) : Ticket (value g1_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_2 : Form := ⟨32000900075687113472643634,293768974166354889453600768⟩
private theorem g1_2_ticket (n : ℕ) : Ticket (value g1_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_3 : Form := ⟨10666966691895704436904498,97922991388784963151200256⟩
private theorem g1_3_ticket (n : ℕ) : Ticket (value g1_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_4 : Form := ⟨79103787418538090442802,726174527205650208915456⟩
private theorem g1_4_ticket (n : ℕ) : Ticket (value g1_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_5 : Form := ⟨400462923806349082866226,3676258543978604182634496⟩
private theorem g1_5_ticket (n : ℕ) : Ticket (value g1_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_6 : Form := ⟨72002025170296009351045426,660980191874298501270601728⟩
private theorem g1_6_ticket (n : ℕ) : Ticket (value g1_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_7 : Form := ⟨14222622255860940122753074,130563988518379950868267008⟩
private theorem g1_7_ticket (n : ℕ) : Ticket (value g1_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:0:3. -/
theorem pay1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer1 n)) : Q P (buyer1 n) := by
  apply transfer inv low (by constructor <;> unfold buyer1 <;> omega) (by unfold buyer1; omega)
  intro budget
  have paid0 : Q P (value g1_0 n) :=
    cheap (x:=buyer1 n) low (g1_0_ticket n)
      (by unfold buyer1 g1_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g1_0 ⟨49050415616552246,450283905890997363⟩ ⟨1324361221646910664,12157665459056928801⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g1_1 n) :=
    cheap (x:=buyer1 n) low (g1_1_ticket n)
      (by unfold buyer1 g1_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g1_1 ⟨49050415616552246,450283905890997363⟩ ⟨16350138538850749,150094635296999121⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g1_2 n) :=
    cheap (x:=buyer1 n) low (g1_2_ticket n)
      (by unfold buyer1 g1_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g1_2 ⟨16350138538850749,150094635296999121⟩ ⟨1324361221646910587,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g1_3 n) :=
    cheap (x:=buyer1 n) low (g1_3_ticket n)
      (by unfold buyer1 g1_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g1_3 ⟨441453740548970195,4052555153018976267⟩ ⟨1324361221646910587,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g1_4 n) :=
    cheap (x:=buyer1 n) low (g1_4_ticket n)
      (by unfold buyer1 g1_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g1_4 ⟨441453740548970195,4052555153018976267⟩ ⟨107273258953399755739,984770902183611232881⟩
    65 65 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g1_5 n) :=
    cheap (x:=buyer1 n) low (g1_5_ticket n)
      (by unfold buyer1 g1_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g1_5 ⟨107273258953399755739,984770902183611232881⟩ ⟨441453740548970222,4052555153018976267⟩
    61 61 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g1_6 n) :=
    cheap (x:=buyer1 n) low (g1_6_ticket n)
      (by unfold buyer1 g1_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g1_6 ⟨441453740548970222,4052555153018976267⟩ ⟨3973083664940731985,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g1_7 n) :=
    cheap (x:=buyer1 n) low (g1_7_ticket n)
      (by unfold buyer1 g1_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g1_7 ⟨3973083664940731985,36472996377170786403⟩ ⟨107273258953399763779,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b1 ⟨107273258953399763779,984770902183611232881⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b1) ⟨1324361221646910664,12157665459056928801⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b1 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer2 (n : ℕ) : ℕ := 711629294012594578+1168651117953810432*n
private def b2 : Form := ⟨711629294012594578,1168651117953810432⟩
private def g2_0 : Form := ⟨698771043589314684162610,1147535055337323786928128⟩
private theorem g2_0_ticket (n : ℕ) : Ticket (value g2_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_1 : Form := ⟨178885387158864559196997682,293768974166354889453600768⟩
private theorem g2_1_ticket (n : ℕ) : Ticket (value g2_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_2 : Form := ⟨119256924772576351433788210,195845982777569926302400512⟩
private theorem g2_2_ticket (n : ℕ) : Ticket (value g2_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_3 : Form := ⟨10073664881080428565414450,16543163447903718821855232⟩
private theorem g2_3_ticket (n : ℕ) : Ticket (value g2_3 n) := by
  let r := Row314JointInterior.b124416_44722[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_3) (r:=r) .b124416_44722Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_4 : Form := ⟨75467272707645971450597938,123933785976430968988237824⟩
private theorem g2_4_ticket (n : ℕ) : Ticket (value g2_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_5 : Form := ⟨39752308257525450056807218,65281994259189975434133504⟩
private theorem g2_5_ticket (n : ℕ) : Ticket (value g2_5 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_5) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_6 : Form := ⟨2484519266095340685398578,4080124641199373464633344⟩
private theorem g2_6_ticket (n : ℕ) : Ticket (value g2_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_7 : Form := ⟨41455411033252729492018,68078861925529707085824⟩
private theorem g2_7_ticket (n : ℕ) : Ticket (value g2_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_8 : Form := ⟨2795084174357253996712498,4590140221349295147712512⟩
private theorem g2_8_ticket (n : ℕ) : Ticket (value g2_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_9 : Form := ⟨636036932120406243472170802,1044511908147039606946136064⟩
private theorem g2_9_ticket (n : ℕ) : Ticket (value g2_9 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_9) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_10 : Form := ⟨3726778899143007728185906,6120186961799060196950016⟩
private theorem g2_10_ticket (n : ℕ) : Ticket (value g2_10 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_10) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_11 : Form := ⟨310564908261917310682162,510015580149921683079168⟩
private theorem g2_11_ticket (n : ℕ) : Ticket (value g2_11 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_11) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_12 : Form := ⟨402492121107445259986346290,660980191874298501270601728⟩
private theorem g2_12_ticket (n : ℕ) : Ticket (value g2_12 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_12) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_13 : Form := ⟨79504616515050915556886578,130563988518379950868267008⟩
private theorem g2_13_ticket (n : ℕ) : Ticket (value g2_13 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_13) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4:3. -/
theorem pay2 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer2 n)) : Q P (buyer2 n) := by
  apply transfer inv low (by constructor <;> unfold buyer2 <;> omega) (by unfold buyer2; omega)
  intro budget
  have paid0 : Q P (value g2_0 n) :=
    cheap (x:=buyer2 n) low (g2_0_ticket n)
      (by unfold buyer2 g2_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g2_0 ⟨91397456187350309,150094635296999121⟩ ⟨22209581853526125194,36472996377170786403⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g2_1 n) :=
    cheap (x:=buyer2 n) low (g2_1_ticket n)
      (by unfold buyer2 g2_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g2_1 ⟨91397456187350309,150094635296999121⟩ ⟨274192368562050929,450283905890997363⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g2_2 n) :=
    cheap (x:=buyer2 n) low (g2_2_ticket n)
      (by unfold buyer2 g2_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g2_2 ⟨274192368562050929,450283905890997363⟩ ⟨22209581853526121111,36472996377170786403⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g2_3 n) :=
    cheap (x:=buyer2 n) low (g2_3_ticket n)
      (by unfold buyer2 g2_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g2_3 ⟨274192368562050878,450283905890997363⟩ ⟨22209581853526121111,36472996377170786403⟩
    60 60 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g2_4 n) :=
    cheap (x:=buyer2 n) low (g2_4_ticket n)
      (by unfold buyer2 g2_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g2_4 ⟨274192368562050878,450283905890997363⟩ ⟨274192368562050875,450283905890997363⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g2_5 n) :=
    cheap (x:=buyer2 n) low (g2_5_ticket n)
      (by unfold buyer2 g2_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g2_5 ⟨822577105686152648,1350851717672992089⟩ ⟨274192368562050875,450283905890997363⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g2_6 n) :=
    cheap (x:=buyer2 n) low (g2_6_ticket n)
      (by unfold buyer2 g2_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g2_6 ⟨3385090969901864,5559060566555523⟩ ⟨822577105686152648,1350851717672992089⟩
    77 77 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g2_7 n) :=
    cheap (x:=buyer2 n) low (g2_7_ticket n)
      (by unfold buyer2 g2_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g2_7 ⟨3385090969901864,5559060566555523⟩ ⟨30465818729116718,50031545098999707⟩
    60 60 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g2_8 n) :=
    cheap (x:=buyer2 n) low (g2_8_ticket n)
      (by unfold buyer2 g2_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g2_8 ⟨2467731317058454160,4052555153018976267⟩ ⟨30465818729116718,50031545098999707⟩
    74 74 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g2_9 n) :=
    cheap (x:=buyer2 n) low (g2_9_ticket n)
      (by unfold buyer2 g2_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g2_9 ⟨3385090969901860,5559060566555523⟩ ⟨2467731317058454160,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g2_10 n) :=
    cheap (x:=buyer2 n) low (g2_10_ticket n)
      (by unfold buyer2 g2_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g2_10 ⟨3385090969901860,5559060566555523⟩ ⟨822577105686151919,1350851717672992089⟩
    76 76 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g2_11 n) :=
    cheap (x:=buyer2 n) low (g2_11_ticket n)
      (by unfold buyer2 g2_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g2_11 ⟨822577105686152785,1350851717672992089⟩ ⟨822577105686151919,1350851717672992089⟩
    74 74 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g2_12 n) :=
    cheap (x:=buyer2 n) low (g2_12_ticket n)
      (by unfold buyer2 g2_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g2_12 ⟨822577105686152785,1350851717672992089⟩ ⟨66628745560578375560,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g2_13 n) :=
    cheap (x:=buyer2 n) low (g2_13_ticket n)
      (by unfold buyer2 g2_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g2_13 ⟨66628745560578375560,109418989131512359209⟩ ⟨1798976130135616140659,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid13
  have lo := Row314DyadicAnchor.contact inv b2 ⟨1798976130135616140659,2954312706550833698643⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b2) ⟨22209581853526125194,36472996377170786403⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b2 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.trans (edge8.symm.trans (edge9.symm.trans (edge10.trans (edge11.symm.trans (edge12.trans (edge13)))))))))))))).symm.trans hi.symm)


abbrev buyer3 (n : ℕ) : ℕ := 1149873463245273490+1168651117953810432*n
private def b3 : Form := ⟨1149873463245273490,1168651117953810432⟩
private def g3_0 : Form := ⟨1129096689340811104260658,1147535055337323786928128⟩
private theorem g3_0_ticket (n : ℕ) : Ticket (value g3_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_1 : Form := ⟨42822037403147798919461170,43521329506126650289422336⟩
private theorem g3_1_ticket (n : ℕ) : Ticket (value g3_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g3_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨1134396590210273501,1152921504606846976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g3_2 : Form := ⟨64233056104721698379949874,65281994259189975434133504⟩
private theorem g3_2_ticket (n : ℕ) : Ticket (value g3_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_3 : Form := ⟨162589923265076799024247858,165245047968574625317650432⟩
private theorem g3_3_ticket (n : ℕ) : Ticket (value g3_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_4 : Form := ⟨32116528052360849189974834,32640997129594987717066752⟩
private theorem g3_4_ticket (n : ℕ) : Ticket (value g3_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7:3. -/
theorem pay3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer3 n)) : Q P (buyer3 n) := by
  apply transfer inv low (by constructor <;> unfold buyer3 <;> omega) (by unfold buyer3; omega)
  intro budget
  have paid0 : Q P (value g3_0 n) :=
    cheap (x:=buyer3 n) low (g3_0_ticket n)
      (by unfold buyer3 g3_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g3_0 ⟨1329146499813524815,1350851717672992089⟩ ⟨107660866484895510284,109418989131512359209⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g3_1 n) :=
    cheap (x:=buyer3 n) low (g3_1_ticket n)
      (by unfold buyer3 g3_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g3_1 ⟨1329146499813524815,1350851717672992089⟩ ⟨107660866484895509954,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g3_2 n) :=
    cheap (x:=buyer3 n) low (g3_2_ticket n)
      (by unfold buyer3 g3_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g3_2 ⟨107660866484895509954,109418989131512359209⟩ ⟨8720530185276536305966,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g3_3 n) :=
    cheap (x:=buyer3 n) low (g3_3_ticket n)
      (by unfold buyer3 g3_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g3_3 ⟨8720530185276536305966,8862938119652501095929⟩ ⟨235454315002466480261075,239299329230617529590083⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g3_4 n) :=
    cheap (x:=buyer3 n) low (g3_4_ticket n)
      (by unfold buyer3 g3_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g3_4 ⟨322982599454686530850,328256967394537077627⟩ ⟨235454315002466480261075,239299329230617529590083⟩
    80 80 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b3 ⟨322982599454686530850,328256967394537077627⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b3) ⟨107660866484895510284,109418989131512359209⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b3 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer4 (n : ℕ) : ℕ := 1734199022222178706+2337302235907620864*n
private def b4 : Form := ⟨1734199022222178706,2337302235907620864⟩
private def g4_0 : Form := ⟨1702864217009472997724722,2295070110674647573856256⟩
private theorem g4_0_ticket (n : ℕ) : Ticket (value g4_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_1 : Form := ⟨435933239554425087468898354,587537948332709778907201536⟩
private theorem g4_1_ticket (n : ℕ) : Ticket (value g4_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_2 : Form := ⟨551728006311069252052001074,743602715858585813929426944⟩
private theorem g4_2_ticket (n : ℕ) : Ticket (value g4_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_3 : Form := ⟨3232781286978921398783794,4357047163233901253492736⟩
private theorem g4_3_ticket (n : ℕ) : Ticket (value g4_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_4 : Form := ⟨24218513308579171561244722,32640997129594987717066752⟩
private theorem g4_4_ticket (n : ℕ) : Ticket (value g4_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:11:4. -/
theorem pay4 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer4 n)) : Q P (buyer4 n) := by
  apply transfer inv low (by constructor <;> unfold buyer4 <;> omega) (by unfold buyer4; omega)
  intro budget
  have paid0 : Q P (value g4_0 n) :=
    cheap (x:=buyer4 n) low (g4_0_ticket n)
      (by unfold buyer4 g4_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g4_0 ⟨9020575613925093869,12157665459056928801⟩ ⟨27061726841775281648,36472996377170786403⟩
    73 73 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g4_1 n) :=
    cheap (x:=buyer4 n) low (g4_1_ticket n)
      (by unfold buyer4 g4_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g4_1 ⟨9020575613925093869,12157665459056928801⟩ ⟨1002286179325010432,1350851717672992089⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g4_2 n) :=
    cheap (x:=buyer4 n) low (g4_2_ticket n)
      (by unfold buyer4 g4_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g4_2 ⟨9020575613925093877,12157665459056928801⟩ ⟨1002286179325010432,1350851717672992089⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g4_3 n) :=
    cheap (x:=buyer4 n) low (g4_3_ticket n)
      (by unfold buyer4 g4_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g4_3 ⟨9020575613925093878,12157665459056928801⟩ ⟨9020575613925093877,12157665459056928801⟩
    66 66 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g4_4 n) :=
    cheap (x:=buyer4 n) low (g4_4_ticket n)
      (by unfold buyer4 g4_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g4_4 ⟨9020575613925093878,12157665459056928801⟩ ⟨2191999874183797813487,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b4 ⟨2191999874183797813487,2954312706550833698643⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b4) ⟨27061726841775281648,36472996377170786403⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b4 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer5 (n : ℕ) : ℕ := 2026361801710631314+2337302235907620864*n
private def b5 : Form := ⟨2026361801710631314,2337302235907620864⟩
private def g5_0 : Form := ⟨1989747980843803944456754,2295070110674647573856256⟩
private theorem g5_0_ticket (n : ℕ) : Ticket (value g5_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_1 : Form := ⟨75463034532742786636527922,87042659012253300578844672⟩
private theorem g5_1_ticket (n : ℕ) : Ticket (value g5_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g5_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨1999087718665408733,2305843009213693952⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g5_2 : Form := ⟨113194551799114179955550002,130563988518379950868267008⟩
private theorem g5_2_ticket (n : ℕ) : Ticket (value g5_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_3 : Form := ⟨286523709241507768012485682,330490095937149250635300864⟩
private theorem g5_3_ticket (n : ℕ) : Ticket (value g5_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_4 : Form := ⟨56597275899557089977774898,65281994259189975434133504⟩
private theorem g5_4_ticket (n : ℕ) : Ticket (value g5_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:13:4. -/
theorem pay5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer5 n)) : Q P (buyer5 n) := by
  apply transfer inv low (by constructor <;> unfold buyer5 <;> omega) (by unfold buyer5; omega)
  intro budget
  have paid0 : Q P (value g5_0 n) :=
    cheap (x:=buyer5 n) low (g5_0_ticket n)
      (by unfold buyer5 g5_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g5_0 ⟨1171142644034134441,1350851717672992089⟩ ⟨94862554166764889846,109418989131512359209⟩
    73 73 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g5_1 n) :=
    cheap (x:=buyer5 n) low (g5_1_ticket n)
      (by unfold buyer5 g5_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g5_1 ⟨1171142644034134441,1350851717672992089⟩ ⟨284587662500294669041,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g5_2 n) :=
    cheap (x:=buyer5 n) low (g5_2_ticket n)
      (by unfold buyer5 g5_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g5_2 ⟨284587662500294669041,328256967394537077627⟩ ⟨69154801987571604575608,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g5_3 n) :=
    cheap (x:=buyer5 n) low (g5_3_ticket n)
      (by unfold buyer5 g5_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g5_3 ⟨69154801987571604575608,79766443076872509863361⟩ ⟨622393217888144441180456,717897987691852588770249⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g5_4 n) :=
    cheap (x:=buyer5 n) low (g5_4_ticket n)
      (by unfold buyer5 g5_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g5_4 ⟨94862554166764889845,109418989131512359209⟩ ⟨622393217888144441180456,717897987691852588770249⟩
    81 81 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b5 ⟨94862554166764889845,109418989131512359209⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b5) ⟨94862554166764889846,109418989131512359209⟩
    42 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b5 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer6 (n : ℕ) : ℕ := 273385124779915666+4674604471815241728*n
private def b6 : Form := ⟨273385124779915666,4674604471815241728⟩
private def g6_0 : Form := ⟨268445397837818264064562,4590140221349295147712512⟩
private theorem g6_0_ticket (n : ℕ) : Ticket (value g6_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_1 : Form := ⟨10181040273552811202394418,174085318024506601157689344⟩
private theorem g6_1_ticket (n : ℕ) : Ticket (value g6_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g6_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨269705461755138269,4611686018427387904⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g6_2 : Form := ⟨15271560410329216804349746,261127977036759901736534016⟩
private theorem g6_2_ticket (n : ℕ) : Ticket (value g6_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_3 : Form := ⟨38656137288645830036010034,660980191874298501270601728⟩
private theorem g6_3_ticket (n : ℕ) : Ticket (value g6_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_4 : Form := ⟨7635780205164608402174770,130563988518379950868267008⟩
private theorem g6_4_ticket (n : ℕ) : Ticket (value g6_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1:5. -/
theorem pay6 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer6 n)) : Q P (buyer6 n) := by
  apply transfer inv low (by constructor <;> unfold buyer6 <;> omega) (by unfold buyer6; omega)
  intro budget
  have paid0 : Q P (value g6_0 n) :=
    cheap (x:=buyer6 n) low (g6_0_ticket n)
      (by unfold buyer6 g6_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g6_0 ⟨26333975963231729,450283905890997363⟩ ⟨711017351007256691,12157665459056928801⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g6_1 n) :=
    cheap (x:=buyer6 n) low (g6_1_ticket n)
      (by unfold buyer6 g6_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g6_1 ⟨26333975963231729,450283905890997363⟩ ⟨57592405431587791232,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g6_2 n) :=
    cheap (x:=buyer6 n) low (g6_2_ticket n)
      (by unfold buyer6 g6_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g6_2 ⟨57592405431587791232,984770902183611232881⟩ ⟨4664984839958611089044,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g6_3 n) :=
    cheap (x:=buyer6 n) low (g6_3_ticket n)
      (by unfold buyer6 g6_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g6_3 ⟨4664984839958611089044,79766443076872509863361⟩ ⟨125954590678882499404154,2153693963075557766310747⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g6_4 n) :=
    cheap (x:=buyer6 n) low (g6_4_ticket n)
      (by unfold buyer6 g6_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g6_4 ⟨57592405431587791973,984770902183611232881⟩ ⟨125954590678882499404154,2153693963075557766310747⟩
    82 82 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b6 ⟨57592405431587791973,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b6) ⟨711017351007256691,12157665459056928801⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b6 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer7 (n : ℕ) : ℕ := 2902850140175989138+4674604471815241728*n
private def b7 : Form := ⟨2902850140175989138,4674604471815241728⟩
private def g7_0 : Form := ⟨2850399272346796784652850,4590140221349295147712512⟩
private theorem g7_0_ticket (n : ℕ) : Ticket (value g7_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_1 : Form := ⟨14430146316255658725248818,23237584870580806685294592⟩
private theorem g7_1_ticket (n : ℕ) : Ticket (value g7_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g7_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨127422777072197054,205195258022068224⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g7_2 : Form := ⟨779227901077805571155152690,1254829583011363561005907968⟩
private theorem g7_2_ticket (n : ℕ) : Ticket (value g7_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_3 : Form := ⟨1729664506597404389954851378,2785365088392105618523029504⟩
private theorem g7_3_ticket (n : ℕ) : Ticket (value g7_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:19:5. -/
theorem pay7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer7 n)) : Q P (buyer7 n) := by
  apply transfer inv low (by constructor <;> unfold buyer7 <;> omega) (by unfold buyer7; omega)
  intro budget
  have paid0 : Q P (value g7_0 n) :=
    cheap (x:=buyer7 n) low (g7_0_ticket n)
      (by unfold buyer7 g7_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g7_0 ⟨7549704171726779135,12157665459056928801⟩ ⟨203842012636623036824,328256967394537077627⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g7_1 n) :=
    cheap (x:=buyer7 n) low (g7_1_ticket n)
      (by unfold buyer7 g7_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g7_1 ⟨7549704171726779134,12157665459056928801⟩ ⟨7549704171726779135,12157665459056928801⟩
    70 70 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g7_2 n) :=
    cheap (x:=buyer7 n) low (g7_2_ticket n)
      (by unfold buyer7 g7_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g7_2 ⟨1834578113729607329462,2954312706550833698643⟩ ⟨7549704171726779134,12157665459056928801⟩
    71 71 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g7_3 n) :=
    cheap (x:=buyer7 n) low (g7_3_ticket n)
      (by unfold buyer7 g7_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g7_3 ⟨611526037909869110468,984770902183611232881⟩ ⟨1834578113729607329462,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b7 ⟨611526037909869110468,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b7) ⟨203842012636623036824,328256967394537077627⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b7 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths0
