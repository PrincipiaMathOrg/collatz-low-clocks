import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths7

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


abbrev buyer56 (n : ℕ) : ℕ := 4765387859414874514+18698417887260966912*n
private def b56 : Form := ⟨4765387859414874514,18698417887260966912⟩
private def g56_0 : Form := ⟨224605596805951515363339058,881306922499064668360802304⟩
private theorem g56_0_ticket (n : ℕ) : Ticket (value g56_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_1 : Form := ⟨2129593806752725478671796530,8356095265176316855569088512⟩
private theorem g56_1_ticket (n : ℕ) : Ticket (value g56_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_2 : Form := ⟨449211193611903030661067314,1762613844998129336721604608⟩
private theorem g56_2_ticket (n : ℕ) : Ticket (value g56_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_3 : Form := ⟨1064796903376362739344752434,4178047632588158427784544256⟩
private theorem g56_3_ticket (n : ℕ) : Ticket (value g56_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_4 : Form := ⟨66549806461022671247657266,261127977036759901736534016⟩
private theorem g56_4_ticket (n : ℕ) : Ticket (value g56_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:65:8. -/
theorem pay56 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer56 n)) : Q P (buyer56 n) := by
  apply transfer inv low (by constructor <;> unfold buyer56 <;> omega) (by unfold buyer56; omega)
  intro budget
  have paid0 : Q P (value g56_0 n) :=
    cheap (x:=buyer56 n) low (g56_0_ticket n)
      (by unfold buyer56 g56_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g56_0 ⟨9295330502302330652,36472996377170786403⟩ ⟨27885991506906991976,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g56_1 n) :=
    cheap (x:=buyer56 n) low (g56_1_ticket n)
      (by unfold buyer56 g56_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g56_1 ⟨9295330502302330652,36472996377170786403⟩ ⟨3098443500767443550,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g56_2 n) :=
    cheap (x:=buyer56 n) low (g56_2_ticket n)
      (by unfold buyer56 g56_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g56_2 ⟨548879970830450322528208,2153693963075557766310747⟩ ⟨3098443500767443550,12157665459056928801⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g56_3 n) :=
    cheap (x:=buyer56 n) low (g56_3_ticket n)
      (by unfold buyer56 g56_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g56_3 ⟨9295330502302330655,36472996377170786403⟩ ⟨548879970830450322528208,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g56_4 n) :=
    cheap (x:=buyer56 n) low (g56_4_ticket n)
      (by unfold buyer56 g56_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g56_4 ⟨752921770686488783302,2954312706550833698643⟩ ⟨9295330502302330655,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b56 ⟨752921770686488783302,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b56) ⟨27885991506906991976,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b56 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer57 (n : ℕ) : ℕ := 5422754113263892882+18698417887260966912*n
private def b57 : Form := ⟨5422754113263892882,18698417887260966912⟩
private def g57_0 : Form := ⟨5324771735417901200216626,18360560885397180590850048⟩
private theorem g57_0_ticket (n : ℕ) : Ticket (value g57_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_1 : Form := ⟨1363141564266982707306825778,4700303586661678231257612288⟩
private theorem g57_1_ticket (n : ℕ) : Ticket (value g57_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_2 : Form := ⟨605840695229770092023150386,2089023816294079213892272128⟩
private theorem g57_2_ticket (n : ℕ) : Ticket (value g57_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_3 : Form := ⟨50486724602480840995491634,174085318024506601157689344⟩
private theorem g57_3_ticket (n : ℕ) : Ticket (value g57_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_4 : Form := ⟨302920347614885046061000498,1044511908147039606946136064⟩
private theorem g57_4_ticket (n : ℕ) : Ticket (value g57_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_5 : Form := ⟨766767129900177772841907250,2643920767497194005082406912⟩
private theorem g57_5_ticket (n : ℕ) : Ticket (value g57_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_6 : Form := ⟨151460173807442523030500146,522255954073519803473068032⟩
private theorem g57_6_ticket (n : ℕ) : Ticket (value g57_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:74:8. -/
theorem pay57 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer57 n)) : Q P (buyer57 n) := by
  apply transfer inv low (by constructor <;> unfold buyer57 <;> omega) (by unfold buyer57; omega)
  intro budget
  have paid0 : Q P (value g57_0 n) :=
    cheap (x:=buyer57 n) low (g57_0_ticket n)
      (by unfold buyer57 g57_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g57_0 ⟨3525861427062413705,12157665459056928801⟩ ⟨285594775592055510176,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g57_1 n) :=
    cheap (x:=buyer57 n) low (g57_1_ticket n)
      (by unfold buyer57 g57_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g57_1 ⟨3525861427062413705,12157665459056928801⟩ ⟨43529153420523626,150094635296999121⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g57_2 n) :=
    cheap (x:=buyer57 n) low (g57_2_ticket n)
      (by unfold buyer57 g57_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g57_2 ⟨43529153420523626,150094635296999121⟩ ⟨1175287142354137901,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g57_3 n) :=
    cheap (x:=buyer57 n) low (g57_3_ticket n)
      (by unfold buyer57 g57_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g57_3 ⟨10577584281187241111,36472996377170786403⟩ ⟨1175287142354137901,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g57_4 n) :=
    cheap (x:=buyer57 n) low (g57_4_ticket n)
      (by unfold buyer57 g57_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g57_4 ⟨10577584281187241111,36472996377170786403⟩ ⟨69399530468869488926552,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g57_5 n) :=
    cheap (x:=buyer57 n) low (g57_5_ticket n)
      (by unfold buyer57 g57_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g57_5 ⟨69399530468869488926552,239299329230617529590083⟩ ⟨208198591406608466779654,717897987691852588770249⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g57_6 n) :=
    cheap (x:=buyer57 n) low (g57_6_ticket n)
      (by unfold buyer57 g57_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g57_6 ⟨856784326776166530521,2954312706550833698643⟩ ⟨208198591406608466779654,717897987691852588770249⟩
    84 84 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b57 ⟨856784326776166530521,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b57) ⟨285594775592055510176,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b57 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer58 (n : ℕ) : ℕ := 6226201756857137554+18698417887260966912*n
private def b58 : Form := ⟨6226201756857137554,18698417887260966912⟩
private def g58_0 : Form := ⟨6113702085962311303729714,18360560885397180590850048⟩
private theorem g58_0_ticket (n : ℕ) : Ticket (value g58_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_1 : Form := ⟨1565107734006351693806176306,4700303586661678231257612288⟩
private theorem g58_1_ticket (n : ℕ) : Ticket (value g58_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_2 : Form := ⟨463735624890770871850109746,1392682544196052809261514752⟩
private theorem g58_2_ticket (n : ℕ) : Ticket (value g58_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_3 : Form := ⟨521702578002117230882230834,1566767862220559410419204096⟩
private theorem g58_3_ticket (n : ℕ) : Ticket (value g58_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_4 : Form := ⟨3868827101273025118220338,11618792435290403342647296⟩
private theorem g58_4_ticket (n : ℕ) : Ticket (value g58_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_5 : Form := ⟨19585937200194689660990002,58820136703657666922151936⟩
private theorem g58_5_ticket (n : ℕ) : Ticket (value g58_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_6 : Form := ⟨3521492401514291312856998194,10575683069988776020329627648⟩
private theorem g58_6_ticket (n : ℕ) : Ticket (value g58_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_7 : Form := ⟨695603437336156308716521522,2089023816294079213892272128⟩
private theorem g58_7_ticket (n : ℕ) : Ticket (value g58_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:85:8. -/
theorem pay58 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer58 n)) : Q P (buyer58 n) := by
  apply transfer inv low (by constructor <;> unfold buyer58 <;> omega) (by unfold buyer58; omega)
  intro budget
  have paid0 : Q P (value g58_0 n) :=
    cheap (x:=buyer58 n) low (g58_0_ticket n)
      (by unfold buyer58 g58_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g58_0 ⟨36434350032806395019,109418989131512359209⟩ ⟨327909150295257555341,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g58_1 n) :=
    cheap (x:=buyer58 n) low (g58_1_ticket n)
      (by unfold buyer58 g58_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g58_1 ⟨36434350032806395019,109418989131512359209⟩ ⟨49978532280941557,150094635296999121⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g58_2 n) :=
    cheap (x:=buyer58 n) low (g58_2_ticket n)
      (by unfold buyer58 g58_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g58_2 ⟨4048261114756266112,12157665459056928801⟩ ⟨49978532280941557,150094635296999121⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g58_3 n) :=
    cheap (x:=buyer58 n) low (g58_3_ticket n)
      (by unfold buyer58 g58_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g58_3 ⟨36434350032806394992,109418989131512359209⟩ ⟨4048261114756266112,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g58_4 n) :=
    cheap (x:=buyer58 n) low (g58_4_ticket n)
      (by unfold buyer58 g58_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g58_4 ⟨36434350032806394992,109418989131512359209⟩ ⟨2951182352657317993502,8862938119652501095929⟩
    69 69 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g58_5 n) :=
    cheap (x:=buyer58 n) low (g58_5_ticket n)
      (by unfold buyer58 g58_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g58_5 ⟨2951182352657317993502,8862938119652501095929⟩ ⟨12144783344268798350,36472996377170786403⟩
    65 65 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g58_6 n) :=
    cheap (x:=buyer58 n) low (g58_6_ticket n)
      (by unfold buyer58 g58_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g58_6 ⟨12144783344268798350,36472996377170786403⟩ ⟨327909150295257555325,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g58_7 n) :=
    cheap (x:=buyer58 n) low (g58_7_ticket n)
      (by unfold buyer58 g58_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g58_7 ⟨327909150295257555325,984770902183611232881⟩ ⟨2951182352657317998025,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b58 ⟨2951182352657317998025,8862938119652501095929⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b58) ⟨327909150295257555341,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b58 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer59 (n : ℕ) : ℕ := 7175730790194608530+18698417887260966912*n
private def b59 : Form := ⟨7175730790194608530,18698417887260966912⟩
private def g59_0 : Form := ⟨7046074318423886880608818,18360560885397180590850048⟩
private theorem g59_0_ticket (n : ℕ) : Ticket (value g59_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_1 : Form := ⟨1803795025516515041487226930,4700303586661678231257612288⟩
private theorem g59_1_ticket (n : ℕ) : Ticket (value g59_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_2 : Form := ⟨481555141699782519085146418,1254829583011363561005907968⟩
private theorem g59_2_ticket (n : ℕ) : Ticket (value g59_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_3 : Form := ⟨380488013194889891622831922,991470287811447751905902592⟩
private theorem g59_3_ticket (n : ℕ) : Ticket (value g59_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_4 : Form := ⟨1926220566799130076137115442,5019318332045454244023631872⟩
private theorem g59_4_ticket (n : ℕ) : Ticket (value g59_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_5 : Form := ⟨4275662282705813431886058034,11141460353568422474092118016⟩
private theorem g59_5_ticket (n : ℕ) : Ticket (value g59_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:98:8. -/
theorem pay59 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer59 n)) : Q P (buyer59 n) := by
  apply transfer inv low (by constructor <;> unfold buyer59 <;> omega) (by unfold buyer59; omega)
  intro budget
  have paid0 : Q P (value g59_0 n) :=
    cheap (x:=buyer59 n) low (g59_0_ticket n)
      (by unfold buyer59 g59_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g59_0 ⟨4665642563849000779,12157665459056928801⟩ ⟨377917047671769063260,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g59_1 n) :=
    cheap (x:=buyer59 n) low (g59_1_ticket n)
      (by unfold buyer59 g59_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g59_1 ⟨4665642563849000779,12157665459056928801⟩ ⟨1555214187949666928,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g59_2 n) :=
    cheap (x:=buyer59 n) low (g59_2_ticket n)
      (by unfold buyer59 g59_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g59_2 ⟨1133751143015307189404,2954312706550833698643⟩ ⟨1555214187949666928,4052555153018976267⟩
    71 71 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g59_3 n) :=
    cheap (x:=buyer59 n) low (g59_3_ticket n)
      (by unfold buyer59 g59_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g59_3 ⟨4665642563849000780,12157665459056928801⟩ ⟨1133751143015307189404,2954312706550833698643⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g59_4 n) :=
    cheap (x:=buyer59 n) low (g59_4_ticket n)
      (by unfold buyer59 g59_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g59_4 ⟨377917047671769063094,984770902183611232881⟩ ⟨4665642563849000780,12157665459056928801⟩
    73 73 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g59_5 n) :=
    cheap (x:=buyer59 n) low (g59_5_ticket n)
      (by unfold buyer59 g59_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g59_5 ⟨10203760287137764707911,26588814358957503287787⟩ ⟨377917047671769063094,984770902183611232881⟩
    90 90 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b59 ⟨10203760287137764707911,26588814358957503287787⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b59) ⟨377917047671769063260,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b59 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer60 (n : ℕ) : ℕ := 8198300518404192658+18698417887260966912*n
private def b60 : Form := ⟨8198300518404192658,18698417887260966912⟩
private def g60_0 : Form := ⟨8050167491844045194170930,18360560885397180590850048⟩
private theorem g60_0_ticket (n : ℕ) : Ticket (value g60_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_1 : Form := ⟨2060842877912075569759127602,4700303586661678231257612288⟩
private theorem g60_1_ticket (n : ℕ) : Ticket (value g60_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_2 : Form := ⟨96602009902128540092090674,220326730624766167090200576⟩
private theorem g60_2_ticket (n : ℕ) : Ticket (value g60_2 n) := by
  let r := Row314JointInterior.b124416_6322[19]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_2) (r:=r) .b124416_6322Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_3 : Form := ⟨96602009902128540090459442,220326730624766167090200576⟩
private theorem g60_3_ticket (n : ℕ) : Ticket (value g60_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_4 : Form := ⟨244523837564762867183519794,557702036893939360447070208⟩
private theorem g60_4_ticket (n : ℕ) : Ticket (value g60_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_5 : Form := ⟨24150502475532135038177074,55081682656191541772550144⟩
private theorem g60_5_ticket (n : ℕ) : Ticket (value g60_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_6 : Form := ⟨128802679869504723053840434,293768974166354889453600768⟩
private theorem g60_6_ticket (n : ℕ) : Ticket (value g60_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_7 : Form := ⟨4401429076165731707947060018,10038636664090908488047263744⟩
private theorem g60_7_ticket (n : ℕ) : Ticket (value g60_7 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_7) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_8 : Form := ⟨144903014853192813302122546,330490095937149250635300864⟩
private theorem g60_8_ticket (n : ℕ) : Ticket (value g60_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_9 : Form := ⟨1221240223947896633513156914,2785365088392105618523029504⟩
private theorem g60_9_ticket (n : ℕ) : Ticket (value g60_9 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_9) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_10 : Form := ⟨76327513996743539604836146,174085318024506601157689344⟩
private theorem g60_10_ticket (n : ℕ) : Ticket (value g60_10 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_10) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_11 : Form := ⟨457965083980461237717067570,1044511908147039606946136064⟩
private theorem g60_11_ticket (n : ℕ) : Ticket (value g60_11 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_11) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_12 : Form := ⟨228982541990230618858533682,522255954073519803473068032⟩
private theorem g60_12_ticket (n : ℕ) : Ticket (value g60_12 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_12) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:112:8. -/
theorem pay60 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer60 n)) : Q P (buyer60 n) := by
  apply transfer inv low (by constructor <;> unfold buyer60 <;> omega) (by unfold buyer60; omega)
  intro budget
  have paid0 : Q P (value g60_0 n) :=
    cheap (x:=buyer60 n) low (g60_0_ticket n)
      (by unfold buyer60 g60_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g60_0 ⟨143923902128311767470,328256967394537077627⟩ ⟨47974634042770589174,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g60_1 n) :=
    cheap (x:=buyer60 n) low (g60_1_ticket n)
      (by unfold buyer60 g60_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g60_1 ⟨143923902128311767470,328256967394537077627⟩ ⟨1776838297880392193,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g60_2 n) :=
    cheap (x:=buyer60 n) low (g60_2_ticket n)
      (by unfold buyer60 g60_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g60_2 ⟨1776838297880392193,4052555153018976267⟩ ⟨431771706384935292368,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g60_3 n) :=
    cheap (x:=buyer60 n) low (g60_3_ticket n)
      (by unfold buyer60 g60_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g60_3 ⟨431771706384935292368,984770902183611232881⟩ ⟨15991544680923529354,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g60_4 n) :=
    cheap (x:=buyer60 n) low (g60_4_ticket n)
      (by unfold buyer60 g60_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g60_4 ⟨15991544680923529354,36472996377170786403⟩ ⟨592279432626797384,1350851717672992089⟩
    73 73 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g60_5 n) :=
    cheap (x:=buyer60 n) low (g60_5_ticket n)
      (by unfold buyer60 g60_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g60_5 ⟨592279432626797384,1350851717672992089⟩ ⟨21936275282473978,50031545098999707⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g60_6 n) :=
    cheap (x:=buyer60 n) low (g60_6_ticket n)
      (by unfold buyer60 g60_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g60_6 ⟨21936275282473978,50031545098999707⟩ ⟨47974634042770589132,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g60_7 n) :=
    cheap (x:=buyer60 n) low (g60_7_ticket n)
      (by unfold buyer60 g60_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g60_7 ⟨47974634042770589132,109418989131512359209⟩ ⟨1776838297880392190,4052555153018976267⟩
    74 74 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g60_8 n) :=
    cheap (x:=buyer60 n) low (g60_8_ticket n)
      (by unfold buyer60 g60_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g60_8 ⟨5330514893641176572,12157665459056928801⟩ ⟨1776838297880392190,4052555153018976267⟩
    77 77 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g60_9 n) :=
    cheap (x:=buyer60 n) low (g60_9_ticket n)
      (by unfold buyer60 g60_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g60_9 ⟨5330514893641176572,12157665459056928801⟩ ⟨15991544680923529718,36472996377170786403⟩
    88 88 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g60_10 n) :=
    cheap (x:=buyer60 n) low (g60_10_ticket n)
      (by unfold buyer60 g60_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g60_10 ⟨47974634042770589156,109418989131512359209⟩ ⟨15991544680923529718,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g60_11 n) :=
    cheap (x:=buyer60 n) low (g60_11_ticket n)
      (by unfold buyer60 g60_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g60_11 ⟨47974634042770589156,109418989131512359209⟩ ⟨314761573954617835425239,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g60_12 n) :=
    cheap (x:=buyer60 n) low (g60_12_ticket n)
      (by unfold buyer60 g60_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g60_12 ⟨1295315119154805907664,2954312706550833698643⟩ ⟨314761573954617835425239,717897987691852588770249⟩
    84 84 0 0 n (by decide +kernel) paid12
  have lo := Row314DyadicAnchor.contact inv b60 ⟨1295315119154805907664,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b60) ⟨47974634042770589174,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b60 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10.symm.trans (edge11.trans (edge12.symm))))))))))))).symm.trans hi.symm)


abbrev buyer61 (n : ℕ) : ℕ := 8782626077381097874+18698417887260966912*n
private def b61 : Form := ⟨8782626077381097874,18698417887260966912⟩
private def g61_0 : Form := ⟨8623935019512707087634994,18360560885397180590850048⟩
private theorem g61_0_ticket (n : ℕ) : Ticket (value g61_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_1 : Form := ⟨2207727364995253014485927986,4700303586661678231257612288⟩
private theorem g61_1_ticket (n : ℕ) : Ticket (value g61_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_2 : Form := ⟨2794154946322117097182929202,5948821726868686511435415552⟩
private theorem g61_2_ticket (n : ℕ) : Ticket (value g61_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_3 : Form := ⟨122651520277514056395524146,261127977036759901736534016⟩
private theorem g61_3_ticket (n : ℕ) : Ticket (value g61_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:120:8. -/
theorem pay61 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer61 n)) : Q P (buyer61 n) := by
  apply transfer inv low (by constructor <;> unfold buyer61 <;> omega) (by unfold buyer61; omega)
  intro budget
  have paid0 : Q P (value g61_0 n) :=
    cheap (x:=buyer61 n) low (g61_0_ticket n)
      (by unfold buyer61 g61_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g61_0 ⟨5710441939236705599,12157665459056928801⟩ ⟨154181932359391051195,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g61_1 n) :=
    cheap (x:=buyer61 n) low (g61_1_ticket n)
      (by unfold buyer61 g61_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g61_1 ⟨5710441939236705599,12157665459056928801⟩ ⟨1903480646412235202,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g61_2 n) :=
    cheap (x:=buyer61 n) low (g61_2_ticket n)
      (by unfold buyer61 g61_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g61_2 ⟨51393977453130350393,109418989131512359209⟩ ⟨1903480646412235202,4052555153018976267⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g61_3 n) :=
    cheap (x:=buyer61 n) low (g61_3_ticket n)
      (by unfold buyer61 g61_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g61_3 ⟨51393977453130350393,109418989131512359209⟩ ⟨51393977453130350398,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b61 ⟨51393977453130350398,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b61) ⟨154181932359391051195,328256967394537077627⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b61 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer62 (n : ℕ) : ℕ := 9439992331230116242+18698417887260966912*n
private def b62 : Form := ⟨9439992331230116242,18698417887260966912⟩
private def g62_0 : Form := ⟨9269423488139951717782066,18360560885397180590850048⟩
private theorem g62_0_ticket (n : ℕ) : Ticket (value g62_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_1 : Form := ⟨2372972412963827639803578418,4700303586661678231257612288⟩
private theorem g62_1_ticket (n : ℕ) : Ticket (value g62_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_2 : Form := ⟨4218617623046804253851719474,8356095265176316855569088512⟩
private theorem g62_2_ticket (n : ℕ) : Ticket (value g62_2 n) := by
  let r := Row314JointInterior.b124416_79026[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_2) (r:=r) .b124416_79026Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_3 : Form := ⟨3163963217285103190388789554,6267071448882237641676816384⟩
private theorem g62_3_ticket (n : ℕ) : Ticket (value g62_3 n) := by
  let r := Row314JointInterior.b124416_79026[14]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_3) (r:=r) .b124416_79026Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_4 : Form := ⟨4634711744069975381510194,9180280442698590295425024⟩
private theorem g62_4_ticket (n : ℕ) : Ticket (value g62_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_5 : Form := ⟨85827995260555079321650,170005193383307227693056⟩
private theorem g62_5_ticket (n : ℕ) : Ticket (value g62_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_6 : Form := ⟨2317355872034987679978034,4590140221349295147712512⟩
private theorem g62_6_ticket (n : ℕ) : Ticket (value g62_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_7 : Form := ⟨49436925270079738574156338,97922991388784963151200256⟩
private theorem g62_7_ticket (n : ℕ) : Ticket (value g62_7 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_7) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_8 : Form := ⟨4119743772506644881179698,8160249282398746929266688⟩
private theorem g62_8_ticket (n : ℕ) : Ticket (value g62_8 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_8) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_9 : Form := ⟨5339187929168612191351152946,10575683069988776020329627648⟩
private theorem g62_9_ticket (n : ℕ) : Ticket (value g62_9 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_9) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_10 : Form := ⟨1054654405761701173604255794,2089023816294079213892272128⟩
private theorem g62_10_ticket (n : ℕ) : Ticket (value g62_10 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_10) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:129:8. -/
theorem pay62 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer62 n)) : Q P (buyer62 n) := by
  apply transfer inv low (by constructor <;> unfold buyer62 <;> omega) (by unfold buyer62; omega)
  intro budget
  have paid0 : Q P (value g62_0 n) :=
    cheap (x:=buyer62 n) low (g62_0_ticket n)
      (by unfold buyer62 g62_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g62_0 ⟨497166649108065735821,984770902183611232881⟩ ⟨6137859865531675753,12157665459056928801⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g62_1 n) :=
    cheap (x:=buyer62 n) low (g62_1_ticket n)
      (by unfold buyer62 g62_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g62_1 ⟨497166649108065735821,984770902183611232881⟩ ⟨6137859865531675760,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g62_2 n) :=
    cheap (x:=buyer62 n) low (g62_2_ticket n)
      (by unfold buyer62 g62_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g62_2 ⟨6137859865531675760,12157665459056928801⟩ ⟨9785731154394056859251288,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g62_3 n) :=
    cheap (x:=buyer62 n) low (g62_3_ticket n)
      (by unfold buyer62 g62_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g62_3 ⟨9785731154394056859251288,19383245667680019896796723⟩ ⟨227328143167839820,450283905890997363⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g62_4 n) :=
    cheap (x:=buyer62 n) low (g62_4_ticket n)
      (by unfold buyer62 g62_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g62_4 ⟨227328143167839820,450283905890997363⟩ ⟨2806520286022715,5559060566555523⟩
    75 75 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g62_5 n) :=
    cheap (x:=buyer62 n) low (g62_5_ticket n)
      (by unfold buyer62 g62_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g62_5 ⟨2806520286022715,5559060566555523⟩ ⟨2806520286022714,5559060566555523⟩
    74 74 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g62_6 n) :=
    cheap (x:=buyer62 n) low (g62_6_ticket n)
      (by unfold buyer62 g62_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g62_6 ⟨2806520286022714,5559060566555523⟩ ⟨25258682574204425,50031545098999707⟩
    74 74 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g62_7 n) :=
    cheap (x:=buyer62 n) low (g62_7_ticket n)
      (by unfold buyer62 g62_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g62_7 ⟨25258682574204425,50031545098999707⟩ ⟨6137859865531675268,12157665459056928801⟩
    80 80 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g62_8 n) :=
    cheap (x:=buyer62 n) low (g62_8_ticket n)
      (by unfold buyer62 g62_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g62_8 ⟨6137859865531675754,12157665459056928801⟩ ⟨6137859865531675268,12157665459056928801⟩
    78 78 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g62_9 n) :=
    cheap (x:=buyer62 n) low (g62_9_ticket n)
      (by unfold buyer62 g62_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g62_9 ⟨6137859865531675754,12157665459056928801⟩ ⟨165722216369355245326,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g62_10 n) :=
    cheap (x:=buyer62 n) low (g62_10_ticket n)
      (by unfold buyer62 g62_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g62_10 ⟨165722216369355245326,328256967394537077627⟩ ⟨1491499947324197207963,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b62 ⟨1491499947324197207963,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b62) ⟨6137859865531675753,12157665459056928801⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b62 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10))))))))))).symm.trans hi.symm)


abbrev buyer63 (n : ℕ) : ℕ := 9732155110718568850+18698417887260966912*n
private def b63 : Form := ⟨9732155110718568850,18698417887260966912⟩
private def g63_0 : Form := ⟨9556307251974282664514098,18360560885397180590850048⟩
private theorem g63_0_ticket (n : ℕ) : Ticket (value g63_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_1 : Form := ⟨2446414656505416362166978610,4700303586661678231257612288⟩
private theorem g63_1_ticket (n : ℕ) : Ticket (value g63_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_2 : Form := ⟨5504432977137186816668803378,10575683069988776020329627648⟩
private theorem g63_2_ticket (n : ℕ) : Ticket (value g63_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_3 : Form := ⟨1087295402891296161321322546,2089023816294079213892272128⟩
private theorem g63_3_ticket (n : ℕ) : Ticket (value g63_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:133:8. -/
theorem pay63 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer63 n)) : Q P (buyer63 n) := by
  apply transfer inv low (by constructor <;> unfold buyer63 <;> omega) (by unfold buyer63; omega)
  intro budget
  have paid0 : Q P (value g63_0 n) :=
    cheap (x:=buyer63 n) low (g63_0_ticket n)
      (by unfold buyer63 g63_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g63_0 ⟨56950410494964962371,109418989131512359209⟩ ⟨512553694454684661505,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g63_1 n) :=
    cheap (x:=buyer63 n) low (g63_1_ticket n)
      (by unfold buyer63 g63_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g63_1 ⟨56950410494964962371,109418989131512359209⟩ ⟨703091487592160030,1350851717672992089⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g63_2 n) :=
    cheap (x:=buyer63 n) low (g63_2_ticket n)
      (by unfold buyer63 g63_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g63_2 ⟨703091487592160030,1350851717672992089⟩ ⟨1537661083364053984471,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g63_3 n) :=
    cheap (x:=buyer63 n) low (g63_3_ticket n)
      (by unfold buyer63 g63_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g63_3 ⟨1537661083364053984471,2954312706550833698643⟩ ⟨1537661083364053984504,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b63 ⟨1537661083364053984504,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b63) ⟨512553694454684661505,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b63 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths7
