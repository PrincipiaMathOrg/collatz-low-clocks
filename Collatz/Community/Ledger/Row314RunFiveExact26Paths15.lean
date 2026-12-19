import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths15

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


abbrev buyer120 (n : ℕ) : ℕ := 1384248471561579919762+2393397489569403764736*n
private def b120 : Form := ⟨1384248471561579919762,2393397489569403764736⟩
private def g120_0 : Form := ⟨412402524063232307332585710898,713053462628379038341895553024⟩
private theorem g120_0_ticket (n : ℕ) : Ticket (value g120_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_1 : Form := ⟨24466263024259143231918084658,42302732279955104081318510592⟩
private theorem g120_1_ticket (n : ℕ) : Ticket (value g120_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_2 : Form := ⟨440392734436664578175537084722,761449181039191873463733190656⟩
private theorem g120_2_ticket (n : ℕ) : Ticket (value g120_2 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_3 : Form := ⟨10873894677448508103099681586,18801214346646712925030449152⟩
private theorem g120_3_ticket (n : ℕ) : Ticket (value g120_3 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_4 : Form := ⟨154650946523712115249255053106,267395048485642139378210832384⟩
private theorem g120_4_ticket (n : ℕ) : Ticket (value g120_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_5 : Form := ⟨371581369680935737848400957234,642472746501818143235024879616⟩
private theorem g120_5_ticket (n : ℕ) : Ticket (value g120_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g120_6 : Form := ⟨824805048126464614663510069810,1426106925256758076683791106048⟩
private theorem g120_6_ticket (n : ℕ) : Ticket (value g120_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g120_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:9475:14. -/
theorem pay120 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer120 n)) : Q P (buyer120 n) := by
  apply transfer inv low (by constructor <;> unfold buyer120 <;> omega) (by unfold buyer120; omega)
  intro budget
  have paid0 : Q P (value g120_0 n) :=
    cheap (x:=buyer120 n) low (g120_0_ticket n)
      (by unfold buyer120 g120_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g120_0 ⟨1708660122850587822815,2954312706550833698643⟩ ⟨5125980368551763468441,8862938119652501095929⟩
    96 96 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g120_1 n) :=
    cheap (x:=buyer120 n) low (g120_1_ticket n)
      (by unfold buyer120 g120_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g120_1 ⟨1708660122850587822815,2954312706550833698643⟩ ⟨21094569417908491639,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g120_2 n) :=
    cheap (x:=buyer120 n) low (g120_2_ticket n)
      (by unfold buyer120 g120_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g120_2 ⟨1708660122850587822752,2954312706550833698643⟩ ⟨21094569417908491639,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g120_3 n) :=
    cheap (x:=buyer120 n) low (g120_3_ticket n)
      (by unfold buyer120 g120_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g120_3 ⟨63283708253725474922,109418989131512359209⟩ ⟨1708660122850587822752,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g120_4 n) :=
    cheap (x:=buyer120 n) low (g120_4_ticket n)
      (by unfold buyer120 g120_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g120_4 ⟨63283708253725474922,109418989131512359209⟩ ⟨569553374283529274270,984770902183611232881⟩
    93 93 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g120_5 n) :=
    cheap (x:=buyer120 n) low (g120_5_ticket n)
      (by unfold buyer120 g120_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g120_5 ⟨415204409852692840942711,717897987691852588770249⟩ ⟨569553374283529274270,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g120_6 n) :=
    cheap (x:=buyer120 n) low (g120_6_ticket n)
      (by unfold buyer120 g120_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g120_6 ⟨3736839688674235568492699,6461081889226673298932241⟩ ⟨415204409852692840942711,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b120 ⟨3736839688674235568492699,6461081889226673298932241⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b120) ⟨5125980368551763468441,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b120 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer121 (n : ℕ) : ℕ := 1529161210187852413330+2393397489569403764736*n
private def b121 : Form := ⟨1529161210187852413330,2393397489569403764736⟩
private def g121_0 : Form := ⟨432440980284352798804622745394,676843716479281665301096169472⟩
private theorem g121_0_ticket (n : ℕ) : Ticket (value g121_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_1 : Form := ⟨455575682933309944419692668210,713053462628379038341895553024⟩
private theorem g121_1_ticket (n : ℕ) : Ticket (value g121_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_2 : Form := ⟨27027561267772049924341666354,42302732279955104081318510592⟩
private theorem g121_2_ticket (n : ℕ) : Ticket (value g121_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_3 : Form := ⟨486496102819896898639161555250,761449181039191873463733190656⟩
private theorem g121_3_ticket (n : ℕ) : Ticket (value g121_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_4 : Form := ⟨12012249452343133299732384562,18801214346646712925030449152⟩
private theorem g121_4_ticket (n : ℕ) : Ticket (value g121_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_5 : Form := ⟨170840881099991229156920162098,267395048485642139378210832384⟩
private theorem g121_5_ticket (n : ℕ) : Ticket (value g121_5 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_5) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_6 : Form := ⟨14236740091665935763070242610,22282920707136844948184236032⟩
private theorem g121_6_ticket (n : ℕ) : Ticket (value g121_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_7 : Form := ⟨7601501606560889041473933106,11897643453737373022870831104⟩
private theorem g121_7_ticket (n : ℕ) : Ticket (value g121_7 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g121_7) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨67123674521277472190,105059972107298930688⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g121_8 : Form := ⟨410481086754288008239584104242,642472746501818143235024879616⟩
private theorem g121_8_ticket (n : ℕ) : Ticket (value g121_8 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_8) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g121_9 : Form := ⟨911151365866619888837723984434,1426106925256758076683791106048⟩
private theorem g121_9_ticket (n : ℕ) : Ticket (value g121_9 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g121_9) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:10467:14. -/
theorem pay121 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer121 n)) : Q P (buyer121 n) := by
  apply transfer inv low (by constructor <;> unfold buyer121 <;> omega) (by unfold buyer121; omega)
  intro budget
  have paid0 : Q P (value g121_0 n) :=
    cheap (x:=buyer121 n) low (g121_0_ticket n)
      (by unfold buyer121 g121_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g121_0 ⟨50963432175135886461596,79766443076872509863361⟩ ⟨152890296525407659384790,239299329230617529590083⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g121_1 n) :=
    cheap (x:=buyer121 n) low (g121_1_ticket n)
      (by unfold buyer121 g121_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g121_1 ⟨69908686111297512293,109418989131512359209⟩ ⟨50963432175135886461596,79766443076872509863361⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g121_2 n) :=
    cheap (x:=buyer121 n) low (g121_2_ticket n)
      (by unfold buyer121 g121_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g121_2 ⟨69908686111297512293,109418989131512359209⟩ ⟨69908686111297512292,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g121_3 n) :=
    cheap (x:=buyer121 n) low (g121_3_ticket n)
      (by unfold buyer121 g121_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g121_3 ⟨5662603575015098495546,8862938119652501095929⟩ ⟨69908686111297512292,109418989131512359209⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g121_4 n) :=
    cheap (x:=buyer121 n) low (g121_4_ticket n)
      (by unfold buyer121 g121_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g121_4 ⟨2589210596714722678,4052555153018976267⟩ ⟨5662603575015098495546,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g121_5 n) :=
    cheap (x:=buyer121 n) low (g121_5_ticket n)
      (by unfold buyer121 g121_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g121_5 ⟨2589210596714722678,4052555153018976267⟩ ⟨1887534525005032831906,2954312706550833698643⟩
    93 93 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g121_6 n) :=
    cheap (x:=buyer121 n) low (g121_6_ticket n)
      (by unfold buyer121 g121_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g121_6 ⟨629178175001677610636,984770902183611232881⟩ ⟨1887534525005032831906,2954312706550833698643⟩
    91 91 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g121_7 n) :=
    cheap (x:=buyer121 n) low (g121_7_ticket n)
      (by unfold buyer121 g121_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g121_7 ⟨50963432175135886461506,79766443076872509863361⟩ ⟨629178175001677610636,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g121_8 n) :=
    cheap (x:=buyer121 n) low (g121_8_ticket n)
      (by unfold buyer121 g121_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g121_8 ⟨50963432175135886461490,79766443076872509863361⟩ ⟨50963432175135886461506,79766443076872509863361⟩
    80 80 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g121_9 n) :=
    cheap (x:=buyer121 n) low (g121_9_ticket n)
      (by unfold buyer121 g121_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g121_9 ⟨16987810725045295487198,26588814358957503287787⟩ ⟨50963432175135886461490,79766443076872509863361⟩
    97 97 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b121 ⟨16987810725045295487198,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b121) ⟨152890296525407659384790,239299329230617529590083⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b121 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer122 (n : ℕ) : ℕ := 1634631973583183804818+2393397489569403764736*n
private def b122 : Form := ⟨1634631973583183804818,2393397489569403764736⟩
private def g122_0 : Form := ⟨462267711442680518674458648370,676843716479281665301096169472⟩
private theorem g122_0_ticket (n : ℕ) : Ticket (value g122_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_1 : Form := ⟨486998082836733385928655594802,713053462628379038341895553024⟩
private theorem g122_1_ticket (n : ℕ) : Ticket (value g122_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_2 : Form := ⟨5142107568995881624020038194,7528977498068181366035447808⟩
private theorem g122_2_ticket (n : ℕ) : Ticket (value g122_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_3 : Form := ⟨1015724951900421061534822450,1487205431717171627858853888⟩
private theorem g122_3_ticket (n : ℕ) : Ticket (value g122_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_4 : Form := ⟨438793179220981898584779902770,642472746501818143235024879616⟩
private theorem g122_4_ticket (n : ℕ) : Ticket (value g122_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g122_5 : Form := ⟨973996165673466771855649837618,1426106925256758076683791106048⟩
private theorem g122_5_ticket (n : ℕ) : Ticket (value g122_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g122_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:11189:14. -/
theorem pay122 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer122 n)) : Q P (buyer122 n) := by
  apply transfer inv low (by constructor <;> unfold buyer122 <;> omega) (by unfold buyer122; omega)
  intro budget
  have paid0 : Q P (value g122_0 n) :=
    cheap (x:=buyer122 n) low (g122_0_ticket n)
      (by unfold buyer122 g122_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g122_0 ⟨54478530557795917718999,79766443076872509863361⟩ ⟨6053170061977324191001,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g122_1 n) :=
    cheap (x:=buyer122 n) low (g122_1_ticket n)
      (by unfold buyer122 g122_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g122_1 ⟨224191483776937933001,328256967394537077627⟩ ⟨54478530557795917718999,79766443076872509863361⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g122_2 n) :=
    cheap (x:=buyer122 n) low (g122_2_ticket n)
      (by unfold buyer122 g122_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g122_2 ⟨13238282925544408005639422,19383245667680019896796723⟩ ⟨224191483776937933001,328256967394537077627⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g122_3 n) :=
    cheap (x:=buyer122 n) low (g122_3_ticket n)
      (by unfold buyer122 g122_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g122_3 ⟨6053170061977324190993,8862938119652501095929⟩ ⟨13238282925544408005639422,19383245667680019896796723⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g122_4 n) :=
    cheap (x:=buyer122 n) low (g122_4_ticket n)
      (by unfold buyer122 g122_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g122_4 ⟨1470920325060489778410202,2153693963075557766310747⟩ ⟨6053170061977324190993,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g122_5 n) :=
    cheap (x:=buyer122 n) low (g122_5_ticket n)
      (by unfold buyer122 g122_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g122_5 ⟨490306775020163259470993,717897987691852588770249⟩ ⟨1470920325060489778410202,2153693963075557766310747⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b122 ⟨490306775020163259470993,717897987691852588770249⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b122) ⟨6053170061977324191001,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b122 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer123 (n : ℕ) : ℕ := 1837685105327658367378+2393397489569403764736*n
private def b123 : Form := ⟨1837685105327658367378,2393397489569403764736⟩
private def g123_0 : Form := ⟨1804480436151945142261813810,2350151793330839115628806144⟩
private theorem g123_0_ticket (n : ℕ) : Ticket (value g123_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_1 : Form := ⟨461946991654897956419075704882,601638859092694813600974372864⟩
private theorem g123_1_ticket (n : ℕ) : Ticket (value g123_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_2 : Form := ⟨123324959808259500816544375090,160618186625454535808756219904⟩
private theorem g123_2_ticket (n : ℕ) : Ticket (value g123_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_3 : Form := ⟨97441943552205037682207901490,126908196839865312243955531776⟩
private theorem g123_3_ticket (n : ℕ) : Ticket (value g123_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_4 : Form := ⟨493299839233038003265974030130,642472746501818143235024879616⟩
private theorem g123_4_ticket (n : ℕ) : Ticket (value g123_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g123_5 : Form := ⟨1094985461700498859660243931698,1426106925256758076683791106048⟩
private theorem g123_5_ticket (n : ℕ) : Ticket (value g123_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g123_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:12579:14. -/
theorem pay123 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer123 n)) : Q P (buyer123 n) := by
  apply transfer inv low (by constructor <;> unfold buyer123 <;> omega) (by unfold buyer123; omega)
  intro budget
  have paid0 : Q P (value g123_0 n) :=
    cheap (x:=buyer123 n) low (g123_0_ticket n)
      (by unfold buyer123 g123_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g123_0 ⟨252040433037094582042,328256967394537077627⟩ ⟨61245825228013983436169,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g123_1 n) :=
    cheap (x:=buyer123 n) low (g123_1_ticket n)
      (by unfold buyer123 g123_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g123_1 ⟨252040433037094582042,328256967394537077627⟩ ⟨84013477679031527348,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g123_2 n) :=
    cheap (x:=buyer123 n) low (g123_2_ticket n)
      (by unfold buyer123 g123_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g123_2 ⟨183737475684041950308268,239299329230617529590083⟩ ⟨84013477679031527348,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g123_3 n) :=
    cheap (x:=buyer123 n) low (g123_3_ticket n)
      (by unfold buyer123 g123_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g123_3 ⟨756121299111283746125,984770902183611232881⟩ ⟨183737475684041950308268,239299329230617529590083⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g123_4 n) :=
    cheap (x:=buyer123 n) low (g123_4_ticket n)
      (by unfold buyer123 g123_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g123_4 ⟨14882735530407397974963511,19383245667680019896796723⟩ ⟨756121299111283746125,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g123_5 n) :=
    cheap (x:=buyer123 n) low (g123_5_ticket n)
      (by unfold buyer123 g123_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g123_5 ⟨183737475684041950308499,239299329230617529590083⟩ ⟨14882735530407397974963511,19383245667680019896796723⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b123 ⟨183737475684041950308499,239299329230617529590083⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b123) ⟨61245825228013983436169,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b123 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer124 (n : ℕ) : ℕ := 1903129567933071751570+2393397489569403764736*n
private def b124 : Form := ⟨1903129567933071751570,2393397489569403764736⟩
private def g124_0 : Form := ⟨1913592216832855320916956844594,2406555436370779254403897491456⟩
private theorem g124_0_ticket (n : ℕ) : Ticket (value g124_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g124_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:13027:14. -/
theorem pay124 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer124 n)) : Q P (buyer124 n) := by
  apply transfer inv low (by constructor <;> unfold buyer124 <;> omega) (by unfold buyer124; omega)
  intro budget
  have paid0 : Q P (value g124_0 n) :=
    cheap (x:=buyer124 n) low (g124_0_ticket n)
      (by unfold buyer124 g124_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g124_0 ⟨63426938905897216127743,79766443076872509863361⟩ ⟨2349145885403600597324,2954312706550833698643⟩
    93 93 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b124 ⟨63426938905897216127743,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b124) ⟨2349145885403600597324,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b124 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer125 (n : ℕ) : ℕ := 1982597843953930860946+2393397489569403764736*n
private def b125 : Form := ⟨1982597843953930860946,2393397489569403764736⟩
private def g125_0 : Form := ⟨1946774783013773291840901682,2350151793330839115628806144⟩
private theorem g125_0_ticket (n : ℕ) : Ticket (value g125_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_1 : Form := ⟨498374344451525962711322200114,601638859092694813600974372864⟩
private theorem g125_1_ticket (n : ℕ) : Ticket (value g125_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_2 : Form := ⟨133049889076597568414340161842,160618186625454535808756219904⟩
private theorem g125_2_ticket (n : ℕ) : Ticket (value g125_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_3 : Form := ⟨105125838282743757759478646578,126908196839865312243955531776⟩
private theorem g125_3_ticket (n : ℕ) : Ticket (value g125_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_4 : Form := ⟨9855547339007227289947508530,11897643453737373022870831104⟩
private theorem g125_4_ticket (n : ℕ) : Ticket (value g125_4 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g125_4) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨87027614549418089918,105059972107298930688⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g125_5 : Form := ⟨532199556306390273657157177138,642472746501818143235024879616⟩
private theorem g125_5_ticket (n : ℕ) : Ticket (value g125_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g125_6 : Form := ⟨1181331779440654133834457846322,1426106925256758076683791106048⟩
private theorem g125_6_ticket (n : ℕ) : Ticket (value g125_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g125_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:13571:14. -/
theorem pay125 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer125 n)) : Q P (buyer125 n) := by
  apply transfer inv low (by constructor <;> unfold buyer125 <;> omega) (by unfold buyer125; omega)
  intro budget
  have paid0 : Q P (value g125_0 n) :=
    cheap (x:=buyer125 n) low (g125_0_ticket n)
      (by unfold buyer125 g125_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g125_0 ⟨271915366609810694164,328256967394537077627⟩ ⟨7341714898464888742423,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g125_1 n) :=
    cheap (x:=buyer125 n) low (g125_1_ticket n)
      (by unfold buyer125 g125_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g125_1 ⟨271915366609810694164,328256967394537077627⟩ ⟨815746099829432082497,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g125_2 n) :=
    cheap (x:=buyer125 n) low (g125_2_ticket n)
      (by unfold buyer125 g125_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g125_2 ⟨198226302258551996045168,239299329230617529590083⟩ ⟨815746099829432082497,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g125_3 n) :=
    cheap (x:=buyer125 n) low (g125_3_ticket n)
      (by unfold buyer125 g125_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g125_3 ⟨815746099829432082491,984770902183611232881⟩ ⟨198226302258551996045168,239299329230617529590083⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g125_4 n) :=
    cheap (x:=buyer125 n) low (g125_4_ticket n)
      (by unfold buyer125 g125_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g125_4 ⟨2447238299488296247471,2954312706550833698643⟩ ⟨815746099829432082491,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g125_5 n) :=
    cheap (x:=buyer125 n) low (g125_5_ticket n)
      (by unfold buyer125 g125_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g125_5 ⟨1784036720326967964405820,2153693963075557766310747⟩ ⟨2447238299488296247471,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g125_6 n) :=
    cheap (x:=buyer125 n) low (g125_6_ticket n)
      (by unfold buyer125 g125_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g125_6 ⟨5352110160980903893225759,6461081889226673298932241⟩ ⟨1784036720326967964405820,2153693963075557766310747⟩
    97 97 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b125 ⟨5352110160980903893225759,6461081889226673298932241⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b125) ⟨7341714898464888742423,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b125 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer126 (n : ℕ) : ℕ := 2015320075256637553042+2393397489569403764736*n
private def b126 : Form := ⟨2015320075256637553042,2393397489569403764736⟩
private def g126_0 : Form := ⟨1978905764563218357874889266,2350151793330839115628806144⟩
private theorem g126_0_ticket (n : ℕ) : Ticket (value g126_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_1 : Form := ⟨506599875728183899616023021618,601638859092694813600974372864⟩
private theorem g126_1_ticket (n : ℕ) : Ticket (value g126_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_2 : Form := ⟨641165467718482747952253313330,761449181039191873463733190656⟩
private theorem g126_2_ticket (n : ℕ) : Ticket (value g126_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_3 : Form := ⟨900622001294549154873927152434,1069580193942568557512843329536⟩
private theorem g126_3_ticket (n : ℕ) : Ticket (value g126_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_4 : Form := ⟨854887290291310330603211659570,1015265574718922497951644254208⟩
private theorem g126_4_ticket (n : ℕ) : Ticket (value g126_4 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_5 : Form := ⟨675466500970911866155625926450,802185145456926418134632497152⟩
private theorem g126_5_ticket (n : ℕ) : Ticket (value g126_5 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_5) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_6 : Form := ⟨225155500323637288718541973042,267395048485642139378210832384⟩
private theorem g126_6_ticket (n : ℕ) : Ticket (value g126_6 n) := by
  let r := Row314JointInterior.b41472_6834[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_6) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_7 : Form := ⟨1519799627184551698850158311730,1804916577278084440802923118592⟩
private theorem g126_7_ticket (n : ℕ) : Ticket (value g126_7 n) := by
  let r := Row314JointInterior.b41472_6834[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_7) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g126_8 : Form := ⟨2026399502912735598466878235954,2406555436370779254403897491456⟩
private theorem g126_8_ticket (n : ℕ) : Ticket (value g126_8 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g126_8) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:13795:14. -/
theorem pay126 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer126 n)) : Q P (buyer126 n) := by
  apply transfer inv low (by constructor <;> unfold buyer126 <;> omega) (by unfold buyer126; omega)
  intro budget
  have paid0 : Q P (value g126_0 n) :=
    cheap (x:=buyer126 n) low (g126_0_ticket n)
      (by unfold buyer126 g126_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g126_0 ⟨7462887880569512780837,8862938119652501095929⟩ ⟨67165990925125615027595,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g126_1 n) :=
    cheap (x:=buyer126 n) low (g126_1_ticket n)
      (by unfold buyer126 g126_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g126_1 ⟨7462887880569512780837,8862938119652501095929⟩ ⟨829209764507723642321,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g126_2 n) :=
    cheap (x:=buyer126 n) low (g126_2_ticket n)
      (by unfold buyer126 g126_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g126_2 ⟨7462887880569512780843,8862938119652501095929⟩ ⟨829209764507723642321,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g126_3 n) :=
    cheap (x:=buyer126 n) low (g126_3_ticket n)
      (by unfold buyer126 g126_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g126_3 ⟨7462887880569512780843,8862938119652501095929⟩ ⟨2487629293523170926947,2954312706550833698643⟩
    95 95 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g126_4 n) :=
    cheap (x:=buyer126 n) low (g126_4_ticket n)
      (by unfold buyer126 g126_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g126_4 ⟨1813481754978391605744272,2153693963075557766310747⟩ ⟨2487629293523170926947,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g126_5 n) :=
    cheap (x:=buyer126 n) low (g126_5_ticket n)
      (by unfold buyer126 g126_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g126_5 ⟨1813481754978391605744272,2153693963075557766310747⟩ ⟨67165990925125615027568,79766443076872509863361⟩
    93 93 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g126_6 n) :=
    cheap (x:=buyer126 n) low (g126_6_ticket n)
      (by unfold buyer126 g126_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g126_6 ⟨67165990925125615027568,79766443076872509863361⟩ ⟨146892022153249720065286022,174449211009120179071170507⟩
    93 93 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g126_7 n) :=
    cheap (x:=buyer126 n) low (g126_7_ticket n)
      (by unfold buyer126 g126_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g126_7 ⟨5440445264935174817232812,6461081889226673298932241⟩ ⟨146892022153249720065286022,174449211009120179071170507⟩
    91 91 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g126_8 n) :=
    cheap (x:=buyer126 n) low (g126_8_ticket n)
      (by unfold buyer126 g126_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g126_8 ⟨67165990925125615027589,79766443076872509863361⟩ ⟨5440445264935174817232812,6461081889226673298932241⟩
    93 93 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b126 ⟨67165990925125615027589,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b126) ⟨67165990925125615027595,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b126 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer127 (n : ℕ) : ℕ := 2127510582580203354514+2393397489569403764736*n
private def b127 : Form := ⟨2127510582580203354514,2393397489569403764736⟩
private def g127_0 : Form := ⟨601651909404173215129896787762,676843716479281665301096169472⟩
private theorem g127_0_ticket (n : ℕ) : Ticket (value g127_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g127_1 : Form := ⟨2139206788992615876017322234418,2406555436370779254403897491456⟩
private theorem g127_1_ticket (n : ℕ) : Ticket (value g127_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g127_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:14563:14. -/
theorem pay127 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer127 n)) : Q P (buyer127 n) := by
  apply transfer inv low (by constructor <;> unfold buyer127 <;> omega) (by unfold buyer127; omega)
  intro budget
  have paid0 : Q P (value g127_0 n) :=
    cheap (x:=buyer127 n) low (g127_0_ticket n)
      (by unfold buyer127 g127_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g127_0 ⟨7878338104928223769715,8862938119652501095929⟩ ⟨70905042944354013927437,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g127_1 n) :=
    cheap (x:=buyer127 n) low (g127_1_ticket n)
      (by unfold buyer127 g127_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g127_1 ⟨70905042944354013927434,79766443076872509863361⟩ ⟨7878338104928223769715,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b127 ⟨70905042944354013927434,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b127) ⟨70905042944354013927437,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b127 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths15
