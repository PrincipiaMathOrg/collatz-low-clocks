import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths16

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


abbrev buyer128 (n : ℕ) : ℕ := 2221002672016508189074+2393397489569403764736*n
private def b128 : Form := ⟨2221002672016508189074,2393397489569403764736⟩
private def g128_0 : Form := ⟨628091117079145155180720856882,676843716479281665301096169472⟩
private theorem g128_0_ticket (n : ℕ) : Ticket (value g128_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_1 : Form := ⟨661692699474325760190396851506,713053462628379038341895553024⟩
private theorem g128_1_ticket (n : ℕ) : Ticket (value g128_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_2 : Form := ⟨39255694817446572197847798322,42302732279955104081318510592⟩
private theorem g128_2_ticket (n : ℕ) : Ticket (value g128_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_3 : Form := ⟨706602506714038299562271930674,761449181039191873463733190656⟩
private theorem g128_3_ticket (n : ℕ) : Ticket (value g128_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_4 : Form := ⟨17446975474420698754623998770,18801214346646712925030449152⟩
private theorem g128_4_ticket (n : ℕ) : Ticket (value g128_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_5 : Form := ⟨248134762302872160070934230834,267395048485642139378210832384⟩
private theorem g128_5_ticket (n : ℕ) : Ticket (value g128_5 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_5) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_6 : Form := ⟨20677896858572680005904748338,22282920707136844948184236032⟩
private theorem g128_6_ticket (n : ℕ) : Ticket (value g128_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_7 : Form := ⟨596195865039969815268458483506,642472746501818143235024879616⟩
private theorem g128_7_ticket (n : ℕ) : Ticket (value g128_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g128_8 : Form := ⟨1323385398948651520379132351026,1426106925256758076683791106048⟩
private theorem g128_8_ticket (n : ℕ) : Ticket (value g128_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g128_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:15203:14. -/
theorem pay128 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer128 n)) : Q P (buyer128 n) := by
  apply transfer inv low (by constructor <;> unfold buyer128 <;> omega) (by unfold buyer128; omega)
  intro budget
  have paid0 : Q P (value g128_0 n) :=
    cheap (x:=buyer128 n) low (g128_0_ticket n)
      (by unfold buyer128 g128_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g128_0 ⟨24673639875681448781324,26588814358957503287787⟩ ⟨2741515541742383197925,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g128_1 n) :=
    cheap (x:=buyer128 n) low (g128_1_ticket n)
      (by unfold buyer128 g128_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g128_1 ⟨8224546625227149593777,8862938119652501095929⟩ ⟨24673639875681448781324,26588814358957503287787⟩
    96 96 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g128_2 n) :=
    cheap (x:=buyer128 n) low (g128_2_ticket n)
      (by unfold buyer128 g128_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g128_2 ⟨8224546625227149593777,8862938119652501095929⟩ ⟨913838513914127732624,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g128_3 n) :=
    cheap (x:=buyer128 n) low (g128_3_ticket n)
      (by unfold buyer128 g128_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g128_3 ⟨913838513914127732621,984770902183611232881⟩ ⟨913838513914127732624,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g128_4 n) :=
    cheap (x:=buyer128 n) low (g128_4_ticket n)
      (by unfold buyer128 g128_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g128_4 ⟨101537612657125303630,109418989131512359209⟩ ⟨913838513914127732621,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g128_5 n) :=
    cheap (x:=buyer128 n) low (g128_5_ticket n)
      (by unfold buyer128 g128_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g128_5 ⟨101537612657125303630,109418989131512359209⟩ ⟨24673639875681448781279,26588814358957503287787⟩
    93 93 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g128_6 n) :=
    cheap (x:=buyer128 n) low (g128_6_ticket n)
      (by unfold buyer128 g128_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g128_6 ⟨2741515541742383197922,2954312706550833698643⟩ ⟨24673639875681448781279,26588814358957503287787⟩
    91 91 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g128_7 n) :=
    cheap (x:=buyer128 n) low (g128_7_ticket n)
      (by unfold buyer128 g128_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g128_7 ⟨17987083469371776161559863,19383245667680019896796723⟩ ⟨2741515541742383197922,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g128_8 n) :=
    cheap (x:=buyer128 n) low (g128_8_ticket n)
      (by unfold buyer128 g128_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g128_8 ⟨666188276643399117095734,717897987691852588770249⟩ ⟨17987083469371776161559863,19383245667680019896796723⟩
    97 97 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b128 ⟨666188276643399117095734,717897987691852588770249⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b128) ⟨2741515541742383197925,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b128 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer129 (n : ℕ) : ℕ := 2314494761452813023634+2393397489569403764736*n
private def b129 : Form := ⟨2314494761452813023634,2393397489569403764736⟩
private def g129_0 : Form := ⟨109088387459019515871767522098,112807286079880277550182694912⟩
private theorem g129_0_ticket (n : ℕ) : Ticket (value g129_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_1 : Form := ⟨349477006893860861149862840626,361390919907272705569701494784⟩
private theorem g129_1_ticket (n : ℕ) : Ticket (value g129_1 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_2 : Form := ⟨1745414199344312253948890635570,1804916577278084440802923118592⟩
private theorem g129_2_ticket (n : ℕ) : Ticket (value g129_2 n) := by
  let r := Row314JointInterior.b41472_31204[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_3 : Form := ⟨11505415864818464564603424562,11897643453737373022870831104⟩
private theorem g129_3_ticket (n : ℕ) : Ticket (value g129_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g129_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨101596477868984933822,105059972107298930688⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g129_4 : Form := ⟨621292456700197086488576642866,642472746501818143235024879616⟩
private theorem g129_4_ticket (n : ℕ) : Ticket (value g129_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g129_5 : Form := ⟨1379092700716493632749592941106,1426106925256758076683791106048⟩
private theorem g129_5_ticket (n : ℕ) : Ticket (value g129_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g129_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:15843:14. -/
theorem pay129 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer129 n)) : Q P (buyer129 n) := by
  apply transfer inv low (by constructor <;> unfold buyer129 <;> omega) (by unfold buyer129; omega)
  intro budget
  have paid0 : Q P (value g129_0 n) :=
    cheap (x:=buyer129 n) low (g129_0_ticket n)
      (by unfold buyer129 g129_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g129_0 ⟨8570755145526075417824,8862938119652501095929⟩ ⟨8570755145526075417835,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g129_1 n) :=
    cheap (x:=buyer129 n) low (g129_1_ticket n)
      (by unfold buyer129 g129_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g129_1 ⟨8570755145526075417824,8862938119652501095929⟩ ⟨77136796309734678760415,79766443076872509863361⟩
    76 76 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g129_2 n) :=
    cheap (x:=buyer129 n) low (g129_2_ticket n)
      (by unfold buyer129 g129_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g129_2 ⟨8570755145526075417826,8862938119652501095929⟩ ⟨77136796309734678760415,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g129_3 n) :=
    cheap (x:=buyer129 n) low (g129_3_ticket n)
      (by unfold buyer129 g129_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g129_3 ⟨77136796309734678760424,79766443076872509863361⟩ ⟨8570755145526075417826,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g129_4 n) :=
    cheap (x:=buyer129 n) low (g129_4_ticket n)
      (by unfold buyer129 g129_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g129_4 ⟨6248080501088508979592831,6461081889226673298932241⟩ ⟨77136796309734678760424,79766443076872509863361⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g129_5 n) :=
    cheap (x:=buyer129 n) low (g129_5_ticket n)
      (by unfold buyer129 g129_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g129_5 ⟨25712265436578226253503,26588814358957503287787⟩ ⟨6248080501088508979592831,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b129 ⟨25712265436578226253503,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b129) ⟨8570755145526075417835,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b129 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer130 (n : ℕ) : ℕ := 187549726776878037394+4786794979138807529472*n
private def b130 : Form := ⟨187549726776878037394,4786794979138807529472⟩
private def g130_0 : Form := ⟨55875792749042788161637934386,1426106925256758076683791106048⟩
private theorem g130_0_ticket (n : ℕ) : Ticket (value g130_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_1 : Form := ⟨3314896884281591191258829362,84605464559910208162637021184⟩
private theorem g130_1_ticket (n : ℕ) : Ticket (value g130_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_2 : Form := ⟨59668143917068641443670489394,1522898362078383746927466381312⟩
private theorem g130_2_ticket (n : ℕ) : Ticket (value g130_2 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_3 : Form := ⟨1473287504125151640584457010,37602428693293425850060898304⟩
private theorem g130_3_ticket (n : ℕ) : Ticket (value g130_3 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_4 : Form := ⟨20953422280891045560149636914,534790096971284278756421664768⟩
private theorem g130_4_ticket (n : ℕ) : Ticket (value g130_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_5 : Form := ⟨932314748704197522794385202,23795286907474746045741662208⟩
private theorem g130_5_ticket (n : ℕ) : Ticket (value g130_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g130_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨8232635468943891902,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g130_6 : Form := ⟨50344996430026666230888517426,1284945493003636286470049759232⟩
private theorem g130_6_ticket (n : ℕ) : Ticket (value g130_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g130_7 : Form := ⟨111751585498085576321614516786,2852213850513516153367582212096⟩
private theorem g130_7_ticket (n : ℕ) : Ticket (value g130_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g130_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1283:15. -/
theorem pay130 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer130 n)) : Q P (buyer130 n) := by
  apply transfer inv low (by constructor <;> unfold buyer130 <;> omega) (by unfold buyer130; omega)
  intro budget
  have paid0 : Q P (value g130_0 n) :=
    cheap (x:=buyer130 n) low (g130_0_ticket n)
      (by unfold buyer130 g130_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g130_0 ⟨115751884787585486747,2954312706550833698643⟩ ⟨115751884787585486746,2954312706550833698643⟩
    97 97 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g130_1 n) :=
    cheap (x:=buyer130 n) low (g130_1_ticket n)
      (by unfold buyer130 g130_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g130_1 ⟨115751884787585486747,2954312706550833698643⟩ ⟨12861320531953942970,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g130_2 n) :=
    cheap (x:=buyer130 n) low (g130_2_ticket n)
      (by unfold buyer130 g130_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g130_2 ⟨38583961595861828905,984770902183611232881⟩ ⟨12861320531953942970,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g130_3 n) :=
    cheap (x:=buyer130 n) low (g130_3_ticket n)
      (by unfold buyer130 g130_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g130_3 ⟨4287106843984647659,109418989131512359209⟩ ⟨38583961595861828905,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g130_4 n) :=
    cheap (x:=buyer130 n) low (g130_4_ticket n)
      (by unfold buyer130 g130_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g130_4 ⟨4287106843984647659,109418989131512359209⟩ ⟨38583961595861828915,984770902183611232881⟩
    94 94 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g130_5 n) :=
    cheap (x:=buyer130 n) low (g130_5_ticket n)
      (by unfold buyer130 g130_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g130_5 ⟨347255654362756460234,8862938119652501095929⟩ ⟨38583961595861828915,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g130_6 n) :=
    cheap (x:=buyer130 n) low (g130_6_ticket n)
      (by unfold buyer130 g130_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g130_6 ⟨84383124010149819836380,2153693963075557766310747⟩ ⟨347255654362756460234,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g130_7 n) :=
    cheap (x:=buyer130 n) low (g130_7_ticket n)
      (by unfold buyer130 g130_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g130_7 ⟨84383124010149819837763,2153693963075557766310747⟩ ⟨84383124010149819836380,2153693963075557766310747⟩
    98 98 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b130 ⟨84383124010149819837763,2153693963075557766310747⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b130) ⟨115751884787585486746,2954312706550833698643⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b130 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer131 (n : ℕ) : ℕ := 332462465403150530962+4786794979138807529472*n
private def b131 : Form := ⟨332462465403150530962,4786794979138807529472⟩
private def g131_0 : Form := ⟨326455284877472104698384946,4700303586661678231257612288⟩
private theorem g131_0_ticket (n : ℕ) : Ticket (value g131_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g131_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g131_1 : Form := ⟨83572552928632858802837915698,1203277718185389627201948745728⟩
private theorem g131_1_ticket (n : ℕ) : Ticket (value g131_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g131_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g131_2 : Form := ⟨105771512300300961923065913650,1522898362078383746927466381312⟩
private theorem g131_2_ticket (n : ℕ) : Ticket (value g131_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g131_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2275:15. -/
theorem pay131 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer131 n)) : Q P (buyer131 n) := by
  apply transfer inv low (by constructor <;> unfold buyer131 <;> omega) (by unfold buyer131; omega)
  intro budget
  have paid0 : Q P (value g131_0 n) :=
    cheap (x:=buyer131 n) low (g131_0_ticket n)
      (by unfold buyer131 g131_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g131_0 ⟨68396361954935997098,984770902183611232881⟩ ⟨5540105318349815764958,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g131_1 n) :=
    cheap (x:=buyer131 n) low (g131_1_ticket n)
      (by unfold buyer131 g131_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g131_1 ⟨68396361954935997098,984770902183611232881⟩ ⟨22798787318311999034,328256967394537077627⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g131_2 n) :=
    cheap (x:=buyer131 n) low (g131_2_ticket n)
      (by unfold buyer131 g131_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g131_2 ⟨615567257594423973884,8862938119652501095929⟩ ⟨22798787318311999034,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b131 ⟨615567257594423973884,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b131) ⟨5540105318349815764958,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b131 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer132 (n : ℕ) : ℕ := 486724412973053507986+4786794979138807529472*n
private def b132 : Form := ⟨486724412973053507986,4786794979138807529472⟩
private def g132_0 : Form := ⟨477929912181998844572897842,4700303586661678231257612288⟩
private theorem g132_0_ticket (n : ℕ) : Ticket (value g132_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g132_1 : Form := ⟨122350057518591704210713217074,1203277718185389627201948745728⟩
private theorem g132_1_ticket (n : ℕ) : Ticket (value g132_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g132_2 : Form := ⟨154849291546967625642408091954,1522898362078383746927466381312⟩
private theorem g132_2_ticket (n : ℕ) : Ticket (value g132_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g132_3 : Form := ⟨6797225417699539122852595762,66848762121410534844552708096⟩
private theorem g132_3_ticket (n : ℕ) : Ticket (value g132_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g132_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3331:15. -/
theorem pay132 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer132 n)) : Q P (buyer132 n) := by
  apply transfer inv low (by constructor <;> unfold buyer132 <;> omega) (by unfold buyer132; omega)
  intro budget
  have paid0 : Q P (value g132_0 n) :=
    cheap (x:=buyer132 n) low (g132_0_ticket n)
      (by unfold buyer132 g132_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g132_0 ⟨100132142982337530971,984770902183611232881⟩ ⟨901189286841037778734,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g132_1 n) :=
    cheap (x:=buyer132 n) low (g132_1_ticket n)
      (by unfold buyer132 g132_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g132_1 ⟨100132142982337530971,984770902183611232881⟩ ⟨100132142982337530973,984770902183611232881⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g132_2 n) :=
    cheap (x:=buyer132 n) low (g132_2_ticket n)
      (by unfold buyer132 g132_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g132_2 ⟨901189286841037778732,8862938119652501095929⟩ ⟨100132142982337530973,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g132_3 n) :=
    cheap (x:=buyer132 n) low (g132_3_ticket n)
      (by unfold buyer132 g132_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g132_3 ⟨901189286841037778732,8862938119652501095929⟩ ⟨1970900970321349622089664,19383245667680019896796723⟩
    91 91 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b132 ⟨1970900970321349622089664,19383245667680019896796723⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b132) ⟨901189286841037778734,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b132 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer133 (n : ℕ) : ℕ := 519446644275760200082+4786794979138807529472*n
private def b133 : Form := ⟨519446644275760200082,4786794979138807529472⟩
private def g133_0 : Form := ⟨510060893731443910606885426,4700303586661678231257612288⟩
private theorem g133_0_ticket (n : ℕ) : Ticket (value g133_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_1 : Form := ⟨130575588795249641115414038578,1203277718185389627201948745728⟩
private theorem g133_1_ticket (n : ℕ) : Ticket (value g133_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_2 : Form := ⟨34859474205958369765627863346,321236373250909071617512439808⟩
private theorem g133_2_ticket (n : ℕ) : Ticket (value g133_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_3 : Form := ⟨27543288261497971172841768754,253816393679730624487911063552⟩
private theorem g133_3_ticket (n : ℕ) : Ticket (value g133_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_4 : Form := ⟨232134380080443806427957203506,2139160387885137115025686659072⟩
private theorem g133_4_ticket (n : ℕ) : Ticket (value g133_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_5 : Form := ⟨2582183274515434797450301234,23795286907474746045741662208⟩
private theorem g133_5_ticket (n : ℕ) : Ticket (value g133_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g133_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨22801498788510735806,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g133_6 : Form := ⟨139437896823833479062307983154,1284945493003636286470049759232⟩
private theorem g133_6_ticket (n : ℕ) : Ticket (value g133_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g133_7 : Form := ⟨309512506773925075236749611570,2852213850513516153367582212096⟩
private theorem g133_7_ticket (n : ℕ) : Ticket (value g133_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g133_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3555:15. -/
theorem pay133 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer133 n)) : Q P (buyer133 n) := by
  apply transfer inv low (by constructor <;> unfold buyer133 <;> omega) (by unfold buyer133; omega)
  intro budget
  have paid0 : Q P (value g133_0 n) :=
    cheap (x:=buyer133 n) low (g133_0_ticket n)
      (by unfold buyer133 g133_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g133_0 ⟨8655982001040148181468,79766443076872509863361⟩ ⟨320591925964449932648,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g133_1 n) :=
    cheap (x:=buyer133 n) low (g133_1_ticket n)
      (by unfold buyer133 g133_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g133_1 ⟨8655982001040148181468,79766443076872509863361⟩ ⟨3957925011906789292,36472996377170786403⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g133_2 n) :=
    cheap (x:=buyer133 n) low (g133_2_ticket n)
      (by unfold buyer133 g133_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g133_2 ⟨2103403626252756008093564,19383245667680019896796723⟩ ⟨3957925011906789292,36472996377170786403⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g133_3 n) :=
    cheap (x:=buyer133 n) low (g133_3_ticket n)
      (by unfold buyer133 g133_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g133_3 ⟨25967946003120444544402,239299329230617529590083⟩ ⟨2103403626252756008093564,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g133_4 n) :=
    cheap (x:=buyer133 n) low (g133_4_ticket n)
      (by unfold buyer133 g133_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g133_4 ⟨25967946003120444544402,239299329230617529590083⟩ ⟨961775777893349797940,8862938119652501095929⟩
    96 96 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g133_5 n) :=
    cheap (x:=buyer133 n) low (g133_5_ticket n)
      (by unfold buyer133 g133_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g133_5 ⟨961775777893349797939,8862938119652501095929⟩ ⟨961775777893349797940,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g133_6 n) :=
    cheap (x:=buyer133 n) low (g133_6_ticket n)
      (by unfold buyer133 g133_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g133_6 ⟨233711514028084000898942,2153693963075557766310747⟩ ⟨961775777893349797939,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g133_7 n) :=
    cheap (x:=buyer133 n) low (g133_7_ticket n)
      (by unfold buyer133 g133_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g133_7 ⟨8655982001040148181495,79766443076872509863361⟩ ⟨233711514028084000898942,2153693963075557766310747⟩
    98 98 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b133 ⟨8655982001040148181495,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b133) ⟨320591925964449932648,2954312706550833698643⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b133 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer134 (n : ℕ) : ℕ := 818621330471935670674+4786794979138807529472*n
private def b134 : Form := ⟨818621330471935670674,4786794979138807529472⟩
private def g134_0 : Form := ⟨803829867897798800060486194,4700303586661678231257612288⟩
private theorem g134_0_ticket (n : ℕ) : Ticket (value g134_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_1 : Form := ⟨86813625732962270406589059634,507632787359461248975822127104⟩
private theorem g134_1_ticket (n : ℕ) : Ticket (value g134_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_2 : Form := ⟨292995986848747662622260498994,1713260657338181715293399678976⟩
private theorem g134_2_ticket (n : ℕ) : Ticket (value g134_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_3 : Form := ⟨173627251465924540813190514994,1015265574718922497951644254208⟩
private theorem g134_3_ticket (n : ℕ) : Ticket (value g134_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_4 : Form := ⟨4069388706232606425309155122,23795286907474746045741662208⟩
private theorem g134_4_ticket (n : ℕ) : Ticket (value g134_4 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g134_4) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨35933995301923102142,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g134_5 : Form := ⟨219746990136560746966686093106,1284945493003636286470049759232⟩
private theorem g134_5_ticket (n : ℕ) : Ticket (value g134_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g134_6 : Form := ⟨487775872431019834822223499826,2852213850513516153367582212096⟩
private theorem g134_6_ticket (n : ℕ) : Ticket (value g134_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g134_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5603:15. -/
theorem pay134 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer134 n)) : Q P (buyer134 n) := by
  apply transfer inv low (by constructor <;> unfold buyer134 <;> omega) (by unfold buyer134; omega)
  intro budget
  have paid0 : Q P (value g134_0 n) :=
    cheap (x:=buyer134 n) low (g134_0_ticket n)
      (by unfold buyer134 g134_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g134_0 ⟨4547128231114893349309,26588814358957503287787⟩ ⟨4547128231114893349319,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g134_1 n) :=
    cheap (x:=buyer134 n) low (g134_1_ticket n)
      (by unfold buyer134 g134_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g134_1 ⟨56137385569319670980,328256967394537077627⟩ ⟨4547128231114893349309,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g134_2 n) :=
    cheap (x:=buyer134 n) low (g134_2_ticket n)
      (by unfold buyer134 g134_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g134_2 ⟨56137385569319670980,328256967394537077627⟩ ⟨122772462240102120431126,717897987691852588770249⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g134_3 n) :=
    cheap (x:=buyer134 n) low (g134_3_ticket n)
      (by unfold buyer134 g134_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g134_3 ⟨13641384693344680047917,79766443076872509863361⟩ ⟨122772462240102120431126,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g134_4 n) :=
    cheap (x:=buyer134 n) low (g134_4_ticket n)
      (by unfold buyer134 g134_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g134_4 ⟨1515709410371631116435,8862938119652501095929⟩ ⟨13641384693344680047917,79766443076872509863361⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g134_5 n) :=
    cheap (x:=buyer134 n) low (g134_5_ticket n)
      (by unfold buyer134 g134_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g134_5 ⟨40924154080034040143707,239299329230617529590083⟩ ⟨1515709410371631116435,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g134_6 n) :=
    cheap (x:=buyer134 n) low (g134_6_ticket n)
      (by unfold buyer134 g134_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g134_6 ⟨4547128231114893349318,26588814358957503287787⟩ ⟨40924154080034040143707,239299329230617529590083⟩
    98 98 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b134 ⟨4547128231114893349318,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b134) ⟨4547128231114893349319,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b134 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer135 (n : ℕ) : ℕ := 1622653299624157247890+4786794979138807529472*n
private def b135 : Form := ⟨1622653299624157247890,4786794979138807529472⟩
private def g135_0 : Form := ⟨458880187959324738855446814514,1353687432958563330602192338944⟩
private theorem g135_0_ticket (n : ℕ) : Ticket (value g135_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_1 : Form := ⟨483429333817231000604922963250,1426106925256758076683791106048⟩
private theorem g135_1_ticket (n : ℕ) : Ticket (value g135_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_2 : Form := ⟨28680011747457796177518170674,84605464559910208162637021184⟩
private theorem g135_2_ticket (n : ℕ) : Ticket (value g135_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_3 : Form := ⟨516240211454240331196338633010,1522898362078383746927466381312⟩
private theorem g135_3_ticket (n : ℕ) : Ticket (value g135_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_4 : Form := ⟨12746671887759020523366386482,37602428693293425850060898304⟩
private theorem g135_4_ticket (n : ℕ) : Ticket (value g135_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_5 : Form := ⟨181286000181461625226381522738,534790096971284278756421664768⟩
private theorem g135_5_ticket (n : ℕ) : Ticket (value g135_5 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_5) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_6 : Form := ⟨15107166681788468768858689330,44565841414273689896368472064⟩
private theorem g135_6_ticket (n : ℕ) : Ticket (value g135_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_7 : Form := ⟨435577678414515279459702263602,1284945493003636286470049759232⟩
private theorem g135_7_ticket (n : ℕ) : Ticket (value g135_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g135_8 : Form := ⟨966858667634462001208184574514,2852213850513516153367582212096⟩
private theorem g135_8_ticket (n : ℕ) : Ticket (value g135_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g135_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:11107:15. -/
theorem pay135 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer135 n)) : Q P (buyer135 n) := by
  apply transfer inv low (by constructor <;> unfold buyer135 <;> omega) (by unfold buyer135; omega)
  intro budget
  have paid0 : Q P (value g135_0 n) :=
    cheap (x:=buyer135 n) low (g135_0_ticket n)
      (by unfold buyer135 g135_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g135_0 ⟨1001468682552337386632,2954312706550833698643⟩ ⟨9013218142971036479690,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g135_1 n) :=
    cheap (x:=buyer135 n) low (g135_1_ticket n)
      (by unfold buyer135 g135_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g135_1 ⟨3004406047657012159898,8862938119652501095929⟩ ⟨1001468682552337386632,2954312706550833698643⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g135_2 n) :=
    cheap (x:=buyer135 n) low (g135_2_ticket n)
      (by unfold buyer135 g135_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g135_2 ⟨3004406047657012159898,8862938119652501095929⟩ ⟨3004406047657012159817,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g135_3 n) :=
    cheap (x:=buyer135 n) low (g135_3_ticket n)
      (by unfold buyer135 g135_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g135_3 ⟨3004406047657012159804,8862938119652501095929⟩ ⟨3004406047657012159817,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g135_4 n) :=
    cheap (x:=buyer135 n) low (g135_4_ticket n)
      (by unfold buyer135 g135_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g135_4 ⟨37091432687123606914,109418989131512359209⟩ ⟨3004406047657012159804,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g135_5 n) :=
    cheap (x:=buyer135 n) low (g135_5_ticket n)
      (by unfold buyer135 g135_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g135_5 ⟨37091432687123606914,109418989131512359209⟩ ⟨3004406047657012159889,8862938119652501095929⟩
    94 94 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g135_6 n) :=
    cheap (x:=buyer135 n) low (g135_6_ticket n)
      (by unfold buyer135 g135_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g135_6 ⟨3004406047657012159892,8862938119652501095929⟩ ⟨3004406047657012159889,8862938119652501095929⟩
    92 92 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g135_7 n) :=
    cheap (x:=buyer135 n) low (g135_7_ticket n)
      (by unfold buyer135 g135_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g135_7 ⟨6570636026225885593680341,19383245667680019896796723⟩ ⟨3004406047657012159892,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g135_8 n) :=
    cheap (x:=buyer135 n) low (g135_8_ticket n)
      (by unfold buyer135 g135_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g135_8 ⟨243356889860217984951586,717897987691852588770249⟩ ⟨6570636026225885593680341,19383245667680019896796723⟩
    98 98 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b135 ⟨243356889860217984951586,717897987691852588770249⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b135) ⟨9013218142971036479690,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b135 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths16
