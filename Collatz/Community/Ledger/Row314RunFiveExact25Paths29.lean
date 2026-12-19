import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths29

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


abbrev buyer232 (n : ℕ) : ℕ := 324464509314654140818+598349372392350941184*n
private def b232 : Form := ⟨324464509314654140818,598349372392350941184⟩
private def g232_0 : Form := ⟨318601841842507295031595570,587537948332709778907201536⟩
private theorem g232_0_ticket (n : ℕ) : Ticket (value g232_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_1 : Form := ⟨81562071511681867528139835442,150409714773173703400243593216⟩
private theorem g232_1_ticket (n : ℕ) : Ticket (value g232_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_2 : Form := ⟨183514660901284201937725966642,338421858239640832650548084736⟩
private theorem g232_2_ticket (n : ℕ) : Ticket (value g232_2 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_2) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_3 : Form := ⟨4301124864873848482957136434,7931762302491582015247220736⟩
private theorem g232_3_ticket (n : ℕ) : Ticket (value g232_3 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_3) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_4 : Form := ⟨87097778513695431779413118770,160618186625454535808756219904⟩
private theorem g232_4_ticket (n : ℕ) : Ticket (value g232_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_5 : Form := ⟨193332317657319982289136685618,356526731314189519170947776512⟩
private theorem g232_5_ticket (n : ℕ) : Ticket (value g232_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4442:13. -/
theorem pay232 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer232 n)) : Q P (buyer232 n) := by
  apply transfer inv low (by constructor <;> unfold buyer232 <;> omega) (by unfold buyer232; omega)
  intro budget
  have paid0 : Q P (value g232_0 n) :=
    cheap (x:=buyer232 n) low (g232_0_ticket n)
      (by unfold buyer232 g232_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g232_0 ⟨178002586396874189285,328256967394537077627⟩ ⟨4806069832715603110654,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g232_1 n) :=
    cheap (x:=buyer232 n) low (g232_1_ticket n)
      (by unfold buyer232 g232_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g232_1 ⟨178002586396874189285,328256967394537077627⟩ ⟨19778065155208243255,36472996377170786403⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g232_2 n) :=
    cheap (x:=buyer232 n) low (g232_2_ticket n)
      (by unfold buyer232 g232_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g232_2 ⟨19778065155208243255,36472996377170786403⟩ ⟨59334195465624729761,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g232_3 n) :=
    cheap (x:=buyer232 n) low (g232_3_ticket n)
      (by unfold buyer232 g232_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g232_3 ⟨534007759190622567848,984770902183611232881⟩ ⟨59334195465624729761,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g232_4 n) :=
    cheap (x:=buyer232 n) low (g232_4_ticket n)
      (by unfold buyer232 g232_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g232_4 ⟨3503624908049674667631764,6461081889226673298932241⟩ ⟨534007759190622567848,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g232_5 n) :=
    cheap (x:=buyer232 n) low (g232_5_ticket n)
      (by unfold buyer232 g232_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g232_5 ⟨43254628494440427995864,79766443076872509863361⟩ ⟨3503624908049674667631764,6461081889226673298932241⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b232 ⟨43254628494440427995864,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b232) ⟨4806069832715603110654,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b232 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer233 (n : ℕ) : ℕ := 398235611135488424338+598349372392350941184*n
private def b233 : Form := ⟨398235611135488424338,598349372392350941184⟩
private def g233_0 : Form := ⟨391039992210675859081433650,587537948332709778907201536⟩
private theorem g233_0_ticket (n : ℕ) : Ticket (value g233_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_1 : Form := ⟨100106238005933019924898383922,150409714773173703400243593216⟩
private theorem g233_1_ticket (n : ℕ) : Ticket (value g233_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_2 : Form := ⟨26725139467648378244185268530,40154546656363633952189054976⟩
private theorem g233_2_ticket (n : ℕ) : Ticket (value g233_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_3 : Form := ⟨21116159579376496390467372850,31727049209966328060988882944⟩
private theorem g233_3_ticket (n : ℕ) : Ticket (value g233_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_4 : Form := ⟨44491661335970231077619398450,66848762121410534844552708096⟩
private theorem g233_4_ticket (n : ℕ) : Ticket (value g233_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_5 : Form := ⟨190045436214388467513224726578,285543442889696952548899946496⟩
private theorem g233_5_ticket (n : ℕ) : Ticket (value g233_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_6 : Form := ⟨37539839252224882471752020530,56403643039940138775091347456⟩
private theorem g233_6_ticket (n : ℕ) : Ticket (value g233_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_7 : Form := ⟨88983322671940462155264048946,133697524242821069689105416192⟩
private theorem g233_7_ticket (n : ℕ) : Ticket (value g233_7 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_8 : Form := ⟨5561457666996278884742613298,8356095265176316855569088512⟩
private theorem g233_8_ticket (n : ℕ) : Ticket (value g233_8 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_8) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:5452:13. -/
theorem pay233 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer233 n)) : Q P (buyer233 n) := by
  apply transfer inv low (by constructor <;> unfold buyer233 <;> omega) (by unfold buyer233; omega)
  intro budget
  have paid0 : Q P (value g233_0 n) :=
    cheap (x:=buyer233 n) low (g233_0_ticket n)
      (by unfold buyer233 g233_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g233_0 ⟨24274857921436575074,36472996377170786403⟩ ⟨5898790474909087742846,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g233_1 n) :=
    cheap (x:=buyer233 n) low (g233_1_ticket n)
      (by unfold buyer233 g233_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g233_1 ⟨24274857921436575074,36472996377170786403⟩ ⟨8091619307145525026,12157665459056928801⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g233_2 n) :=
    cheap (x:=buyer233 n) low (g233_2_ticket n)
      (by unfold buyer233 g233_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g233_2 ⟨17696371424727263228419,26588814358957503287787⟩ ⟨8091619307145525026,12157665459056928801⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g233_3 n) :=
    cheap (x:=buyer233 n) low (g233_3_ticket n)
      (by unfold buyer233 g233_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g233_3 ⟨218473721292929175661,328256967394537077627⟩ ⟨17696371424727263228419,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g233_4 n) :=
    cheap (x:=buyer233 n) low (g233_4_ticket n)
      (by unfold buyer233 g233_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g233_4 ⟨218473721292929175661,328256967394537077627⟩ ⟨218473721292929175659,328256967394537077627⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g233_5 n) :=
    cheap (x:=buyer233 n) low (g233_5_ticket n)
      (by unfold buyer233 g233_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g233_5 ⟨72824573764309725220,109418989131512359209⟩ ⟨218473721292929175659,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g233_6 n) :=
    cheap (x:=buyer233 n) low (g233_6_ticket n)
      (by unfold buyer233 g233_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g233_6 ⟨116105892917635574041057183,174449211009120179071170507⟩ ⟨72824573764309725220,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g233_7 n) :=
    cheap (x:=buyer233 n) low (g233_7_ticket n)
      (by unfold buyer233 g233_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g233_7 ⟨1966263491636362580939,2954312706550833698643⟩ ⟨116105892917635574041057183,174449211009120179071170507⟩
    92 92 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g233_8 n) :=
    cheap (x:=buyer233 n) low (g233_8_ticket n)
      (by unfold buyer233 g233_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g233_8 ⟨53089114274181789685562,79766443076872509863361⟩ ⟨1966263491636362580939,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b233 ⟨53089114274181789685562,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b233) ⟨5898790474909087742846,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b233 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer234 (n : ℕ) : ℕ := 407584820079118907794+598349372392350941184*n
private def b234 : Form := ⟨407584820079118907794,598349372392350941184⟩
private def g234_0 : Form := ⟨400220272653374449376858674,587537948332709778907201536⟩
private theorem g234_0_ticket (n : ℕ) : Ticket (value g234_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_1 : Form := ⟨102456389799263859040527190066,150409714773173703400243593216⟩
private theorem g234_1_ticket (n : ℕ) : Ticket (value g234_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_2 : Form := ⟨129671368339693321598891401522,190362295259797968365933297664⟩
private theorem g234_2_ticket (n : ℕ) : Ticket (value g234_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_3 : Form := ⟨5692021655514658835620038706,8356095265176316855569088512⟩
private theorem g234_3_ticket (n : ℕ) : Ticket (value g234_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:5580:13. -/
theorem pay234 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer234 n)) : Q P (buyer234 n) := by
  apply transfer inv low (by constructor <;> unfold buyer234 <;> omega) (by unfold buyer234; omega)
  intro budget
  have paid0 : Q P (value g234_0 n) :=
    cheap (x:=buyer234 n) low (g234_0_ticket n)
      (by unfold buyer234 g234_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g234_0 ⟨24844748489829868612,36472996377170786403⟩ ⟨6037273883028658072472,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g234_1 n) :=
    cheap (x:=buyer234 n) low (g234_1_ticket n)
      (by unfold buyer234 g234_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g234_1 ⟨24844748489829868612,36472996377170786403⟩ ⟨920175869993698838,1350851717672992089⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g234_2 n) :=
    cheap (x:=buyer234 n) low (g234_2_ticket n)
      (by unfold buyer234 g234_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g234_2 ⟨2012424627676219357484,2954312706550833698643⟩ ⟨920175869993698838,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g234_3 n) :=
    cheap (x:=buyer234 n) low (g234_3_ticket n)
      (by unfold buyer234 g234_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g234_3 ⟨2012424627676219357484,2954312706550833698643⟩ ⟨670808209225406452496,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b234 ⟨670808209225406452496,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b234) ⟨6037273883028658072472,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b234 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer235 (n : ℕ) : ℕ := 458859387879342340498+598349372392350941184*n
private def b235 : Form := ⟨458859387879342340498,598349372392350941184⟩
private def g235_0 : Form := ⟨129763691483414264793098919730,169210929119820416325274042368⟩
private theorem g235_0_ticket (n : ℕ) : Ticket (value g235_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_1 : Form := ⟨291968305837682095783857132082,380724590519595936731866595328⟩
private theorem g235_1_ticket (n : ℕ) : Ticket (value g235_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_2 : Form := ⟨6082673038285043662163055154,7931762302491582015247220736⟩
private theorem g235_2_ticket (n : ℕ) : Ticket (value g235_2 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_2) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_3 : Form := ⟨123174129025272134158332972850,160618186625454535808756219904⟩
private theorem g235_3_ticket (n : ℕ) : Ticket (value g235_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_4 : Form := ⟨273411563948593018821673783858,356526731314189519170947776512⟩
private theorem g235_4_ticket (n : ℕ) : Ticket (value g235_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:6282:13. -/
theorem pay235 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer235 n)) : Q P (buyer235 n) := by
  apply transfer inv low (by constructor <;> unfold buyer235 <;> omega) (by unfold buyer235; omega)
  intro budget
  have paid0 : Q P (value g235_0 n) :=
    cheap (x:=buyer235 n) low (g235_0_ticket n)
      (by unfold buyer235 g235_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g235_0 ⟨2265589608144808866335,2954312706550833698643⟩ ⟨6796768824434426598998,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g235_1 n) :=
    cheap (x:=buyer235 n) low (g235_1_ticket n)
      (by unfold buyer235 g235_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g235_1 ⟨2265589608144808866335,2954312706550833698643⟩ ⟨6796768824434426598976,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g235_2 n) :=
    cheap (x:=buyer235 n) low (g235_2_ticket n)
      (by unfold buyer235 g235_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g235_2 ⟨6796768824434426598976,8862938119652501095929⟩ ⟨251732178682756540703,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g235_3 n) :=
    cheap (x:=buyer235 n) low (g235_3_ticket n)
      (by unfold buyer235 g235_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g235_3 ⟨183512758259729518171636,239299329230617529590083⟩ ⟨251732178682756540703,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g235_4 n) :=
    cheap (x:=buyer235 n) low (g235_4_ticket n)
      (by unfold buyer235 g235_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g235_4 ⟨20390306473303279796987,26588814358957503287787⟩ ⟨183512758259729518171636,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b235 ⟨20390306473303279796987,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b235) ⟨6796768824434426598998,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b235 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer236 (n : ℕ) : ℕ := 502099479243633326482+598349372392350941184*n
private def b236 : Form := ⟨502099479243633326482,598349372392350941184⟩
private def g236_0 : Form := ⟨493027170253780510644671026,587537948332709778907201536⟩
private theorem g236_0_ticket (n : ℕ) : Ticket (value g236_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g236_1 : Form := ⟨168286607446623747633505407538,200546286364231604533658124288⟩
private theorem g236_1_ticket (n : ℕ) : Ticket (value g236_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g236_2 : Form := ⟨283983650066177574131529978418,338421858239640832650548084736⟩
private theorem g236_2_ticket (n : ℕ) : Ticket (value g236_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g236_3 : Form := ⟨134781302668127247097637621554,160618186625454535808756219904⟩
private theorem g236_3_ticket (n : ℕ) : Ticket (value g236_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g236_4 : Form := ⟨299176191016219995793011806770,356526731314189519170947776512⟩
private theorem g236_4_ticket (n : ℕ) : Ticket (value g236_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:6874:13. -/
theorem pay236 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer236 n)) : Q P (buyer236 n) := by
  apply transfer inv low (by constructor <;> unfold buyer236 <;> omega) (by unfold buyer236; omega)
  intro budget
  have paid0 : Q P (value g236_0 n) :=
    cheap (x:=buyer236 n) low (g236_0_ticket n)
      (by unfold buyer236 g236_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g236_0 ⟨30605985954680820467,36472996377170786403⟩ ⟨275453873592127384204,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g236_1 n) :=
    cheap (x:=buyer236 n) low (g236_1_ticket n)
      (by unfold buyer236 g236_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g236_1 ⟨2479084862329146457820,2954312706550833698643⟩ ⟨30605985954680820467,36472996377170786403⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g236_2 n) :=
    cheap (x:=buyer236 n) low (g236_2_ticket n)
      (by unfold buyer236 g236_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g236_2 ⟨2479084862329146457826,2954312706550833698643⟩ ⟨2479084862329146457820,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g236_3 n) :=
    cheap (x:=buyer236 n) low (g236_3_ticket n)
      (by unfold buyer236 g236_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g236_3 ⟨5421758593913843303252272,6461081889226673298932241⟩ ⟨2479084862329146457826,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g236_4 n) :=
    cheap (x:=buyer236 n) low (g236_4_ticket n)
      (by unfold buyer236 g236_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g236_4 ⟨200805873848660863084648,239299329230617529590083⟩ ⟨5421758593913843303252272,6461081889226673298932241⟩
    95 95 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b236 ⟨200805873848660863084648,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b236) ⟨275453873592127384204,328256967394537077627⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b236 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer237 (n : ℕ) : ℕ := 576893150792677194130+598349372392350941184*n
private def b237 : Form := ⟨576893150792677194130,598349372392350941184⟩
private def g237_0 : Form := ⟨566469413795369233008071218,587537948332709778907201536⟩
private theorem g237_0_ticket (n : ℕ) : Ticket (value g237_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_1 : Form := ⟨145016169931614523650117601330,150409714773173703400243593216⟩
private theorem g237_1_ticket (n : ℕ) : Ticket (value g237_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_2 : Form := ⟨61178696689899877164928242226,63454098419932656121977765888⟩
private theorem g237_2_ticket (n : ℕ) : Ticket (value g237_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_3 : Form := ⟨326286382346132678212848489010,338421858239640832650548084736⟩
private theorem g237_3_ticket (n : ℕ) : Ticket (value g237_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_4 : Form := ⟨154858575996309064073732149042,160618186625454535808756219904⟩
private theorem g237_4_ticket (n : ℕ) : Ticket (value g237_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_5 : Form := ⟨343742032430493685689380278834,356526731314189519170947776512⟩
private theorem g237_5_ticket (n : ℕ) : Ticket (value g237_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:7898:13. -/
theorem pay237 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer237 n)) : Q P (buyer237 n) := by
  apply transfer inv low (by constructor <;> unfold buyer237 <;> omega) (by unfold buyer237; omega)
  intro budget
  have paid0 : Q P (value g237_0 n) :=
    cheap (x:=buyer237 n) low (g237_0_ticket n)
      (by unfold buyer237 g237_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g237_0 ⟨316485994516444518907,328256967394537077627⟩ ⟨2848373950648000670167,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g237_1 n) :=
    cheap (x:=buyer237 n) low (g237_1_ticket n)
      (by unfold buyer237 g237_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g237_1 ⟨316485994516444518907,328256967394537077627⟩ ⟨3907234500203018752,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g237_2 n) :=
    cheap (x:=buyer237 n) low (g237_2_ticket n)
      (by unfold buyer237 g237_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g237_2 ⟨3907234500203018752,4052555153018976267⟩ ⟨949457983549333556717,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g237_3 n) :=
    cheap (x:=buyer237 n) low (g237_3_ticket n)
      (by unfold buyer237 g237_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g237_3 ⟨105495331505481506302,109418989131512359209⟩ ⟨949457983549333556717,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g237_4 n) :=
    cheap (x:=buyer237 n) low (g237_4_ticket n)
      (by unfold buyer237 g237_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g237_4 ⟨2076464610022392488539601,2153693963075557766310747⟩ ⟨105495331505481506302,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g237_5 n) :=
    cheap (x:=buyer237 n) low (g237_5_ticket n)
      (by unfold buyer237 g237_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g237_5 ⟨230718290002488054283409,239299329230617529590083⟩ ⟨2076464610022392488539601,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b237 ⟨230718290002488054283409,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b237) ⟨2848373950648000670167,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b237 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer238 (n : ℕ) : ℕ := 585658034177330772370+598349372392350941184*n
private def b238 : Form := ⟨585658034177330772370,598349372392350941184⟩
private def g238_0 : Form := ⟨575075926710399161410032178,587537948332709778907201536⟩
private theorem g238_0_ticket (n : ℕ) : Ticket (value g238_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_1 : Form := ⟨130861721989210831396260691762,133697524242821069689105416192⟩
private theorem g238_1_ticket (n : ℕ) : Ticket (value g238_1 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_1) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_2 : Form := ⟨55207288964198319495297479218,56403643039940138775091347456⟩
private theorem g238_2_ticket (n : ℕ) : Ticket (value g238_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_3 : Form := ⟨279486900381253992444923611186,285543442889696952548899946496⟩
private theorem g238_3_ticket (n : ℕ) : Ticket (value g238_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_4 : Form := ⟨6550474227685640447925719602,6692424442727272325364842496⟩
private theorem g238_4_ticket (n : ℕ) : Ticket (value g238_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_5 : Form := ⟨32715430497302707849108285234,33424381060705267422276354048⟩
private theorem g238_5_ticket (n : ℕ) : Ticket (value g238_5 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_6 : Form := ⟨82810933446297479243055346738,84605464559910208162637021184⟩
private theorem g238_6_ticket (n : ℕ) : Ticket (value g238_6 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_7 : Form := ⟨16357715248651353924554142514,16712190530352633711138177024⟩
private theorem g238_7_ticket (n : ℕ) : Ticket (value g238_7 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_7) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:8018:13. -/
theorem pay238 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer238 n)) : Q P (buyer238 n) := by
  apply transfer inv low (by constructor <;> unfold buyer238 <;> omega) (by unfold buyer238; omega)
  intro budget
  have paid0 : Q P (value g238_0 n) :=
    cheap (x:=buyer238 n) low (g238_0_ticket n)
      (by unfold buyer238 g238_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g238_0 ⟨35699382909695881459,36472996377170786403⟩ ⟨2891650015685366398174,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g238_1 n) :=
    cheap (x:=buyer238 n) low (g238_1_ticket n)
      (by unfold buyer238 g238_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g238_1 ⟨35699382909695881459,36472996377170786403⟩ ⟨18972115752911688938272625,19383245667680019896796723⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g238_2 n) :=
    cheap (x:=buyer238 n) low (g238_2_ticket n)
      (by unfold buyer238 g238_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g238_2 ⟨18972115752911688938272625,19383245667680019896796723⟩ ⟨963883338561788799385,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g238_3 n) :=
    cheap (x:=buyer238 n) low (g238_3_ticket n)
      (by unfold buyer238 g238_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g238_3 ⟨963883338561788799385,984770902183611232881⟩ ⟨107098148729087644376,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g238_4 n) :=
    cheap (x:=buyer238 n) low (g238_4_ticket n)
      (by unfold buyer238 g238_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g238_4 ⟨963883338561788799386,984770902183611232881⟩ ⟨107098148729087644376,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g238_5 n) :=
    cheap (x:=buyer238 n) low (g238_5_ticket n)
      (by unfold buyer238 g238_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g238_5 ⟨963883338561788799386,984770902183611232881⟩ ⟨18972115752911688938297627,19383245667680019896796723⟩
    90 90 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g238_6 n) :=
    cheap (x:=buyer238 n) low (g238_6_ticket n)
      (by unfold buyer238 g238_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g238_6 ⟨18972115752911688938297627,19383245667680019896796723⟩ ⟨56916347258735066814892883,58149737003040059690390169⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g238_7 n) :=
    cheap (x:=buyer238 n) low (g238_7_ticket n)
      (by unfold buyer238 g238_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g238_7 ⟨2108012861434632104268116,2153693963075557766310747⟩ ⟨56916347258735066814892883,58149737003040059690390169⟩
    89 89 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b238 ⟨2108012861434632104268116,2153693963075557766310747⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b238) ⟨2891650015685366398174,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b238 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer239 (n : ℕ) : ℕ := 594422917561984350610+598349372392350941184*n
private def b239 : Form := ⟨594422917561984350610,598349372392350941184⟩
private def g239_0 : Form := ⟨583682439625429089811993138,587537948332709778907201536⟩
private theorem g239_0_ticket (n : ℕ) : Ticket (value g239_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_1 : Form := ⟨149422704544109846991921612850,150409714773173703400243593216⟩
private theorem g239_1_ticket (n : ℕ) : Ticket (value g239_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_2 : Form := ⟨39891046733150419356926943538,40154546656363633952189054976⟩
private theorem g239_2_ticket (n : ℕ) : Ticket (value g239_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_3 : Form := ⟨31518851739773170849917585202,31727049209966328060988882944⟩
private theorem g239_3_ticket (n : ℕ) : Ticket (value g239_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_4 : Form := ⟨141834832828979268824964942130,142771721444848476274449973248⟩
private theorem g239_4_ticket (n : ℕ) : Ticket (value g239_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_5 : Form := ⟨8301261363561658166253062194,8356095265176316855569088512⟩
private theorem g239_5_ticket (n : ℕ) : Ticket (value g239_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:8138:13. -/
theorem pay239 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer239 n)) : Q P (buyer239 n) := by
  apply transfer inv low (by constructor <;> unfold buyer239 <;> omega) (by unfold buyer239; omega)
  intro budget
  have paid0 : Q P (value g239_0 n) :=
    cheap (x:=buyer239 n) low (g239_0_ticket n)
      (by unfold buyer239 g239_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g239_0 ⟨12077885105854864717,12157665459056928801⟩ ⟨2934926080722732126181,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g239_1 n) :=
    cheap (x:=buyer239 n) low (g239_1_ticket n)
      (by unfold buyer239 g239_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g239_1 ⟨12077885105854864717,12157665459056928801⟩ ⟨4025961701951621573,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g239_2 n) :=
    cheap (x:=buyer239 n) low (g239_2_ticket n)
      (by unfold buyer239 g239_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g239_2 ⟨26414334726504589135522,26588814358957503287787⟩ ⟨4025961701951621573,4052555153018976267⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g239_3 n) :=
    cheap (x:=buyer239 n) low (g239_3_ticket n)
      (by unfold buyer239 g239_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g239_3 ⟨2934926080722732126176,2954312706550833698643⟩ ⟨26414334726504589135522,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g239_4 n) :=
    cheap (x:=buyer239 n) low (g239_4_ticket n)
      (by unfold buyer239 g239_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g239_4 ⟨26414334726504589135586,26588814358957503287787⟩ ⟨2934926080722732126176,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g239_5 n) :=
    cheap (x:=buyer239 n) low (g239_5_ticket n)
      (by unfold buyer239 g239_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g239_5 ⟨26414334726504589135586,26588814358957503287787⟩ ⟨8804778242168196378542,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b239 ⟨8804778242168196378542,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b239) ⟨2934926080722732126181,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b239 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths29
