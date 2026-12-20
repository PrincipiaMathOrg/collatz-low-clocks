import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths24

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


abbrev buyer192 (n : ℕ) : ℕ := 15384688864648228895122+19147179916555230117888*n
private def b192 : Form := ⟨15384688864648228895122,19147179916555230117888⟩
private def g192_0 : Form := ⟨725121926285865719055968332594,902458288639042220401461559296⟩
private theorem g192_0_ticket (n : ℕ) : Ticket (value g192_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_1 : Form := ⟨8701463115430388628671819452978,10829499463668506644817538711552⟩
private theorem g192_1_ticket (n : ℕ) : Ticket (value g192_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_2 : Form := ⟨4129795970799969603061095321394,5139781972014545145880199036928⟩
private theorem g192_2_ticket (n : ℕ) : Ticket (value g192_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_3 : Form := ⟨9166973487860820942139983434290,11408855402054064613470328848384⟩
private theorem g192_3_ticket (n : ℕ) : Ticket (value g192_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:105315:17. -/
theorem pay192 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer192 n)) : Q P (buyer192 n) := by
  apply transfer inv low (by constructor <;> unfold buyer192 <;> omega) (by unfold buyer192; omega)
  intro budget
  have paid0 : Q P (value g192_0 n) :=
    cheap (x:=buyer192 n) low (g192_0_ticket n)
      (by unfold buyer192 g192_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g192_0 ⟨21364014856243464608015,26588814358957503287787⟩ ⟨64092044568730393824059,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g192_1 n) :=
    cheap (x:=buyer192 n) low (g192_1_ticket n)
      (by unfold buyer192 g192_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g192_1 ⟨7121338285414488202672,8862938119652501095929⟩ ⟨21364014856243464608015,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g192_2 n) :=
    cheap (x:=buyer192 n) low (g192_2_ticket n)
      (by unfold buyer192 g192_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g192_2 ⟨15574366830201485699242730,19383245667680019896796723⟩ ⟨7121338285414488202672,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g192_3 n) :=
    cheap (x:=buyer192 n) low (g192_3_ticket n)
      (by unfold buyer192 g192_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g192_3 ⟨46723100490604457097737552,58149737003040059690390169⟩ ⟨15574366830201485699242730,19383245667680019896796723⟩
    100 100 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b192 ⟨46723100490604457097737552,58149737003040059690390169⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b192) ⟨64092044568730393824059,79766443076872509863361⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b192 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer193 (n : ℕ) : ℕ := 16132625580138667571602+19147179916555230117888*n
private def b193 : Form := ⟨16132625580138667571602,19147179916555230117888⟩
private def g193_0 : Form := ⟨15841129233038089703966675506,18801214346646712925030449152⟩
private theorem g193_0_ticket (n : ℕ) : Ticket (value g193_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g193_1 : Form := ⟨2403157975500889460275894063666,2852213850513516153367582212096⟩
private theorem g193_1_ticket (n : ℕ) : Ticket (value g193_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g193_2 : Form := ⟨1623963264030670414808250189874,1927418239505454429705074638848⟩
private theorem g193_2_ticket (n : ℕ) : Ticket (value g193_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g193_3 : Form := ⟨4330568704081787772822040596274,5139781972014545145880199036928⟩
private theorem g193_3_ticket (n : ℕ) : Ticket (value g193_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g193_4 : Form := ⟨9612631902003557841103668154930,11408855402054064613470328848384⟩
private theorem g193_4_ticket (n : ℕ) : Ticket (value g193_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:110435:17. -/
theorem pay193 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer193 n)) : Q P (buyer193 n) := by
  apply transfer inv low (by constructor <;> unfold buyer193 <;> omega) (by unfold buyer193; omega)
  intro budget
  have paid0 : Q P (value g193_0 n) :=
    cheap (x:=buyer193 n) low (g193_0_ticket n)
      (by unfold buyer193 g193_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g193_0 ⟨7467546805713414026734,8862938119652501095929⟩ ⟨201623763754262178721786,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g193_1 n) :=
    cheap (x:=buyer193 n) low (g193_1_ticket n)
      (by unfold buyer193 g193_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g193_1 ⟨7467546805713414026734,8862938119652501095929⟩ ⟨1814613873788359608495689,2153693963075557766310747⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g193_2 n) :=
    cheap (x:=buyer193 n) low (g193_2_ticket n)
      (by unfold buyer193 g193_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g193_2 ⟨1814613873788359608495689,2153693963075557766310747⟩ ⟨7467546805713414026732,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g193_3 n) :=
    cheap (x:=buyer193 n) low (g193_3_ticket n)
      (by unfold buyer193 g193_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g193_3 ⟨1814613873788359608495706,2153693963075557766310747⟩ ⟨7467546805713414026732,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g193_4 n) :=
    cheap (x:=buyer193 n) low (g193_4_ticket n)
      (by unfold buyer193 g193_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g193_4 ⟨604871291262786536165351,717897987691852588770249⟩ ⟨1814613873788359608495706,2153693963075557766310747⟩
    100 100 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b193 ⟨604871291262786536165351,717897987691852588770249⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b193) ⟨201623763754262178721786,239299329230617529590083⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b193 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer194 (n : ℕ) : ℕ := 18077261040413808130450+19147179916555230117888*n
private def b194 : Form := ⟨18077261040413808130450,19147179916555230117888⟩
private def g194_0 : Form := ⟨56866146218138847822641738290,60231819984545450928283582464⟩
private theorem g194_0_ticket (n : ℕ) : Ticket (value g194_0 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_0) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_1 : Form := ⟨11232819006052118088423059506,11897643453737373022870831104⟩
private theorem g194_1_ticket (n : ℕ) : Ticket (value g194_1 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_1) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_2 : Form := ⟨1514720218890188500088384164402,1604370290913852836269264994304⟩
private theorem g194_2_ticket (n : ℕ) : Ticket (value g194_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_3 : Form := ⟨4852577810614515014200498310962,5139781972014545145880199036928⟩
private theorem g194_3_ticket (n : ℕ) : Ticket (value g194_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_4 : Form := ⟨10771343778774673778409248428594,11408855402054064613470328848384⟩
private theorem g194_4_ticket (n : ℕ) : Ticket (value g194_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:123747:17. -/
theorem pay194 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer194 n)) : Q P (buyer194 n) := by
  apply transfer inv low (by constructor <;> unfold buyer194 <;> omega) (by unfold buyer194; omega)
  intro budget
  have paid0 : Q P (value g194_0 n) :=
    cheap (x:=buyer194 n) low (g194_0_ticket n)
      (by unfold buyer194 g194_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g194_0 ⟨225927601879246771570658,239299329230617529590083⟩ ⟨25103066875471863507865,26588814358957503287787⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g194_1 n) :=
    cheap (x:=buyer194 n) low (g194_1_ticket n)
      (by unfold buyer194 g194_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g194_1 ⟨309914405870023006271,328256967394537077627⟩ ⟨225927601879246771570658,239299329230617529590083⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g194_2 n) :=
    cheap (x:=buyer194 n) low (g194_2_ticket n)
      (by unfold buyer194 g194_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g194_2 ⟨2789229652830207056429,2954312706550833698643⟩ ⟨309914405870023006271,328256967394537077627⟩
    94 94 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g194_3 n) :=
    cheap (x:=buyer194 n) low (g194_3_ticket n)
      (by unfold buyer194 g194_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g194_3 ⟨2033348416913220944136641,2153693963075557766310747⟩ ⟨2789229652830207056429,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g194_4 n) :=
    cheap (x:=buyer194 n) low (g194_4_ticket n)
      (by unfold buyer194 g194_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g194_4 ⟨677782805637740314712330,717897987691852588770249⟩ ⟨2033348416913220944136641,2153693963075557766310747⟩
    100 100 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b194 ⟨677782805637740314712330,717897987691852588770249⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b194) ⟨25103066875471863507865,26588814358957503287787⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b194 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer195 (n : ℕ) : ℕ := 1772240642722244983186+38294359833110460235776*n
private def b195 : Form := ⟨1772240642722244983186,38294359833110460235776⟩
private def g195_0 : Form := ⟨1740218473053055010193838642,37602428693293425850060898304⟩
private theorem g195_0_ticket (n : ℕ) : Ticket (value g195_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_1 : Form := ⟨187943595089729941100991124018,4061062298875689991806577016832⟩
private theorem g195_1_ticket (n : ℕ) : Ticket (value g195_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_2 : Form := ⟨634309633427838551215867466290,13706085258705453722347197431808⟩
private theorem g195_2_ticket (n : ℕ) : Ticket (value g195_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_3 : Form := ⟨105718272237973091869311024946,2284347543117575620391199571968⟩
private theorem g195_3_ticket (n : ℕ) : Ticket (value g195_3 n) := by
  let r := Row314JointInterior.b41472_29874[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_3) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_4 : Form := ⟨475732225070878913411891318578,10279563944029090291760398073856⟩
private theorem g195_4_ticket (n : ℕ) : Ticket (value g195_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_5 : Form := ⟨1055990350463009381000921518642,22817710804108129226940657696768⟩
private theorem g195_5_ticket (n : ℕ) : Ticket (value g195_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:12131:18. -/
theorem pay195 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer195 n)) : Q P (buyer195 n) := by
  apply transfer inv low (by constructor <;> unfold buyer195 <;> omega) (by unfold buyer195; omega)
  intro budget
  have paid0 : Q P (value g195_0 n) :=
    cheap (x:=buyer195 n) low (g195_0_ticket n)
      (by unfold buyer195 g195_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g195_0 ⟨410171607987019102394,8862938119652501095929⟩ ⟨11074633415649515764612,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g195_1 n) :=
    cheap (x:=buyer195 n) low (g195_1_ticket n)
      (by unfold buyer195 g195_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g195_1 ⟨410171607987019102397,8862938119652501095929⟩ ⟨410171607987019102394,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g195_2 n) :=
    cheap (x:=buyer195 n) low (g195_2_ticket n)
      (by unfold buyer195 g195_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g195_2 ⟨410171607987019102397,8862938119652501095929⟩ ⟨299015102222536925643974,6461081889226673298932241⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g195_3 n) :=
    cheap (x:=buyer195 n) low (g195_3_ticket n)
      (by unfold buyer195 g195_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g195_3 ⟨1230514823961057307178,26588814358957503287787⟩ ⟨299015102222536925643974,6461081889226673298932241⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g195_4 n) :=
    cheap (x:=buyer195 n) low (g195_4_ticket n)
      (by unfold buyer195 g195_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g195_4 ⟨99671700740845641881323,2153693963075557766310747⟩ ⟨1230514823961057307178,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g195_5 n) :=
    cheap (x:=buyer195 n) low (g195_5_ticket n)
      (by unfold buyer195 g195_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g195_5 ⟨299015102222536925644490,6461081889226673298932241⟩ ⟨99671700740845641881323,2153693963075557766310747⟩
    101 101 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b195 ⟨299015102222536925644490,6461081889226673298932241⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b195) ⟨11074633415649515764612,239299329230617529590083⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b195 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer196 (n : ℕ) : ℕ := 3417701416801210071442+38294359833110460235776*n
private def b196 : Form := ⟨3417701416801210071442,38294359833110460235776⟩
private def g196_0 : Form := ⟨3355947830968006902188642866,37602428693293425850060898304⟩
private theorem g196_0_ticket (n : ℕ) : Ticket (value g196_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_1 : Form := ⟨859122644727809766960343943218,9626221745483117017615589965824⟩
private theorem g196_1_ticket (n : ℕ) : Ticket (value g196_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_2 : Form := ⟨229358059572719721721543598386,2569890986007272572940099518464⟩
private theorem g196_2_ticket (n : ℕ) : Ticket (value g196_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_3 : Form := ⟨181221182872272372718256670514,2030531149437844995903288508416⟩
private theorem g196_3_ticket (n : ℕ) : Ticket (value g196_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_4 : Form := ⟨95458071636423307440071389234,1069580193942568557512843329536⟩
private theorem g196_4_ticket (n : ℕ) : Ticket (value g196_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_5 : Form := ⟨917432238290878886885970923314,10279563944029090291760398073856⟩
private theorem g196_5_ticket (n : ℕ) : Ticket (value g196_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_6 : Form := ⟨2036438861577030558721027904050,22817710804108129226940657696768⟩
private theorem g196_6_ticket (n : ℕ) : Ticket (value g196_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:23395:18. -/
theorem pay196 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer196 n)) : Q P (buyer196 n) := by
  apply transfer inv low (by constructor <;> unfold buyer196 <;> omega) (by unfold buyer196; omega)
  intro budget
  have paid0 : Q P (value g196_0 n) :=
    cheap (x:=buyer196 n) low (g196_0_ticket n)
      (by unfold buyer196 g196_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g196_0 ⟨2373002940947512526585,26588814358957503287787⟩ ⟨7119008822842537579730,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g196_1 n) :=
    cheap (x:=buyer196 n) low (g196_1_ticket n)
      (by unfold buyer196 g196_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g196_1 ⟨2373002940947512526585,26588814358957503287787⟩ ⟨3255148067143364234,36472996377170786403⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g196_2 n) :=
    cheap (x:=buyer196 n) low (g196_2_ticket n)
      (by unfold buyer196 g196_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g196_2 ⟨1729919143950736631872775,19383245667680019896796723⟩ ⟨3255148067143364234,36472996377170786403⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g196_3 n) :=
    cheap (x:=buyer196 n) low (g196_3_ticket n)
      (by unfold buyer196 g196_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g196_3 ⟨2373002940947512526576,26588814358957503287787⟩ ⟨1729919143950736631872775,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g196_4 n) :=
    cheap (x:=buyer196 n) low (g196_4_ticket n)
      (by unfold buyer196 g196_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g196_4 ⟨2373002940947512526576,26588814358957503287787⟩ ⟨7119008822842537579724,79766443076872509863361⟩
    95 95 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g196_5 n) :=
    cheap (x:=buyer196 n) low (g196_5_ticket n)
      (by unfold buyer196 g196_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g196_5 ⟨576639714650245543957463,6461081889226673298932241⟩ ⟨7119008822842537579724,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g196_6 n) :=
    cheap (x:=buyer196 n) low (g196_6_ticket n)
      (by unfold buyer196 g196_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g196_6 ⟨192213238216748514652661,2153693963075557766310747⟩ ⟨576639714650245543957463,6461081889226673298932241⟩
    101 101 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b196 ⟨192213238216748514652661,2153693963075557766310747⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b196) ⟨7119008822842537579730,79766443076872509863361⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b196 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer197 (n : ℕ) : ℕ := 3716876102997385542034+38294359833110460235776*n
private def b197 : Form := ⟨3716876102997385542034,38294359833110460235776⟩
private def g197_0 : Form := ⟨3649716805134361791642243634,37602428693293425850060898304⟩
private theorem g197_0_ticket (n : ℕ) : Ticket (value g197_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_1 : Form := ⟨138418889202132832394137778482,1426106925256758076683791106048⟩
private theorem g197_1_ticket (n : ℕ) : Ticket (value g197_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g197_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨3666848320487680233693,37778931862957161709568⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g197_2 : Form := ⟨2102236879757392391986131800626,21658998927337013289635077423104⟩
private theorem g197_2_ticket (n : ℕ) : Ticket (value g197_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_3 : Form := ⟨997741331603606154790349033266,10279563944029090291760398073856⟩
private theorem g197_3_ticket (n : ℕ) : Ticket (value g197_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_4 : Form := ⟨2214702227234125318306501792306,22817710804108129226940657696768⟩
private theorem g197_4_ticket (n : ℕ) : Ticket (value g197_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:25443:18. -/
theorem pay197 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer197 n)) : Q P (buyer197 n) := by
  apply transfer inv low (by constructor <;> unfold buyer197 <;> omega) (by unfold buyer197; omega)
  intro budget
  have paid0 : Q P (value g197_0 n) :=
    cheap (x:=buyer197 n) low (g197_0_ticket n)
      (by unfold buyer197 g197_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g197_0 ⟨860242684375622673674,8862938119652501095929⟩ ⟨7742184159380604063038,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g197_1 n) :=
    cheap (x:=buyer197 n) low (g197_1_ticket n)
      (by unfold buyer197 g197_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g197_1 ⟨860242684375622673674,8862938119652501095929⟩ ⟨7742184159380604063029,79766443076872509863361⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g197_2 n) :=
    cheap (x:=buyer197 n) low (g197_2_ticket n)
      (by unfold buyer197 g197_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g197_2 ⟨2580728053126868021011,26588814358957503287787⟩ ⟨7742184159380604063029,79766443076872509863361⟩
    93 93 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g197_3 n) :=
    cheap (x:=buyer197 n) low (g197_3_ticket n)
      (by unfold buyer197 g197_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g197_3 ⟨1881350750729486787316114,19383245667680019896796723⟩ ⟨2580728053126868021011,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g197_4 n) :=
    cheap (x:=buyer197 n) low (g197_4_ticket n)
      (by unfold buyer197 g197_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g197_4 ⟨209038972303276309701965,2153693963075557766310747⟩ ⟨1881350750729486787316114,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b197 ⟨209038972303276309701965,2153693963075557766310747⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b197) ⟨7742184159380604063038,79766443076872509863361⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b197 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer198 (n : ℕ) : ℕ := 4763987504683999689106+38294359833110460235776*n
private def b198 : Form := ⟨4763987504683999689106,38294359833110460235776⟩
private def g198_0 : Form := ⟨4677908214716603904729846322,37602428693293425850060898304⟩
private theorem g198_0_ticket (n : ℕ) : Ticket (value g198_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g198_1 : Form := ⟨2128968005275467732642583163698,17113283103081096920205493272576⟩
private theorem g198_1_ticket (n : ℕ) : Ticket (value g198_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g198_2 : Form := ⟨1705097544264202123274937829426,13706085258705453722347197431808⟩
private theorem g198_2_ticket (n : ℕ) : Ticket (value g198_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g198_3 : Form := ⟨1136731696176134748850003265842,9137390172470302481564798287872⟩
private theorem g198_3_ticket (n : ℕ) : Ticket (value g198_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g198_4 : Form := ⟨66530250164858366645084751922,534790096971284278756421664768⟩
private theorem g198_4_ticket (n : ℕ) : Ticket (value g198_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:32611:18. -/
theorem pay198 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer198 n)) : Q P (buyer198 n) := by
  apply transfer inv low (by constructor <;> unfold buyer198 <;> omega) (by unfold buyer198; omega)
  intro budget
  have paid0 : Q P (value g198_0 n) :=
    cheap (x:=buyer198 n) low (g198_0_ticket n)
      (by unfold buyer198 g198_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g198_0 ⟨367529549528290250171,2954312706550833698643⟩ ⟨89309680535374530791512,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g198_1 n) :=
    cheap (x:=buyer198 n) low (g198_1_ticket n)
      (by unfold buyer198 g198_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g198_1 ⟨367529549528290250171,2954312706550833698643⟩ ⟨89309680535374530791489,717897987691852588770249⟩
    99 99 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g198_2 n) :=
    cheap (x:=buyer198 n) low (g198_2_ticket n)
      (by unfold buyer198 g198_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g198_2 ⟨89309680535374530791489,717897987691852588770249⟩ ⟨89309680535374530791492,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g198_3 n) :=
    cheap (x:=buyer198 n) low (g198_3_ticket n)
      (by unfold buyer198 g198_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g198_3 ⟨29769893511791510263832,239299329230617529590083⟩ ⟨89309680535374530791492,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g198_4 n) :=
    cheap (x:=buyer198 n) low (g198_4_ticket n)
      (by unfold buyer198 g198_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g198_4 ⟨29769893511791510263832,239299329230617529590083⟩ ⟨2411361374455112331370715,19383245667680019896796723⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b198 ⟨2411361374455112331370715,19383245667680019896796723⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b198) ⟨89309680535374530791512,717897987691852588770249⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b198 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer199 (n : ℕ) : ℕ := 5212749533978262894994+38294359833110460235776*n
private def b199 : Form := ⟨5212749533978262894994,38294359833110460235776⟩
private def g199_0 : Form := ⟨5118561675966136238910247474,37602428693293425850060898304⟩
private theorem g199_0_ticket (n : ℕ) : Ticket (value g199_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_1 : Form := ⟨1310351789047330877161074722866,9626221745483117017615589965824⟩
private theorem g199_1_ticket (n : ℕ) : Ticket (value g199_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_2 : Form := ⟨1658413983013028141407709372722,12183186896627069975419731050496⟩
private theorem g199_2_ticket (n : ℕ) : Ticket (value g199_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_3 : Form := ⟨2329514291639699337176241287986,17113283103081096920205493272576⟩
private theorem g199_3_ticket (n : ℕ) : Ticket (value g199_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_4 : Form := ⟨72797321613740604286761568306,534790096971284278756421664768⟩
private theorem g199_4_ticket (n : ℕ) : Ticket (value g199_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:35683:18. -/
theorem pay199 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer199 n)) : Q P (buyer199 n) := by
  apply transfer inv low (by constructor <;> unfold buyer199 <;> omega) (by unfold buyer199; omega)
  intro budget
  have paid0 : Q P (value g199_0 n) :=
    cheap (x:=buyer199 n) low (g199_0_ticket n)
      (by unfold buyer199 g199_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g199_0 ⟨14894459316969734540,109418989131512359209⟩ ⟨10858060842070936479574,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g199_1 n) :=
    cheap (x:=buyer199 n) low (g199_1_ticket n)
      (by unfold buyer199 g199_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g199_1 ⟨14894459316969734540,109418989131512359209⟩ ⟨1206451204674548497739,8862938119652501095929⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g199_2 n) :=
    cheap (x:=buyer199 n) low (g199_2_ticket n)
      (by unfold buyer199 g199_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g199_2 ⟨10858060842070936479578,79766443076872509863361⟩ ⟨1206451204674548497739,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g199_3 n) :=
    cheap (x:=buyer199 n) low (g199_3_ticket n)
      (by unfold buyer199 g199_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g199_3 ⟨10858060842070936479578,79766443076872509863361⟩ ⟨10858060842070936479572,79766443076872509863361⟩
    99 99 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g199_4 n) :=
    cheap (x:=buyer199 n) low (g199_4_ticket n)
      (by unfold buyer199 g199_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g199_4 ⟨10858060842070936479572,79766443076872509863361⟩ ⟨879502928207745854845433,6461081889226673298932241⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b199 ⟨879502928207745854845433,6461081889226673298932241⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b199) ⟨10858060842070936479574,79766443076872509863361⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b199 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths24
