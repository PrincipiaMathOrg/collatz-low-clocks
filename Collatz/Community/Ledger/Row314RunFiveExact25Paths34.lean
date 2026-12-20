import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths34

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


abbrev buyer272 (n : ℕ) : ℕ := 2343893641138838567314+2393397489569403764736*n
private def b272 : Form := ⟨2343893641138838567314,2393397489569403764736⟩
private def g272_0 : Form := ⟨2301542417465402798843400754,2350151793330839115628806144⟩
private theorem g272_0_ticket (n : ℕ) : Ticket (value g272_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g272_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g272_1 : Form := ⟨589194858871143116503961962546,601638859092694813600974372864⟩
private theorem g272_1_ticket (n : ℕ) : Ticket (value g272_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g272_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g272_2 : Form := ⟨261864381720508051779425433394,267395048485642139378210832384⟩
private theorem g272_2_ticket (n : ℕ) : Ticket (value g272_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g272_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g272_3 : Form := ⟨1325688432460072012133998301746,1353687432958563330602192338944⟩
private theorem g272_3_ticket (n : ℕ) : Ticket (value g272_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g272_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g272_4 : Form := ⟨629184158374604490133965360946,642472746501818143235024879616⟩
private theorem g272_4_ticket (n : ℕ) : Ticket (value g272_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g272_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g272_5 : Form := ⟨1396610035842709609491085431346,1426106925256758076683791106048⟩
private theorem g272_5_ticket (n : ℕ) : Ticket (value g272_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g272_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:32090:15. -/
theorem pay272 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer272 n)) : Q P (buyer272 n) := by
  apply transfer inv low (by constructor <;> unfold buyer272 <;> omega) (by unfold buyer272; omega)
  intro budget
  have paid0 : Q P (value g272_0 n) :=
    cheap (x:=buyer272 n) low (g272_0_ticket n)
      (by unfold buyer272 g272_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g272_0 ⟨35718606982039911841,36472996377170786403⟩ ⟨78116593469721287196185,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g272_1 n) :=
    cheap (x:=buyer272 n) low (g272_1_ticket n)
      (by unfold buyer272 g272_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g272_1 ⟨35718606982039911841,36472996377170786403⟩ ⟨35718606982039911842,36472996377170786403⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g272_2 n) :=
    cheap (x:=buyer272 n) low (g272_2_ticket n)
      (by unfold buyer272 g272_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g272_2 ⟨35718606982039911842,36472996377170786403⟩ ⟨2893207165545232859114,2954312706550833698643⟩
    93 93 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g272_3 n) :=
    cheap (x:=buyer272 n) low (g272_3_ticket n)
      (by unfold buyer272 g272_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g272_3 ⟨2893207165545232859116,2954312706550833698643⟩ ⟨2893207165545232859114,2954312706550833698643⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g272_4 n) :=
    cheap (x:=buyer272 n) low (g272_4_ticket n)
      (by unfold buyer272 g272_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g272_4 ⟨18982332213142272788646058,19383245667680019896796723⟩ ⟨2893207165545232859116,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g272_5 n) :=
    cheap (x:=buyer272 n) low (g272_5_ticket n)
      (by unfold buyer272 g272_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g272_5 ⟨2109148023682474754296778,2153693963075557766310747⟩ ⟨18982332213142272788646058,19383245667680019896796723⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b272 ⟨2109148023682474754296778,2153693963075557766310747⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b272) ⟨78116593469721287196185,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b272 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer273 (n : ℕ) : ℕ := 90734285723892054418+4786794979138807529472*n
private def b273 : Form := ⟨90734285723892054418,4786794979138807529472⟩
private def g273_0 : Form := ⟨89094830775042537645969970,4700303586661678231257612288⟩
private theorem g273_0_ticket (n : ℕ) : Ticket (value g273_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g273_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g273_1 : Form := ⟨30411035571214519516615447090,1604370290913852836269264994304⟩
private theorem g273_1_ticket (n : ℕ) : Ticket (value g273_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g273_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g273_2 : Form := ⟨5068505928535753252752746290,267395048485642139378210832384⟩
private theorem g273_2_ticket (n : ℕ) : Ticket (value g273_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g273_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g273_3 : Form := ⟨12829655631606125421030388786,676843716479281665301096169472⟩
private theorem g273_3_ticket (n : ℕ) : Ticket (value g273_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g273_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g273_4 : Form := ⟨2534252964267876626376373042,133697524242821069689105416192⟩
private theorem g273_4_ticket (n : ℕ) : Ticket (value g273_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g273_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1242:16. -/
theorem pay273 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer273 n)) : Q P (buyer273 n) := by
  apply transfer inv low (by constructor <;> unfold buyer273 <;> omega) (by unfold buyer273; omega)
  intro budget
  have paid0 : Q P (value g273_0 n) :=
    cheap (x:=buyer273 n) low (g273_0_ticket n)
      (by unfold buyer273 g273_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g273_0 ⟨503994236147379326267,26588814358957503287787⟩ ⟨503994236147379326276,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g273_1 n) :=
    cheap (x:=buyer273 n) low (g273_1_ticket n)
      (by unfold buyer273 g273_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g273_1 ⟨167998078715793108752,8862938119652501095929⟩ ⟨503994236147379326267,26588814358957503287787⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g273_2 n) :=
    cheap (x:=buyer273 n) low (g273_2_ticket n)
      (by unfold buyer273 g273_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g273_2 ⟨167998078715793108752,8862938119652501095929⟩ ⟨1102235394454318586509991,58149737003040059690390169⟩
    93 93 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g273_3 n) :=
    cheap (x:=buyer273 n) low (g273_3_ticket n)
      (by unfold buyer273 g273_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g273_3 ⟨1102235394454318586509991,58149737003040059690390169⟩ ⟨9920118550088867278589900,523347633027360537213511521⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g273_4 n) :=
    cheap (x:=buyer273 n) low (g273_4_ticket n)
      (by unfold buyer273 g273_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g273_4 ⟨13607844375979241809300,717897987691852588770249⟩ ⟨9920118550088867278589900,523347633027360537213511521⟩
    92 92 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b273 ⟨13607844375979241809300,717897987691852588770249⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b273) ⟨503994236147379326276,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b273 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer274 (n : ℕ) : ℕ := 2179113833507351296402+4786794979138807529472*n
private def b274 : Form := ⟨2179113833507351296402,4786794979138807529472⟩
private def g274_0 : Form := ⟨616245112702897961728261791538,1353687432958563330602192338944⟩
private theorem g274_0_ticket (n : ℕ) : Ticket (value g274_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g274_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g274_1 : Form := ⟨1643320300541061231273201930802,3609833154556168881605846237184⟩
private theorem g274_1_ticket (n : ℕ) : Ticket (value g274_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g274_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g274_2 : Form := ⟨121727429669708239353549317938,267395048485642139378210832384⟩
private theorem g274_2_ticket (n : ℕ) : Ticket (value g274_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g274_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g274_3 : Form := ⟨308122556351448980863671710770,676843716479281665301096169472⟩
private theorem g274_3_ticket (n : ℕ) : Ticket (value g274_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g274_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g274_4 : Form := ⟨60863714834854119676774658866,133697524242821069689105416192⟩
private theorem g274_4_ticket (n : ℕ) : Ticket (value g274_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g274_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:29834:16. -/
theorem pay274 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer274 n)) : Q P (buyer274 n) := by
  apply transfer inv low (by constructor <;> unfold buyer274 <;> omega) (by unfold buyer274; omega)
  intro budget
  have paid0 : Q P (value g274_0 n) :=
    cheap (x:=buyer274 n) low (g274_0_ticket n)
      (by unfold buyer274 g274_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g274_0 ⟨1344904829934806968742,2954312706550833698643⟩ ⟨12104143469413262718673,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g274_1 n) :=
    cheap (x:=buyer274 n) low (g274_1_ticket n)
      (by unfold buyer274 g274_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g274_1 ⟨1344904829934806968742,2954312706550833698643⟩ ⟨108937291224719364467885,239299329230617529590083⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g274_2 n) :=
    cheap (x:=buyer274 n) low (g274_2_ticket n)
      (by unfold buyer274 g274_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g274_2 ⟨108937291224719364467885,239299329230617529590083⟩ ⟨26471761767606805565691443,58149737003040059690390169⟩
    93 93 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g274_3 n) :=
    cheap (x:=buyer274 n) low (g274_3_ticket n)
      (by unfold buyer274 g274_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g274_3 ⟨26471761767606805565691443,58149737003040059690390169⟩ ⟨2941306863067422840632383,6461081889226673298932241⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g274_4 n) :=
    cheap (x:=buyer274 n) low (g274_4_ticket n)
      (by unfold buyer274 g274_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g274_4 ⟨108937291224719364468047,239299329230617529590083⟩ ⟨2941306863067422840632383,6461081889226673298932241⟩
    92 92 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b274 ⟨108937291224719364468047,239299329230617529590083⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b274) ⟨12104143469413262718673,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b274 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer275 (n : ℕ) : ℕ := 2352220280354259466642+4786794979138807529472*n
private def b275 : Form := ⟨2352220280354259466642,4786794979138807529472⟩
private def g275_0 : Form := ⟨262794650138701508929361835826,534790096971284278756421664768⟩
private theorem g275_0_ticket (n : ℕ) : Ticket (value g275_0 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_0) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g275_1 : Form := ⟨355173369507755708330772566578,722781839814545411139402989568⟩
private theorem g275_1_ticket (n : ℕ) : Ticket (value g275_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g275_2 : Form := ⟨1995596874490764583433291993650,4061062298875689991806577016832⟩
private theorem g275_2_ticket (n : ℕ) : Ticket (value g275_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g275_3 : Form := ⟨473564492677007611107705506098,963709119752727214852537319424⟩
private theorem g275_3_ticket (n : ℕ) : Ticket (value g275_3 n) := by
  let r := Row314JointInterior.b41472_18610[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_3) (r:=r) .b41472_18610Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g275_4 : Form := ⟨1420693478031022833323117191474,2891127359258181644557611958272⟩
private theorem g275_4_ticket (n : ℕ) : Ticket (value g275_4 n) := by
  let r := Row314JointInterior.b124416_65202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_4) (r:=r) .b124416_65202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g275_5 : Form := ⟨1330397916327176388955551339058,2707374865917126661204384677888⟩
private theorem g275_5_ticket (n : ℕ) : Ticket (value g275_5 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_5) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g275_6 : Form := ⟨631419323569343481477007134514,1284945493003636286470049759232⟩
private theorem g275_6_ticket (n : ℕ) : Ticket (value g275_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g275_7 : Form := ⟨1401571467406408047624079577650,2852213850513516153367582212096⟩
private theorem g275_7_ticket (n : ℕ) : Ticket (value g275_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g275_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:32204:16. -/
theorem pay275 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer275 n)) : Q P (buyer275 n) := by
  apply transfer inv low (by constructor <;> unfold buyer275 <;> omega) (by unfold buyer275; omega)
  intro budget
  have paid0 : Q P (value g275_0 n) :=
    cheap (x:=buyer275 n) low (g275_0_ticket n)
      (by unfold buyer275 g275_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g275_0 ⟨483914205165267869920,984770902183611232881⟩ ⟨4355227846487410829273,8862938119652501095929⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g275_1 n) :=
    cheap (x:=buyer275 n) low (g275_1_ticket n)
      (by unfold buyer275 g275_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g275_1 ⟨4355227846487410829273,8862938119652501095929⟩ ⟨39197050618386697463459,79766443076872509863361⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g275_2 n) :=
    cheap (x:=buyer275 n) low (g275_2_ticket n)
      (by unfold buyer275 g275_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g275_2 ⟨1058320366696440831513341,2153693963075557766310747⟩ ⟨39197050618386697463459,79766443076872509863361⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g275_3 n) :=
    cheap (x:=buyer275 n) low (g275_3_ticket n)
      (by unfold buyer275 g275_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g275_3 ⟨1058320366696440831513341,2153693963075557766310747⟩ ⟨9524883300267967483620050,19383245667680019896796723⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g275_4 n) :=
    cheap (x:=buyer275 n) low (g275_4_ticket n)
      (by unfold buyer275 g275_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g275_4 ⟨9524883300267967483620050,19383245667680019896796723⟩ ⟨1451742615495803609758,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g275_5 n) :=
    cheap (x:=buyer275 n) low (g275_5_ticket n)
      (by unfold buyer275 g275_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g275_5 ⟨13065683539462232487824,26588814358957503287787⟩ ⟨1451742615495803609758,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g275_6 n) :=
    cheap (x:=buyer275 n) low (g275_6_ticket n)
      (by unfold buyer275 g275_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g275_6 ⟨352773455565480277171150,717897987691852588770249⟩ ⟨13065683539462232487824,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g275_7 n) :=
    cheap (x:=buyer275 n) low (g275_7_ticket n)
      (by unfold buyer275 g275_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g275_7 ⟨13065683539462232487839,26588814358957503287787⟩ ⟨352773455565480277171150,717897987691852588770249⟩
    98 98 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b275 ⟨13065683539462232487839,26588814358957503287787⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b275) ⟨483914205165267869920,984770902183611232881⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b275 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer276 (n : ℕ) : ℕ := 2484131775293295819154+4786794979138807529472*n
private def b276 : Form := ⟨2484131775293295819154,4786794979138807529472⟩
private def g276_0 : Form := ⟨2439246624105881653274776114,4700303586661678231257612288⟩
private theorem g276_0_ticket (n : ℕ) : Ticket (value g276_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g276_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g276_1 : Form := ⟨624447135771105703238394054706,1203277718185389627201948745728⟩
private theorem g276_1_ticket (n : ℕ) : Ticket (value g276_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g276_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g276_2 : Form := ⟨790315906210305655661816652082,1522898362078383746927466381312⟩
private theorem g276_2_ticket (n : ℕ) : Ticket (value g276_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g276_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g276_3 : Form := ⟨592736929657729241746421205298,1142173771558787810195599785984⟩
private theorem g276_3_ticket (n : ℕ) : Ticket (value g276_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g276_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g276_4 : Form := ⟨34691507542839205735501531186,66848762121410534844552708096⟩
private theorem g276_4_ticket (n : ℕ) : Ticket (value g276_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g276_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:34010:16. -/
theorem pay276 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer276 n)) : Q P (buyer276 n) := by
  apply transfer inv low (by constructor <;> unfold buyer276 <;> omega) (by unfold buyer276; omega)
  intro budget
  have paid0 : Q P (value g276_0 n) :=
    cheap (x:=buyer276 n) low (g276_0_ticket n)
      (by unfold buyer276 g276_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g276_0 ⟨4599467138542043656720,8862938119652501095929⟩ ⟨4599467138542043656723,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g276_1 n) :=
    cheap (x:=buyer276 n) low (g276_1_ticket n)
      (by unfold buyer276 g276_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g276_1 ⟨4599467138542043656720,8862938119652501095929⟩ ⟨56783544920272143911,109418989131512359209⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g276_2 n) :=
    cheap (x:=buyer276 n) low (g276_2_ticket n)
      (by unfold buyer276 g276_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g276_2 ⟨13798401415626130970159,26588814358957503287787⟩ ⟨56783544920272143911,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g276_3 n) :=
    cheap (x:=buyer276 n) low (g276_3_ticket n)
      (by unfold buyer276 g276_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g276_3 ⟨1117670514665716608582878,2153693963075557766310747⟩ ⟨13798401415626130970159,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g276_4 n) :=
    cheap (x:=buyer276 n) low (g276_4_ticket n)
      (by unfold buyer276 g276_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g276_4 ⟨1117670514665716608582878,2153693963075557766310747⟩ ⟨1117670514665716608583274,2153693963075557766310747⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b276 ⟨1117670514665716608583274,2153693963075557766310747⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b276) ⟨4599467138542043656723,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b276 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer277 (n : ℕ) : ℕ := 4572511323076755061138+4786794979138807529472*n
private def b277 : Form := ⟨4572511323076755061138,4786794979138807529472⟩
private def g277_0 : Form := ⟨4489891767993679260515340850,4700303586661678231257612288⟩
private theorem g277_0_ticket (n : ℕ) : Ticket (value g277_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g277_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g277_1 : Form := ⟨1454724932829952080407759626546,1522898362078383746927466381312⟩
private theorem g277_1_ticket (n : ℕ) : Ticket (value g277_1 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g277_1) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g277_2 : Form := ⟨287353073151595472673140466994,300819429546347406800487186432⟩
private theorem g277_2_ticket (n : ℕ) : Ticket (value g277_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g277_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g277_3 : Form := ⟨8523778903300500471139258162,8923232590303029767153123328⟩
private theorem g277_3_ticket (n : ℕ) : Ticket (value g277_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g277_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g277_4 : Form := ⟨1091043699622464060305878436146,1142173771558787810195599785984⟩
private theorem g277_4_ticket (n : ℕ) : Ticket (value g277_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g277_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g277_5 : Form := ⟨63856238478132327260700674098,66848762121410534844552708096⟩
private theorem g277_5_ticket (n : ℕ) : Ticket (value g277_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g277_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:62602:16. -/
theorem pay277 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer277 n)) : Q P (buyer277 n) := by
  apply transfer inv low (by constructor <;> unfold buyer277 <;> omega) (by unfold buyer277; omega)
  intro budget
  have paid0 : Q P (value g277_0 n) :=
    cheap (x:=buyer277 n) low (g277_0_ticket n)
      (by unfold buyer277 g277_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g277_0 ⟨104520784563341622893,109418989131512359209⟩ ⟨76195651946676043087700,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g277_1 n) :=
    cheap (x:=buyer277 n) low (g277_1_ticket n)
      (by unfold buyer277 g277_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g277_1 ⟨25398550648892014362560,26588814358957503287787⟩ ⟨104520784563341622893,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g277_2 n) :=
    cheap (x:=buyer277 n) low (g277_2_ticket n)
      (by unfold buyer277 g277_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g277_2 ⟨25398550648892014362560,26588814358957503287787⟩ ⟨228586955840028129263032,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g277_3 n) :=
    cheap (x:=buyer277 n) low (g277_3_ticket n)
      (by unfold buyer277 g277_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g277_3 ⟨228586955840028129263042,239299329230617529590083⟩ ⟨228586955840028129263032,239299329230617529590083⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g277_4 n) :=
    cheap (x:=buyer277 n) low (g277_4_ticket n)
      (by unfold buyer277 g277_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g277_4 ⟨8466183549630671454188,8862938119652501095929⟩ ⟨228586955840028129263042,239299329230617529590083⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g277_5 n) :=
    cheap (x:=buyer277 n) low (g277_5_ticket n)
      (by unfold buyer277 g277_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g277_5 ⟨8466183549630671454188,8862938119652501095929⟩ ⟨76195651946676043087696,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b277 ⟨76195651946676043087696,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b277) ⟨76195651946676043087700,79766443076872509863361⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b277 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer278 (n : ℕ) : ℕ := 4745617769923663231378+4786794979138807529472*n
private def b278 : Form := ⟨4745617769923663231378,4786794979138807529472⟩
private def g278_0 : Form := ⟨4659870398065520346454069810,4700303586661678231257612288⟩
private theorem g278_0_ticket (n : ℕ) : Ticket (value g278_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g278_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g278_1 : Form := ⟨106157672505930135392657475634,107078791083636357205837479936⟩
private theorem g278_1_ticket (n : ℕ) : Ticket (value g278_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g278_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g278_2 : Form := ⟨3019596017946457184502257341234,3045796724156767493854932762624⟩
private theorem g278_2_ticket (n : ℕ) : Ticket (value g278_2 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g278_2) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨106655969194004524531267,107581411437874105024512⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g278_3 : Form := ⟨3224539302367627862552004055858,3252518279165454350127313453056⟩
private theorem g278_3_ticket (n : ℕ) : Ticket (value g278_3 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_383[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g278_3) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_383 (List.getElem_mem (by decide +kernel))
    ⟨113894826478167917553654,114883079499331380707328⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g278_4 : Form := ⟨265094849312171824153835759410,267395048485642139378210832384⟩
private theorem g278_4_ticket (n : ℕ) : Ticket (value g278_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g278_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g278_5 : Form := ⟨132547424656085912076917879602,133697524242821069689105416192⟩
private theorem g278_5_ticket (n : ℕ) : Ticket (value g278_5 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g278_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:64972:16. -/
theorem pay278 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer278 n)) : Q P (buyer278 n) := by
  apply transfer inv low (by constructor <;> unfold buyer278 <;> omega) (by unfold buyer278; omega)
  intro budget
  have paid0 : Q P (value g278_0 n) :=
    cheap (x:=buyer278 n) low (g278_0_ticket n)
      (by unfold buyer278 g278_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g278_0 ⟨108477739584119276263,109418989131512359209⟩ ⟨2928898968771220459082,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g278_1 n) :=
    cheap (x:=buyer278 n) low (g278_1_ticket n)
      (by unfold buyer278 g278_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g278_1 ⟨108477739584119276263,109418989131512359209⟩ ⟨79080272156822952395135,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g278_2 n) :=
    cheap (x:=buyer278 n) low (g278_2_ticket n)
      (by unfold buyer278 g278_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g278_2 ⟨79080272156822952395135,79766443076872509863361⟩ ⟨237240816470468857185401,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g278_3 n) :=
    cheap (x:=buyer278 n) low (g278_3_ticket n)
      (by unfold buyer278 g278_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g278_3 ⟨237240816470468857185401,239299329230617529590083⟩ ⟨8786696906313661377239,8862938119652501095929⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g278_4 n) :=
    cheap (x:=buyer278 n) low (g278_4_ticket n)
      (by unfold buyer278 g278_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g278_4 ⟨8786696906313661377239,8862938119652501095929⟩ ⟨19216506134107977432017437,19383245667680019896796723⟩
    93 93 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g278_5 n) :=
    cheap (x:=buyer278 n) low (g278_5_ticket n)
      (by unfold buyer278 g278_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g278_5 ⟨8786696906313661377244,8862938119652501095929⟩ ⟨19216506134107977432017437,19383245667680019896796723⟩
    92 92 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b278 ⟨8786696906313661377244,8862938119652501095929⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b278) ⟨2928898968771220459082,2954312706550833698643⟩
    53 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b278 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer279 (n : ℕ) : ℕ := 1147194896354136684946+9573589958277615058944*n
private def b279 : Form := ⟨1147194896354136684946,9573589958277615058944⟩
private def g279_0 : Form := ⟨1126466520799983241028997682,9400607173323356462515224576⟩
private theorem g279_0_ticket (n : ℕ) : Ticket (value g279_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g279_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g279_1 : Form := ⟨288375429324795709703474776114,2406555436370779254403897491456⟩
private theorem g279_1_ticket (n : ℕ) : Ticket (value g279_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g279_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g279_2 : Form := ⟨182487576369597285046921629490,1522898362078383746927466381312⟩
private theorem g279_2_ticket (n : ℕ) : Ticket (value g279_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g279_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨1611423283767676221413,13447676429734263128064⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g279_3 : Form := ⟨307947785123695418516452921138,2569890986007272572940099518464⟩
private theorem g279_3_ticket (n : ℕ) : Ticket (value g279_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g279_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g279_4 : Form := ⟨683556573214330571149189878322,5704427701027032306735164424192⟩
private theorem g279_4_ticket (n : ℕ) : Ticket (value g279_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g279_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:15706:17. -/
theorem pay279 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer279 n)) : Q P (buyer279 n) := by
  apply transfer inv low (by constructor <;> unfold buyer279 <;> omega) (by unfold buyer279; omega)
  intro budget
  have paid0 : Q P (value g279_0 n) :=
    cheap (x:=buyer279 n) low (g279_0_ticket n)
      (by unfold buyer279 g279_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g279_0 ⟨118004234355818000819,984770902183611232881⟩ ⟨3186114327607086022042,26588814358957503287787⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g279_1 n) :=
    cheap (x:=buyer279 n) low (g279_1_ticket n)
      (by unfold buyer279 g279_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g279_1 ⟨118004234355818000819,984770902183611232881⟩ ⟨1456842399454543220,12157665459056928801⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g279_2 n) :=
    cheap (x:=buyer279 n) low (g279_2_ticket n)
      (by unfold buyer279 g279_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g279_2 ⟨1062038109202362007346,8862938119652501095929⟩ ⟨1456842399454543220,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g279_3 n) :=
    cheap (x:=buyer279 n) low (g279_3_ticket n)
      (by unfold buyer279 g279_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g279_3 ⟨20904096103430091390557318,174449211009120179071170507⟩ ⟨1062038109202362007346,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g279_4 n) :=
    cheap (x:=buyer279 n) low (g279_4_ticket n)
      (by unfold buyer279 g279_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g279_4 ⟨86025086845391322595117,717897987691852588770249⟩ ⟨20904096103430091390557318,174449211009120179071170507⟩
    99 99 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b279 ⟨86025086845391322595117,717897987691852588770249⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b279) ⟨3186114327607086022042,26588814358957503287787⟩
    54 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b279 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths34
