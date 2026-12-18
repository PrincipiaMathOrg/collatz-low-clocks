import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths8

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


abbrev buyer64 (n : ℕ) : ℕ := 9878236500462795154+18698417887260966912*n
private def b64 : Form := ⟨9878236500462795154,18698417887260966912⟩
private def g64_0 : Form := ⟨174595484410046065593324082,330490095937149250635300864⟩
private theorem g64_0_ticket (n : ℕ) : Ticket (value g64_0 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_0) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_1 : Form := ⟨209751154763362835857482034,397035922749689251724525568⟩
private theorem g64_1_ticket (n : ℕ) : Ticket (value g64_1 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_2 : Form := ⟨137951987682011705890345522,261127977036759901736534016⟩
private theorem g64_2_ticket (n : ℕ) : Ticket (value g64_2 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_2) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_3 : Form := ⟨5587055501121474129327628594,10575683069988776020329627648⟩
private theorem g64_3_ticket (n : ℕ) : Ticket (value g64_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_4 : Form := ⟨1103615901456093655179855922,2089023816294079213892272128⟩
private theorem g64_4_ticket (n : ℕ) : Ticket (value g64_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:135:8. -/
theorem pay64 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer64 n)) : Q P (buyer64 n) := by
  apply transfer inv low (by constructor <;> unfold buyer64 <;> omega) (by unfold buyer64; omega)
  intro budget
  have paid0 : Q P (value g64_0 n) :=
    cheap (x:=buyer64 n) low (g64_0_ticket n)
      (by unfold buyer64 g64_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g64_0 ⟨6422805149728322522,12157665459056928801⟩ ⟨713645016636480277,1350851717672992089⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g64_1 n) :=
    cheap (x:=buyer64 n) low (g64_1_ticket n)
      (by unfold buyer64 g64_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g64_1 ⟨173415739042664706818,328256967394537077627⟩ ⟨713645016636480277,1350851717672992089⟩
    63 63 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g64_2 n) :=
    cheap (x:=buyer64 n) low (g64_2_ticket n)
      (by unfold buyer64 g64_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g64_2 ⟨2140935049909440841,4052555153018976267⟩ ⟨173415739042664706818,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g64_3 n) :=
    cheap (x:=buyer64 n) low (g64_3_ticket n)
      (by unfold buyer64 g64_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g64_3 ⟨2140935049909440841,4052555153018976267⟩ ⟨173415739042664708084,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g64_4 n) :=
    cheap (x:=buyer64 n) low (g64_4_ticket n)
      (by unfold buyer64 g64_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g64_4 ⟨173415739042664708084,328256967394537077627⟩ ⟨1560741651383982372775,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b64 ⟨1560741651383982372775,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b64) ⟨6422805149728322522,12157665459056928801⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b64 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer65 (n : ℕ) : ℕ := 10243439974823360914+18698417887260966912*n
private def b65 : Form := ⟨10243439974823360914,18698417887260966912⟩
private def g65_0 : Form := ⟨10058353838684361821295154,18360560885397180590850048⟩
private theorem g65_0_ticket (n : ℕ) : Ticket (value g65_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_1 : Form := ⟨1144417147868087389354751794,2089023816294079213892272128⟩
private theorem g65_1_ticket (n : ℕ) : Ticket (value g65_1 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_1) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_2 : Form := ⟨4888359965600599844797417522,8923232590303029767153123328⟩
private theorem g65_2_ticket (n : ℕ) : Ticket (value g65_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_3 : Form := ⟨965601968513698734778724914,1762613844998129336721604608⟩
private theorem g65_3_ticket (n : ℕ) : Ticket (value g65_3 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_4 : Form := ⟨2288834295736174778734755634,4178047632588158427784544256⟩
private theorem g65_4_ticket (n : ℕ) : Ticket (value g65_4 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_4) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_5 : Form := ⟨1086302214577911076756427314,1982940575622895503811805184⟩
private theorem g65_5_ticket (n : ℕ) : Ticket (value g65_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_6 : Form := ⟨2749702480650337413047242546,5019318332045454244023631872⟩
private theorem g65_6_ticket (n : ℕ) : Ticket (value g65_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_7 : Form := ⟨6103558121963132744041796146,11141460353568422474092118016⟩
private theorem g65_7_ticket (n : ℕ) : Ticket (value g65_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:140:8. -/
theorem pay65 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer65 n)) : Q P (buyer65 n) := by
  apply transfer inv low (by constructor <;> unfold buyer65 <;> omega) (by unfold buyer65; omega)
  intro budget
  have paid0 : Q P (value g65_0 n) :=
    cheap (x:=buyer65 n) low (g65_0_ticket n)
      (by unfold buyer65 g65_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g65_0 ⟨6660259553225528162,12157665459056928801⟩ ⟨59942335979029753462,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g65_1 n) :=
    cheap (x:=buyer65 n) low (g65_1_ticket n)
      (by unfold buyer65 g65_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g65_1 ⟨6660259553225528162,12157665459056928801⟩ ⟨179827007937089260310,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g65_2 n) :=
    cheap (x:=buyer65 n) low (g65_2_ticket n)
      (by unfold buyer65 g65_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g65_2 ⟨2220086517741842720,4052555153018976267⟩ ⟨179827007937089260310,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g65_3 n) :=
    cheap (x:=buyer65 n) low (g65_3_ticket n)
      (by unfold buyer65 g65_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g65_3 ⟨3539534997225727910631179,6461081889226673298932241⟩ ⟨2220086517741842720,4052555153018976267⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g65_4 n) :=
    cheap (x:=buyer65 n) low (g65_4_ticket n)
      (by unfold buyer65 g65_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g65_4 ⟨6660259553225528161,12157665459056928801⟩ ⟨3539534997225727910631179,6461081889226673298932241⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g65_5 n) :=
    cheap (x:=buyer65 n) low (g65_5_ticket n)
      (by unfold buyer65 g65_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g65_5 ⟨6660259553225528161,12157665459056928801⟩ ⟨19980778659676584482,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g65_6 n) :=
    cheap (x:=buyer65 n) low (g65_6_ticket n)
      (by unfold buyer65 g65_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g65_6 ⟨4855329214301410028897,8862938119652501095929⟩ ⟨19980778659676584482,36472996377170786403⟩
    73 73 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g65_7 n) :=
    cheap (x:=buyer65 n) low (g65_7_ticket n)
      (by unfold buyer65 g65_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g65_7 ⟨539481023811267781151,984770902183611232881⟩ ⟨4855329214301410028897,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b65 ⟨539481023811267781151,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b65) ⟨59942335979029753462,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b65 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer66 (n : ℕ) : ℕ := 11339050397905058194+18698417887260966912*n
private def b66 : Form := ⟨11339050397905058194,18698417887260966912⟩
private def g66_0 : Form := ⟨11134167953063102871540274,18360560885397180590850048⟩
private theorem g66_0_ticket (n : ℕ) : Ticket (value g66_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_1 : Form := ⟨2850346995984154335165679666,4700303586661678231257612288⟩
private theorem g66_1_ticket (n : ℕ) : Ticket (value g66_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_2 : Form := ⟨6413280740964347255915880754,10575683069988776020329627648⟩
private theorem g66_2_ticket (n : ℕ) : Ticket (value g66_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_3 : Form := ⟨1266820887104068593765189682,2089023816294079213892272128⟩
private theorem g66_3_ticket (n : ℕ) : Ticket (value g66_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:155:8. -/
theorem pay66 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer66 n)) : Q P (buyer66 n) := by
  apply transfer inv low (by constructor <;> unfold buyer66 <;> omega) (by unfold buyer66; omega)
  intro budget
  have paid0 : Q P (value g66_0 n) :=
    cheap (x:=buyer66 n) low (g66_0_ticket n)
      (by unfold buyer66 g66_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g66_0 ⟨22117868291151435248,36472996377170786403⟩ ⟨66353604873454305760,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g66_1 n) :=
    cheap (x:=buyer66 n) low (g66_1_ticket n)
      (by unfold buyer66 g66_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g66_1 ⟨22117868291151435248,36472996377170786403⟩ ⟨819180307079682788,1350851717672992089⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g66_2 n) :=
    cheap (x:=buyer66 n) low (g66_2_ticket n)
      (by unfold buyer66 g66_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g66_2 ⟨819180307079682788,1350851717672992089⟩ ⟨597182443861088751817,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g66_3 n) :=
    cheap (x:=buyer66 n) low (g66_3_ticket n)
      (by unfold buyer66 g66_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g66_3 ⟨597182443861088751817,984770902183611232881⟩ ⟨597182443861088751827,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b66 ⟨597182443861088751827,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b66) ⟨66353604873454305760,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b66 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer67 (n : ℕ) : ℕ := 11485131787649284498+18698417887260966912*n
private def b67 : Form := ⟨11485131787649284498,18698417887260966912⟩
private def g67_0 : Form := ⟨481178019625824782808909874,783383931110279705209602048⟩
private theorem g67_0_ticket (n : ℕ) : Ticket (value g67_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_1 : Form := ⟨1283141385668866087152285490,2089023816294079213892272128⟩
private theorem g67_1_ticket (n : ℕ) : Ticket (value g67_1 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_1) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_2 : Form := ⟨5480918379800410415272429618,8923232590303029767153123328⟩
private theorem g67_2_ticket (n : ℕ) : Ticket (value g67_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_3 : Form := ⟨106928448805738840589586226,174085318024506601157689344⟩
private theorem g67_3_ticket (n : ℕ) : Ticket (value g67_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_4 : Form := ⟨3247951632474317282300486962,5287841534994388010164813824⟩
private theorem g67_4_ticket (n : ℕ) : Ticket (value g67_4 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_4) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_5 : Form := ⟨7136612473698451058339890,11618792435290403342647296⟩
private theorem g67_5_ticket (n : ℕ) : Ticket (value g67_5 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_6 : Form := ⟨36129100648098408482845234,58820136703657666922151936⟩
private theorem g67_6_ticket (n : ℕ) : Ticket (value g67_6 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_6) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_7 : Form := ⟨6495903264948634568574705970,10575683069988776020329627648⟩
private theorem g67_7_ticket (n : ℕ) : Ticket (value g67_7 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_7) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_8 : Form := ⟨1283141385668866087623723058,2089023816294079213892272128⟩
private theorem g67_8_ticket (n : ℕ) : Ticket (value g67_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:157:8. -/
theorem pay67 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer67 n)) : Q P (buyer67 n) := by
  apply transfer inv low (by constructor <;> unfold buyer67 <;> omega) (by unfold buyer67; omega)
  intro budget
  have paid0 : Q P (value g67_0 n) :=
    cheap (x:=buyer67 n) low (g67_0_ticket n)
      (by unfold buyer67 g67_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g67_0 ⟨22402813575348082019,36472996377170786403⟩ ⟨201625322178132738197,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g67_1 n) :=
    cheap (x:=buyer67 n) low (g67_1_ticket n)
      (by unfold buyer67 g67_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g67_1 ⟨22402813575348082019,36472996377170786403⟩ ⟨67208440726044246041,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g67_2 n) :=
    cheap (x:=buyer67 n) low (g67_2_ticket n)
      (by unfold buyer67 g67_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g67_2 ⟨7467604525116027338,12157665459056928801⟩ ⟨67208440726044246041,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g67_3 n) :=
    cheap (x:=buyer67 n) low (g67_3_ticket n)
      (by unfold buyer67 g67_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g67_3 ⟨829733836124003039,1350851717672992089⟩ ⟨7467604525116027338,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g67_4 n) :=
    cheap (x:=buyer67 n) low (g67_4_ticket n)
      (by unfold buyer67 g67_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g67_4 ⟨829733836124003039,1350851717672992089⟩ ⟨2489201508372009112,4052555153018976267⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g67_5 n) :=
    cheap (x:=buyer67 n) low (g67_5_ticket n)
      (by unfold buyer67 g67_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g67_5 ⟨2489201508372009112,4052555153018976267⟩ ⟨1814627899603194642244,2954312706550833698643⟩
    69 69 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g67_6 n) :=
    cheap (x:=buyer67 n) low (g67_6_ticket n)
      (by unfold buyer67 g67_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g67_6 ⟨1814627899603194642244,2954312706550833698643⟩ ⟨22402813575348082025,36472996377170786403⟩
    65 65 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g67_7 n) :=
    cheap (x:=buyer67 n) low (g67_7_ticket n)
      (by unfold buyer67 g67_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g67_7 ⟨22402813575348082025,36472996377170786403⟩ ⟨201625322178132738191,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g67_8 n) :=
    cheap (x:=buyer67 n) low (g67_8_ticket n)
      (by unfold buyer67 g67_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g67_8 ⟨201625322178132738191,328256967394537077627⟩ ⟨48994953289286255381294,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b67 ⟨48994953289286255381294,79766443076872509863361⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b67) ⟨201625322178132738197,328256967394537077627⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b67 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8))))))))).symm.trans hi.symm)


abbrev buyer68 (n : ℕ) : ℕ := 11777294567137737106+18698417887260966912*n
private def b68 : Form := ⟨11777294567137737106,18698417887260966912⟩
private def g68_0 : Form := ⟨7894694296790766451900468018,12534142897764475283353632768⟩
private theorem g68_0_ticket (n : ℕ) : Ticket (value g68_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_1 : Form := ⟨3947347148395383225950233906,6267071448882237641676816384⟩
private theorem g68_1_ticket (n : ℕ) : Ticket (value g68_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_2 : Form := ⟨21954468316499590847385394,34856377305871210027941888⟩
private theorem g68_2_ticket (n : ℕ) : Ticket (value g68_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_3 : Form := ⟨740127590324134354823505202,1175075896665419557814403072⟩
private theorem g68_3_ticket (n : ℕ) : Ticket (value g68_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_4 : Form := ⟨3746895926015930171280007474,5948821726868686511435415552⟩
private theorem g68_4_ticket (n : ℕ) : Ticket (value g68_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_5 : Form := ⟨6661148312917209193892356402,10575683069988776020329627648⟩
private theorem g68_5_ticket (n : ℕ) : Ticket (value g68_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_6 : Form := ⟨1315782382798461075340789810,2089023816294079213892272128⟩
private theorem g68_6_ticket (n : ℕ) : Ticket (value g68_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:161:8. -/
theorem pay68 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer68 n)) : Q P (buyer68 n) := by
  apply transfer inv low (by constructor <;> unfold buyer68 <;> omega) (by unfold buyer68; omega)
  intro budget
  have paid0 : Q P (value g68_0 n) :=
    cheap (x:=buyer68 n) low (g68_0_ticket n)
      (by unfold buyer68 g68_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g68_0 ⟨68918112431224126679,109418989131512359209⟩ ⟨50241303962362388346038,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g68_1 n) :=
    cheap (x:=buyer68 n) low (g68_1_ticket n)
      (by unfold buyer68 g68_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g68_1 ⟨50241303962362388346038,79766443076872509863361⟩ ⟨7657568047913791853,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g68_2 n) :=
    cheap (x:=buyer68 n) low (g68_2_ticket n)
      (by unfold buyer68 g68_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g68_2 ⟨7657568047913791853,12157665459056928801⟩ ⟨206754337293672380014,328256967394537077627⟩
    69 69 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g68_3 n) :=
    cheap (x:=buyer68 n) low (g68_3_ticket n)
      (by unfold buyer68 g68_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g68_3 ⟨68918112431224126672,109418989131512359209⟩ ⟨206754337293672380014,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g68_4 n) :=
    cheap (x:=buyer68 n) low (g68_4_ticket n)
      (by unfold buyer68 g68_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g68_4 ⟨68918112431224126672,109418989131512359209⟩ ⟨2552522682637930618,4052555153018976267⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g68_5 n) :=
    cheap (x:=buyer68 n) low (g68_5_ticket n)
      (by unfold buyer68 g68_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g68_5 ⟨2552522682637930618,4052555153018976267⟩ ⟨206754337293672380030,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g68_6 n) :=
    cheap (x:=buyer68 n) low (g68_6_ticket n)
      (by unfold buyer68 g68_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g68_6 ⟨206754337293672380030,328256967394537077627⟩ ⟨1860789035643051420293,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b68 ⟨1860789035643051420293,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b68) ⟨68918112431224126679,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b68 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer69 (n : ℕ) : ℕ := 12507701515858868626+18698417887260966912*n
private def b69 : Form := ⟨12507701515858868626,18698417887260966912⟩
private def g69_0 : Form := ⟨8384309253734691267656469298,12534142897764475283353632768⟩
private theorem g69_0_ticket (n : ℕ) : Ticket (value g69_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g69_1 : Form := ⟨4192154626867345633828234546,6267071448882237641676816384⟩
private theorem g69_1_ticket (n : ℕ) : Ticket (value g69_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g69_2 : Form := ⟨1397384875622448544633456690,2089023816294079213892272128⟩
private theorem g69_2_ticket (n : ℕ) : Ticket (value g69_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:171:8. -/
theorem pay69 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer69 n)) : Q P (buyer69 n) := by
  apply transfer inv low (by constructor <;> unfold buyer69 <;> omega) (by unfold buyer69; omega)
  intro budget
  have paid0 : Q P (value g69_0 n) :=
    cheap (x:=buyer69 n) low (g69_0_ticket n)
      (by unfold buyer69 g69_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g69_0 ⟨24397430564724609404,36472996377170786403⟩ ⟨53357180645052720762574,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g69_1 n) :=
    cheap (x:=buyer69 n) low (g69_1_ticket n)
      (by unfold buyer69 g69_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g69_1 ⟨53357180645052720762574,79766443076872509863361⟩ ⟨73192291694173828208,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g69_2 n) :=
    cheap (x:=buyer69 n) low (g69_2_ticket n)
      (by unfold buyer69 g69_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g69_2 ⟨73192291694173828208,109418989131512359209⟩ ⟨5928575627228080084939,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b69 ⟨5928575627228080084939,8862938119652501095929⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b69) ⟨24397430564724609404,36472996377170786403⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b69 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer70 (n : ℕ) : ℕ := 12653782905603094930+18698417887260966912*n
private def b70 : Form := ⟨12653782905603094930,18698417887260966912⟩
private def g70_0 : Form := ⟨12425144890317592131834418,18360560885397180590850048⟩
private theorem g70_0_ticket (n : ℕ) : Ticket (value g70_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_1 : Form := ⟨62902296007232810170355506,92950339482323226741178368⟩
private theorem g70_1_ticket (n : ℕ) : Ticket (value g70_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g70_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨555447260602604990,820781032088272896⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g70_2 : Form := ⟨1341915648154299950294667826,1982940575622895503811805184⟩
private theorem g70_2_ticket (n : ℕ) : Ticket (value g70_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_3 : Form := ⟨2827410748374492076066357042,4178047632588158427784544256⟩
private theorem g70_3_ticket (n : ℕ) : Ticket (value g70_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_4 : Form := ⟨1192813909470488844590494258,1762613844998129336721604608⟩
private theorem g70_4_ticket (n : ℕ) : Ticket (value g70_4 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_4) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_5 : Form := ⟨117808781182270503161941810,174085318024506601157689344⟩
private theorem g70_5_ticket (n : ℕ) : Ticket (value g70_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_6 : Form := ⟨942470249458164025033755442,1392682544196052809261514752⟩
private theorem g70_6_ticket (n : ℕ) : Ticket (value g70_6 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_6) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_7 : Form := ⟨1060279030640434528213832242,1566767862220559410419204096⟩
private theorem g70_7_ticket (n : ℕ) : Ticket (value g70_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_8 : Form := ⟨7862787000904101267255346,11618792435290403342647296⟩
private theorem g70_8_ticket (n : ℕ) : Ticket (value g70_8 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_8) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_9 : Form := ⟨39805359192077012665479730,58820136703657666922151936⟩
private theorem g70_9_ticket (n : ℕ) : Ticket (value g70_9 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_9) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_10 : Form := ⟨7156883456822933069845307698,10575683069988776020329627648⟩
private theorem g70_10_ticket (n : ℕ) : Ticket (value g70_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_11 : Form := ⟨1413705374187246038491990066,2089023816294079213892272128⟩
private theorem g70_11_ticket (n : ℕ) : Ticket (value g70_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:173:8. -/
theorem pay70 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer70 n)) : Q P (buyer70 n) := by
  apply transfer inv low (by constructor <;> unfold buyer70 <;> omega) (by unfold buyer70; omega)
  intro budget
  have paid0 : Q P (value g70_0 n) :=
    cheap (x:=buyer70 n) low (g70_0_ticket n)
      (by unfold buyer70 g70_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g70_0 ⟨8227458616307085389,12157665459056928801⟩ ⟨24682375848921256172,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g70_1 n) :=
    cheap (x:=buyer70 n) low (g70_1_ticket n)
      (by unfold buyer70 g70_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g70_1 ⟨24682375848921256166,36472996377170786403⟩ ⟨8227458616307085389,12157665459056928801⟩
    72 72 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g70_2 n) :=
    cheap (x:=buyer70 n) low (g70_2_ticket n)
      (by unfold buyer70 g70_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g70_2 ⟨74047127546763768503,109418989131512359209⟩ ⟨24682375848921256166,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g70_3 n) :=
    cheap (x:=buyer70 n) low (g70_3_ticket n)
      (by unfold buyer70 g70_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g70_3 ⟨74047127546763768503,109418989131512359209⟩ ⟨485823203834317085063518,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g70_4 n) :=
    cheap (x:=buyer70 n) low (g70_4_ticket n)
      (by unfold buyer70 g70_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g70_4 ⟨485823203834317085063518,717897987691852588770249⟩ ⟨8227458616307085388,12157665459056928801⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g70_5 n) :=
    cheap (x:=buyer70 n) low (g70_5_ticket n)
      (by unfold buyer70 g70_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g70_5 ⟨914162068478565044,1350851717672992089⟩ ⟨8227458616307085388,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g70_6 n) :=
    cheap (x:=buyer70 n) low (g70_6_ticket n)
      (by unfold buyer70 g70_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g70_6 ⟨914162068478565043,1350851717672992089⟩ ⟨914162068478565044,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g70_7 n) :=
    cheap (x:=buyer70 n) low (g70_7_ticket n)
      (by unfold buyer70 g70_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g70_7 ⟨8227458616307085386,12157665459056928801⟩ ⟨914162068478565043,1350851717672992089⟩
    84 84 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g70_8 n) :=
    cheap (x:=buyer70 n) low (g70_8_ticket n)
      (by unfold buyer70 g70_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g70_8 ⟨8227458616307085386,12157665459056928801⟩ ⟨5997817331287865245228,8862938119652501095929⟩
    69 69 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g70_9 n) :=
    cheap (x:=buyer70 n) low (g70_9_ticket n)
      (by unfold buyer70 g70_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g70_9 ⟨5997817331287865245228,8862938119652501095929⟩ ⟨24682375848921256174,36472996377170786403⟩
    65 65 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g70_10 n) :=
    cheap (x:=buyer70 n) low (g70_10_ticket n)
      (by unfold buyer70 g70_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g70_10 ⟨24682375848921256174,36472996377170786403⟩ ⟨666424147920873916628,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g70_11 n) :=
    cheap (x:=buyer70 n) low (g70_11_ticket n)
      (by unfold buyer70 g70_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g70_11 ⟨666424147920873916628,984770902183611232881⟩ ⟨17993451993863595749252,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b70 ⟨17993451993863595749252,26588814358957503287787⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b70) ⟨24682375848921256172,36472996377170786403⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b70 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer71 (n : ℕ) : ℕ := 13822434023556905362+18698417887260966912*n
private def b71 : Form := ⟨13822434023556905362,18698417887260966912⟩
private def g71_0 : Form := ⟨13572679945654915918762546,18360560885397180590850048⟩
private theorem g71_0_ticket (n : ℕ) : Ticket (value g71_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_1 : Form := ⟨3474606066087658475254581298,4700303586661678231257612288⟩
private theorem g71_1_ticket (n : ℕ) : Ticket (value g71_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_2 : Form := ⟨1029512908470417325612600114,1392682544196052809261514752⟩
private theorem g71_2_ticket (n : ℕ) : Ticket (value g71_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_3 : Form := ⟨7817863648697231571115909426,10575683069988776020329627648⟩
private theorem g71_3_ticket (n : ℕ) : Ticket (value g71_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_4 : Form := ⟨1544269362705625989360257074,2089023816294079213892272128⟩
private theorem g71_4_ticket (n : ℕ) : Ticket (value g71_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:189:8. -/
theorem pay71 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer71 n)) : Q P (buyer71 n) := by
  apply transfer inv low (by constructor <;> unfold buyer71 <;> omega) (by unfold buyer71; omega)
  intro budget
  have paid0 : Q P (value g71_0 n) :=
    cheap (x:=buyer71 n) low (g71_0_ticket n)
      (by unfold buyer71 g71_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g71_0 ⟨26961938122494430316,36472996377170786403⟩ ⟨242657443102449872900,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g71_1 n) :=
    cheap (x:=buyer71 n) low (g71_1_ticket n)
      (by unfold buyer71 g71_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g71_1 ⟨26961938122494430316,36472996377170786403⟩ ⟨2995770902499381149,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g71_2 n) :=
    cheap (x:=buyer71 n) low (g71_2_ticket n)
      (by unfold buyer71 g71_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g71_2 ⟨998590300833127049,1350851717672992089⟩ ⟨2995770902499381149,4052555153018976267⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g71_3 n) :=
    cheap (x:=buyer71 n) low (g71_3_ticket n)
      (by unfold buyer71 g71_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g71_3 ⟨998590300833127049,1350851717672992089⟩ ⟨727972329307349618684,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g71_4 n) :=
    cheap (x:=buyer71 n) low (g71_4_ticket n)
      (by unfold buyer71 g71_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g71_4 ⟨727972329307349618684,984770902183611232881⟩ ⟨176897276021685957342641,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b71 ⟨176897276021685957342641,239299329230617529590083⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b71) ⟨242657443102449872900,328256967394537077627⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b71 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths8
