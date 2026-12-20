import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths5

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


abbrev buyer40 (n : ℕ) : ℕ := 101361706827784518034+149587343098087735296*n
private def b40 : Form := ⟨101361706827784518034,149587343098087735296⟩
private def g40_0 : Form := ⟨99530227684516325833347634,146884487083177444726800384⟩
private theorem g40_0_ticket (n : ℕ) : Ticket (value g40_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g40_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g40_1 : Form := ⟨27209075993254650574842089266,40154546656363633952189054976⟩
private theorem g40_1_ticket (n : ℕ) : Ticket (value g40_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g40_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g40_2 : Form := ⟨60396416680856128980096160306,89131682828547379792736944128⟩
private theorem g40_2_ticket (n : ℕ) : Ticket (value g40_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g40_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:693:10. -/
theorem pay40 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer40 n)) : Q P (buyer40 n) := by
  apply transfer inv low (by constructor <;> unfold buyer40 <;> omega) (by unfold buyer40; omega)
  intro budget
  have paid0 : Q P (value g40_0 n) :=
    cheap (x:=buyer40 n) low (g40_0_ticket n)
      (by unfold buyer40 g40_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g40_0 ⟨222429824637001882319,328256967394537077627⟩ ⟨667289473911005646971,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g40_1 n) :=
    cheap (x:=buyer40 n) low (g40_1_ticket n)
      (by unfold buyer40 g40_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g40_1 ⟨162151342160374372208674,239299329230617529590083⟩ ⟨222429824637001882319,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g40_2 n) :=
    cheap (x:=buyer40 n) low (g40_2_ticket n)
      (by unfold buyer40 g40_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g40_2 ⟨6005605265199050822726,8862938119652501095929⟩ ⟨162151342160374372208674,239299329230617529590083⟩
    93 93 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b40 ⟨6005605265199050822726,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b40) ⟨667289473911005646971,984770902183611232881⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b40 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer41 (n : ℕ) : ℕ := 103699009063692138898+149587343098087735296*n
private def b41 : Form := ⟨103699009063692138898,149587343098087735296⟩
private def g41_0 : Form := ⟨101825297795190973407203890,146884487083177444726800384⟩
private theorem g41_0_ticket (n : ℕ) : Ticket (value g41_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_1 : Form := ⟨26067276235568889192295565362,37602428693293425850060898304⟩
private theorem g41_1_ticket (n : ℕ) : Ticket (value g41_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_2 : Form := ⟨6516819058892222298076729138,9400607173323356462515224576⟩
private theorem g41_2_ticket (n : ℕ) : Ticket (value g41_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_3 : Form := ⟨27836490784760332355345043250,40154546656363633952189054976⟩
private theorem g41_3_ticket (n : ℕ) : Ticket (value g41_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g41_4 : Form := ⟨61789099225052181789357675058,89131682828547379792736944128⟩
private theorem g41_4_ticket (n : ℕ) : Ticket (value g41_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g41_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:709:10. -/
theorem pay41 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer41 n)) : Q P (buyer41 n) := by
  apply transfer inv low (by constructor <;> unfold buyer41 <;> omega) (by unfold buyer41; omega)
  intro budget
  have paid0 : Q P (value g41_0 n) :=
    cheap (x:=buyer41 n) low (g41_0_ticket n)
      (by unfold buyer41 g41_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g41_0 ⟨25284315528060169351,36472996377170786403⟩ ⟨2048029557772873717451,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g41_1 n) :=
    cheap (x:=buyer41 n) low (g41_1_ticket n)
      (by unfold buyer41 g41_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g41_1 ⟨25284315528060169351,36472996377170786403⟩ ⟨25284315528060169352,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g41_2 n) :=
    cheap (x:=buyer41 n) low (g41_2_ticket n)
      (by unfold buyer41 g41_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g41_2 ⟨75852946584180508052,109418989131512359209⟩ ⟨25284315528060169352,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g41_3 n) :=
    cheap (x:=buyer41 n) low (g41_3_ticket n)
      (by unfold buyer41 g41_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g41_3 ⟨497671182538808313325556,717897987691852588770249⟩ ⟨75852946584180508052,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g41_4 n) :=
    cheap (x:=buyer41 n) low (g41_4_ticket n)
      (by unfold buyer41 g41_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g41_4 ⟨2048029557772873717450,2954312706550833698643⟩ ⟨497671182538808313325556,717897987691852588770249⟩
    93 93 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b41 ⟨2048029557772873717450,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b41) ⟨2048029557772873717451,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b41 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer42 (n : ℕ) : ℕ := 112756055227834169746+149587343098087735296*n
private def b42 : Form := ⟨112756055227834169746,149587343098087735296⟩
private def g42_0 : Form := ⟨5314497334754651172283050802,7050455379992517346886418432⟩
private theorem g42_0_ticket (n : ℕ) : Ticket (value g42_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g42_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g42_1 : Form := ⟨560513390774904615829671730,743602715858585813929426944⟩
private theorem g42_1_ticket (n : ℕ) : Ticket (value g42_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g42_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨4949511340590800318,6566248256706183168⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g42_2 : Form := ⟨30267723101844849254793989938,40154546656363633952189054976⟩
private theorem g42_2_ticket (n : ℕ) : Ticket (value g42_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g42_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g42_3 : Form := ⟨67185744083811886425246044722,89131682828547379792736944128⟩
private theorem g42_3_ticket (n : ℕ) : Ticket (value g42_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g42_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:771:10. -/
theorem pay42 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer42 n)) : Q P (buyer42 n) := by
  apply transfer inv low (by constructor <;> unfold buyer42 <;> omega) (by unfold buyer42; omega)
  intro budget
  have paid0 : Q P (value g42_0 n) :=
    cheap (x:=buyer42 n) low (g42_0_ticket n)
      (by unfold buyer42 g42_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g42_0 ⟨82477924441752545426,109418989131512359209⟩ ⟨2226903959927318726549,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g42_1 n) :=
    cheap (x:=buyer42 n) low (g42_1_ticket n)
      (by unfold buyer42 g42_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g42_1 ⟨247433773325257636277,328256967394537077627⟩ ⟨82477924441752545426,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g42_2 n) :=
    cheap (x:=buyer42 n) low (g42_2_ticket n)
      (by unfold buyer42 g42_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g42_2 ⟨541137662262338450536259,717897987691852588770249⟩ ⟨247433773325257636277,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g42_3 n) :=
    cheap (x:=buyer42 n) low (g42_3_ticket n)
      (by unfold buyer42 g42_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g42_3 ⟨60126406918037605616779,79766443076872509863361⟩ ⟨541137662262338450536259,717897987691852588770249⟩
    93 93 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b42 ⟨60126406918037605616779,79766443076872509863361⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b42) ⟨2226903959927318726549,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b42 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer43 (n : ℕ) : ℕ := 117430659699649411474+149587343098087735296*n
private def b43 : Form := ⟨117430659699649411474,149587343098087735296⟩
private def g43_0 : Form := ⟨5534824065379417339373251378,7050455379992517346886418432⟩
private theorem g43_0_ticket (n : ℕ) : Ticket (value g43_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_1 : Form := ⟨31522552684856212815799897906,40154546656363633952189054976⟩
private theorem g43_1_ticket (n : ℕ) : Ticket (value g43_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g43_2 : Form := ⟨69971109172203992043769074226,89131682828547379792736944128⟩
private theorem g43_2_ticket (n : ℕ) : Ticket (value g43_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g43_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:803:10. -/
theorem pay43 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer43 n)) : Q P (buyer43 n) := by
  apply transfer inv low (by constructor <;> unfold buyer43 <;> omega) (by unfold buyer43; omega)
  intro budget
  have paid0 : Q P (value g43_0 n) :=
    cheap (x:=buyer43 n) low (g43_0_ticket n)
      (by unfold buyer43 g43_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g43_0 ⟨85897267852112306651,109418989131512359209⟩ ⟨20873036088063290516678,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g43_1 n) :=
    cheap (x:=buyer43 n) low (g43_1_ticket n)
      (by unfold buyer43 g43_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g43_1 ⟨187857324792569614645109,239299329230617529590083⟩ ⟨85897267852112306651,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g43_2 n) :=
    cheap (x:=buyer43 n) low (g43_2_ticket n)
      (by unfold buyer43 g43_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g43_2 ⟨187857324792569614650029,239299329230617529590083⟩ ⟨187857324792569614645109,239299329230617529590083⟩
    93 93 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b43 ⟨187857324792569614650029,239299329230617529590083⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b43) ⟨20873036088063290516678,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b43 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer44 (n : ℕ) : ℕ := 141095844838214072722+149587343098087735296*n
private def b44 : Form := ⟨141095844838214072722,149587343098087735296⟩
private def g44_0 : Form := ⟨138546419565985334588903986,146884487083177444726800384⟩
private theorem g44_0_ticket (n : ℕ) : Ticket (value g44_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_1 : Form := ⟨35467883408892245654810789938,37602428693293425850060898304⟩
private theorem g44_1_ticket (n : ℕ) : Ticket (value g44_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_2 : Form := ⟨8866970852223061413705535282,9400607173323356462515224576⟩
private theorem g44_2_ticket (n : ℕ) : Ticket (value g44_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_3 : Form := ⟨21304759189978822974364226098,22586932494204544098106343424⟩
private theorem g44_3_ticket (n : ℕ) : Ticket (value g44_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_4 : Form := ⟨79802737670007552723408163378,84605464559910208162637021184⟩
private theorem g44_4_ticket (n : ℕ) : Ticket (value g44_4 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_4) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_5 : Form := ⟨37875127448851240843392306994,40154546656363633952189054976⟩
private theorem g44_5_ticket (n : ℕ) : Ticket (value g44_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g44_6 : Form := ⟨84072019932189026737541911090,89131682828547379792736944128⟩
private theorem g44_6_ticket (n : ℕ) : Ticket (value g44_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g44_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:965:10. -/
theorem pay44 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer44 n)) : Q P (buyer44 n) := by
  apply transfer inv low (by constructor <;> unfold buyer44 <;> omega) (by unfold buyer44; omega)
  intro budget
  have paid0 : Q P (value g44_0 n) :=
    cheap (x:=buyer44 n) low (g44_0_ticket n)
      (by unfold buyer44 g44_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g44_0 ⟨34402564622352865952,36472996377170786403⟩ ⟨25079469609695239279007,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g44_1 n) :=
    cheap (x:=buyer44 n) low (g44_1_ticket n)
      (by unfold buyer44 g44_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g44_1 ⟨34402564622352865952,36472996377170786403⟩ ⟨309623081601175793576,328256967394537077627⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g44_2 n) :=
    cheap (x:=buyer44 n) low (g44_2_ticket n)
      (by unfold buyer44 g44_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g44_2 ⟨103207693867058597854,109418989131512359209⟩ ⟨309623081601175793576,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g44_3 n) :=
    cheap (x:=buyer44 n) low (g44_3_ticket n)
      (by unfold buyer44 g44_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g44_3 ⟨309623081601175793561,328256967394537077627⟩ ⟨103207693867058597854,109418989131512359209⟩
    72 72 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g44_4 n) :=
    cheap (x:=buyer44 n) low (g44_4_ticket n)
      (by unfold buyer44 g44_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g44_4 ⟨309623081601175793563,328256967394537077627⟩ ⟨309623081601175793561,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g44_5 n) :=
    cheap (x:=buyer44 n) low (g44_5_ticket n)
      (by unfold buyer44 g44_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g44_5 ⟨677145679461771460518118,717897987691852588770249⟩ ⟨309623081601175793563,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g44_6 n) :=
    cheap (x:=buyer44 n) low (g44_6_ticket n)
      (by unfold buyer44 g44_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g44_6 ⟨25079469609695239278998,26588814358957503287787⟩ ⟨677145679461771460518118,717897987691852588770249⟩
    93 93 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b44 ⟨25079469609695239278998,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b44) ⟨25079469609695239279007,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b44 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer45 (n : ℕ) : ℕ := 141680170397190977938+149587343098087735296*n
private def b45 : Form := ⟨141680170397190977938,149587343098087735296⟩
private def g45_0 : Form := ⟨139120187093653996482368050,146884487083177444726800384⟩
private theorem g45_0_ticket (n : ℕ) : Ticket (value g45_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_1 : Form := ⟨35614767895975423099537590322,37602428693293425850060898304⟩
private theorem g45_1_ticket (n : ℕ) : Ticket (value g45_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_2 : Form := ⟨9507995286681915322180378930,10038636664090908488047263744⟩
private theorem g45_2_ticket (n : ℕ) : Ticket (value g45_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_3 : Form := ⟨7512490103057315810117830450,7931762302491582015247220736⟩
private theorem g45_3_ticket (n : ℕ) : Ticket (value g45_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_4 : Form := ⟨126630285852357059911133317426,133697524242821069689105416192⟩
private theorem g45_4_ticket (n : ℕ) : Ticket (value g45_4 n) := by
  let r := Row314JointInterior.b41472_10468[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g45_5 : Form := ⟨1978598216443079061111458098,2089023816294079213892272128⟩
private theorem g45_5_ticket (n : ℕ) : Ticket (value g45_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g45_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:969:10. -/
theorem pay45 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer45 n)) : Q P (buyer45 n) := by
  apply transfer inv low (by constructor <;> unfold buyer45 <;> omega) (by unfold buyer45; omega)
  intro budget
  have paid0 : Q P (value g45_0 n) :=
    cheap (x:=buyer45 n) low (g45_0_ticket n)
      (by unfold buyer45 g45_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g45_0 ⟨310905335380060704026,328256967394537077627⟩ ⟨310905335380060704028,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g45_1 n) :=
    cheap (x:=buyer45 n) low (g45_1_ticket n)
      (by unfold buyer45 g45_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g45_1 ⟨310905335380060704026,328256967394537077627⟩ ⟨1279445824609303310,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g45_2 n) :=
    cheap (x:=buyer45 n) low (g45_2_ticket n)
      (by unfold buyer45 g45_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g45_2 ⟨226649989492064253232220,239299329230617529590083⟩ ⟨1279445824609303310,1350851717672992089⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g45_3 n) :=
    cheap (x:=buyer45 n) low (g45_3_ticket n)
      (by unfold buyer45 g45_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g45_3 ⟨2798148018420546336215,2954312706550833698643⟩ ⟨226649989492064253232220,239299329230617529590083⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g45_4 n) :=
    cheap (x:=buyer45 n) low (g45_4_ticket n)
      (by unfold buyer45 g45_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g45_4 ⟨2798148018420546336215,2954312706550833698643⟩ ⟨25183332165784917025943,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g45_5 n) :=
    cheap (x:=buyer45 n) low (g45_5_ticket n)
      (by unfold buyer45 g45_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g45_5 ⟨226649989492064253235925,239299329230617529590083⟩ ⟨25183332165784917025943,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b45 ⟨226649989492064253235925,239299329230617529590083⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b45) ⟨310905335380060704028,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b45 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer46 (n : ℕ) : ℕ := 37962383678790302098+299174686196175470592*n
private def b46 : Form := ⟨37962383678790302098,299174686196175470592⟩
private def g46_0 : Form := ⟨37276450932466510392496690,293768974166354889453600768⟩
private theorem g46_0_ticket (n : ℕ) : Ticket (value g46_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g46_1 : Form := ⟨1413743916846137283036264754,11141460353568422474092118016⟩
private theorem g46_1_ticket (n : ℕ) : Ticket (value g46_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g46_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨37451423985325953245,295147905179352825856⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g46_2 : Form := ⟨2120615875269205924555155250,16712190530352633711138177024⟩
private theorem g46_2_ticket (n : ℕ) : Ticket (value g46_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g46_3 : Form := ⟨5367808934275177496530236466,42302732279955104081318510592⟩
private theorem g46_3_ticket (n : ℕ) : Ticket (value g46_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g46_4 : Form := ⟨1060307937634602962277577522,8356095265176316855569088512⟩
private theorem g46_4_ticket (n : ℕ) : Ticket (value g46_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g46_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:259:11. -/
theorem pay46 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer46 n)) : Q P (buyer46 n) := by
  apply transfer inv low (by constructor <;> unfold buyer46 <;> omega) (by unfold buyer46; omega)
  intro budget
  have paid0 : Q P (value g46_0 n) :=
    cheap (x:=buyer46 n) low (g46_0_ticket n)
      (by unfold buyer46 g46_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g46_0 ⟨41652644813994548735,328256967394537077627⟩ ⟨374873803325950938614,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g46_1 n) :=
    cheap (x:=buyer46 n) low (g46_1_ticket n)
      (by unfold buyer46 g46_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g46_1 ⟨41652644813994548735,328256967394537077627⟩ ⟨3373864229933558447206,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g46_2 n) :=
    cheap (x:=buyer46 n) low (g46_2_ticket n)
      (by unfold buyer46 g46_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g46_2 ⟨3373864229933558447206,26588814358957503287787⟩ ⟨273283002624618234223199,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g46_3 n) :=
    cheap (x:=buyer46 n) low (g46_3_ticket n)
      (by unfold buyer46 g46_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g46_3 ⟨273283002624618234223199,2153693963075557766310747⟩ ⟨2459547023621564108008766,19383245667680019896796723⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g46_4 n) :=
    cheap (x:=buyer46 n) low (g46_4_ticket n)
      (by unfold buyer46 g46_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g46_4 ⟨30364778069402026027648,239299329230617529590083⟩ ⟨2459547023621564108008766,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b46 ⟨30364778069402026027648,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b46) ⟨374873803325950938614,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b46 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer47 (n : ℕ) : ℕ := 70684614981496994194+299174686196175470592*n
private def b47 : Form := ⟨70684614981496994194,299174686196175470592⟩
private def g47_0 : Form := ⟨19989340554790534011767267122,84605464559910208162637021184⟩
private theorem g47_0_ticket (n : ℕ) : Ticket (value g47_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g47_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:483:11. -/
theorem pay47 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer47 n)) : Q P (buyer47 n) := by
  apply transfer inv low (by constructor <;> unfold buyer47 <;> omega) (by unfold buyer47; omega)
  intro budget
  have paid0 : Q P (value g47_0 n) :=
    cheap (x:=buyer47 n) low (g47_0_ticket n)
      (by unfold buyer47 g47_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g47_0 ⟨698001755604948374402,2954312706550833698643⟩ ⟨232667251868316124801,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b47 ⟨698001755604948374402,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b47) ⟨232667251868316124801,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b47 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths5
