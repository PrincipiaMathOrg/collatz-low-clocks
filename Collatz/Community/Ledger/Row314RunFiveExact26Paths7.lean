import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths7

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


abbrev buyer56 (n : ℕ) : ℕ := 248319584910476179858+299174686196175470592*n
private def b56 : Form := ⟨248319584910476179858,299174686196175470592⟩
private def g56_0 : Form := ⟨243832760893184792039559730,293768974166354889453600768⟩
private theorem g56_0_ticket (n : ℕ) : Ticket (value g56_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_1 : Form := ⟨9247583227948934335132285234,11141460353568422474092118016⟩
private theorem g56_1_ticket (n : ℕ) : Ticket (value g56_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g56_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨244977294814558408925,295147905179352825856⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g56_2 : Form := ⟨110970998735387212021601440306,133697524242821069689105416192⟩
private theorem g56_2_ticket (n : ℕ) : Ticket (value g56_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_3 : Form := ⟨28121251363245446846024924722,33880398741306816147159515136⟩
private theorem g56_3_ticket (n : ℕ) : Ticket (value g56_3 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g56_3) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨496639169820952359764,598349372392350941184⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g56_4 : Form := ⟨66657781009174392523965321010,80309093312727267904378109952⟩
private theorem g56_4_ticket (n : ℕ) : Ticket (value g56_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_5 : Form := ⟨147961331647182949362413900338,178263365657094759585473888256⟩
private theorem g56_5_ticket (n : ℕ) : Ticket (value g56_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1699:11. -/
theorem pay56 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer56 n)) : Q P (buyer56 n) := by
  apply transfer inv low (by constructor <;> unfold buyer56 <;> omega) (by unfold buyer56; omega)
  intro budget
  have paid0 : Q P (value g56_0 n) :=
    cheap (x:=buyer56 n) low (g56_0_ticket n)
      (by unfold buyer56 g56_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g56_0 ⟨90819441671092810480,109418989131512359209⟩ ⟨22069124326075552946747,26588814358957503287787⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g56_1 n) :=
    cheap (x:=buyer56 n) low (g56_1_ticket n)
      (by unfold buyer56 g56_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g56_1 ⟨90819441671092810480,109418989131512359209⟩ ⟨2452124925119505882937,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g56_2 n) :=
    cheap (x:=buyer56 n) low (g56_2_ticket n)
      (by unfold buyer56 g56_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g56_2 ⟨817374975039835294313,984770902183611232881⟩ ⟨2452124925119505882937,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g56_3 n) :=
    cheap (x:=buyer56 n) low (g56_3_ticket n)
      (by unfold buyer56 g56_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g56_3 ⟨272458325013278431439,328256967394537077627⟩ ⟨817374975039835294313,984770902183611232881⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g56_4 n) :=
    cheap (x:=buyer56 n) low (g56_4_ticket n)
      (by unfold buyer56 g56_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g56_4 ⟨198622118934679976518216,239299329230617529590083⟩ ⟨272458325013278431439,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g56_5 n) :=
    cheap (x:=buyer56 n) low (g56_5_ticket n)
      (by unfold buyer56 g56_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g56_5 ⟨198622118934679976520677,239299329230617529590083⟩ ⟨198622118934679976518216,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b56 ⟨198622118934679976520677,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b56) ⟨22069124326075552946747,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b56 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer57 (n : ℕ) : ℕ := 257668793854106663314+299174686196175470592*n
private def b57 : Form := ⟨257668793854106663314,299174686196175470592⟩
private def g57_0 : Form := ⟨253013041335883382334984754,293768974166354889453600768⟩
private theorem g57_0_ticket (n : ℕ) : Ticket (value g57_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_1 : Form := ⟨64771338581986145877807466546,75204857386586851700121796608⟩
private theorem g57_1_ticket (n : ℕ) : Ticket (value g57_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_2 : Form := ⟨40988112696413107938491535154,47590573814949492091483324416⟩
private theorem g57_2_ticket (n : ℕ) : Ticket (value g57_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g57_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨361938058856797288421,420239888429195722752⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g57_3 : Form := ⟨1280878521762909623073804082,1487205431717171627858853888⟩
private theorem g57_3_ticket (n : ℕ) : Ticket (value g57_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g57_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨11310564339274915262,13132496513412366336⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g57_4 : Form := ⟨69167440175197119645977136946,80309093312727267904378109952⟩
private theorem g57_4_ticket (n : ℕ) : Ticket (value g57_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_5 : Form := ⟨153532061823967160599459959346,178263365657094759585473888256⟩
private theorem g57_5_ticket (n : ℕ) : Ticket (value g57_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1763:11. -/
theorem pay57 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer57 n)) : Q P (buyer57 n) := by
  apply transfer inv low (by constructor <;> unfold buyer57 <;> omega) (by unfold buyer57; omega)
  intro budget
  have paid0 : Q P (value g57_0 n) :=
    cheap (x:=buyer57 n) low (g57_0_ticket n)
      (by unfold buyer57 g57_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g57_0 ⟨94238785081452571705,109418989131512359209⟩ ⟨2544447197199219436055,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g57_1 n) :=
    cheap (x:=buyer57 n) low (g57_1_ticket n)
      (by unfold buyer57 g57_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g57_1 ⟨94238785081452571705,109418989131512359209⟩ ⟨94238785081452571708,109418989131512359209⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g57_2 n) :=
    cheap (x:=buyer57 n) low (g57_2_ticket n)
      (by unfold buyer57 g57_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g57_2 ⟨848149065733073145344,984770902183611232881⟩ ⟨94238785081452571708,109418989131512359209⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g57_3 n) :=
    cheap (x:=buyer57 n) low (g57_3_ticket n)
      (by unfold buyer57 g57_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g57_3 ⟨2544447197199219436028,2954312706550833698643⟩ ⟨848149065733073145344,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g57_4 n) :=
    cheap (x:=buyer57 n) low (g57_4_ticket n)
      (by unfold buyer57 g57_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g57_4 ⟨206100222973136774317907,239299329230617529590083⟩ ⟨2544447197199219436028,2954312706550833698643⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g57_5 n) :=
    cheap (x:=buyer57 n) low (g57_5_ticket n)
      (by unfold buyer57 g57_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g57_5 ⟨68700074324378924773457,79766443076872509863361⟩ ⟨206100222973136774317907,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b57 ⟨68700074324378924773457,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b57) ⟨2544447197199219436055,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b57 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer58 (n : ℕ) : ℕ := 285716420684998113682+299174686196175470592*n
private def b58 : Form := ⟨285716420684998113682,299174686196175470592⟩
private def g58_0 : Form := ⟨280553882663979153221259826,293768974166354889453600768⟩
private theorem g58_0_ticket (n : ℕ) : Ticket (value g58_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_1 : Form := ⟨76696417673265301012012584754,80309093312727267904378109952⟩
private theorem g58_1_ticket (n : ℕ) : Ticket (value g58_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_2 : Form := ⟨170244252354319794310598136370,178263365657094759585473888256⟩
private theorem g58_2_ticket (n : ℕ) : Ticket (value g58_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1955:11. -/
theorem pay58 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer58 n)) : Q P (buyer58 n) := by
  apply transfer inv low (by constructor <;> unfold buyer58 <;> omega) (by unfold buyer58; omega)
  intro budget
  have paid0 : Q P (value g58_0 n) :=
    cheap (x:=buyer58 n) low (g58_0_ticket n)
      (by unfold buyer58 g58_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g58_0 ⟨104496815312531855381,109418989131512359209⟩ ⟨940471337812786698434,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g58_1 n) :=
    cheap (x:=buyer58 n) low (g58_1_ticket n)
      (by unfold buyer58 g58_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g58_1 ⟨685603605265521503150929,717897987691852588770249⟩ ⟨104496815312531855381,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g58_2 n) :=
    cheap (x:=buyer58 n) low (g58_2_ticket n)
      (by unfold buyer58 g58_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g58_2 ⟨8464242040315080285905,8862938119652501095929⟩ ⟨685603605265521503150929,717897987691852588770249⟩
    94 94 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b58 ⟨8464242040315080285905,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b58) ⟨940471337812786698434,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b58 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer59 (n : ℕ) : ℕ := 14589361319714093458+598349372392350941184*n
private def b59 : Form := ⟨14589361319714093458,598349372392350941184⟩
private def g59_0 : Form := ⟨14325749825720034653934130,587537948332709778907201536⟩
private theorem g59_0_ticket (n : ℕ) : Ticket (value g59_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_1 : Form := ⟨3667391955384328871458506802,150409714773173703400243593216⟩
private theorem g59_1_ticket (n : ℕ) : Ticket (value g59_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_2 : Form := ⟨979075464651553618468348210,40154546656363633952189054976⟩
private theorem g59_2_ticket (n : ℕ) : Ticket (value g59_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_3 : Form := ⟨773590490588881871382398770,31727049209966328060988882944⟩
private theorem g59_3_ticket (n : ℕ) : Ticket (value g59_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_4 : Form := ⟨203743997521351603995953458,8356095265176316855569088512⟩
private theorem g59_4_ticket (n : ℕ) : Ticket (value g59_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:99:12. -/
theorem pay59 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer59 n)) : Q P (buyer59 n) := by
  apply transfer inv low (by constructor <;> unfold buyer59 <;> omega) (by unfold buyer59; omega)
  intro budget
  have paid0 : Q P (value g59_0 n) :=
    cheap (x:=buyer59 n) low (g59_0_ticket n)
      (by unfold buyer59 g59_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g59_0 ⟨72034061563333527947,2954312706550833698643⟩ ⟨216102184690000583861,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g59_1 n) :=
    cheap (x:=buyer59 n) low (g59_1_ticket n)
      (by unfold buyer59 g59_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g59_1 ⟨72034061563333527947,2954312706550833698643⟩ ⟨296436467338821103,12157665459056928801⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g59_2 n) :=
    cheap (x:=buyer59 n) low (g59_2_ticket n)
      (by unfold buyer59 g59_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g59_2 ⟨52512830879670141869582,2153693963075557766310747⟩ ⟨296436467338821103,12157665459056928801⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g59_3 n) :=
    cheap (x:=buyer59 n) low (g59_3_ticket n)
      (by unfold buyer59 g59_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g59_3 ⟨216102184690000583837,8862938119652501095929⟩ ⟨52512830879670141869582,2153693963075557766310747⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g59_4 n) :=
    cheap (x:=buyer59 n) low (g59_4_ticket n)
      (by unfold buyer59 g59_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g59_4 ⟨5834758986630015764213,239299329230617529590083⟩ ⟨216102184690000583837,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b59 ⟨5834758986630015764213,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b59) ⟨216102184690000583861,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b59 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer60 (n : ℕ) : ℕ := 23938570263344576914+598349372392350941184*n
private def b60 : Form := ⟨23938570263344576914,598349372392350941184⟩
private def g60_0 : Form := ⟨23506030268418624949359154,587537948332709778907201536⟩
private theorem g60_0_ticket (n : ℕ) : Ticket (value g60_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_1 : Form := ⟨2538651268989211494648287026,63454098419932656121977765888⟩
private theorem g60_1_ticket (n : ℕ) : Ticket (value g60_1 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g60_1) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨22417097347658753347,560319851238927630336⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g60_2 : Form := ⟨118999278233869288809074482,2974410863434343255717707776⟩
private theorem g60_2_ticket (n : ℕ) : Ticket (value g60_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g60_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨1050801438171504062,26264993026824732672⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g60_3 : Form := ⟨6425961024628941595681738546,160618186625454535808756219904⟩
private theorem g60_3_ticket (n : ℕ) : Ticket (value g60_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_4 : Form := ⟨14263807404361879673308484146,356526731314189519170947776512⟩
private theorem g60_4_ticket (n : ℕ) : Ticket (value g60_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:163:12. -/
theorem pay60 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer60 n)) : Q P (buyer60 n) := by
  apply transfer inv low (by constructor <;> unfold buyer60 <;> omega) (by unfold buyer60; omega)
  intro budget
  have paid0 : Q P (value g60_0 n) :=
    cheap (x:=buyer60 n) low (g60_0_ticket n)
      (by unfold buyer60 g60_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g60_0 ⟨4377599911229270537,109418989131512359209⟩ ⟨1063756778428712740454,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g60_1 n) :=
    cheap (x:=buyer60 n) low (g60_1_ticket n)
      (by unfold buyer60 g60_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g60_1 ⟨118195197603190304483,2954312706550833698643⟩ ⟨4377599911229270537,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g60_2 n) :=
    cheap (x:=buyer60 n) low (g60_2_ticket n)
      (by unfold buyer60 g60_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g60_2 ⟨39398399201063434828,984770902183611232881⟩ ⟨118195197603190304483,2954312706550833698643⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g60_3 n) :=
    cheap (x:=buyer60 n) low (g60_3_ticket n)
      (by unfold buyer60 g60_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g60_3 ⟨9573811005858414662827,239299329230617529590083⟩ ⟨39398399201063434828,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g60_4 n) :=
    cheap (x:=buyer60 n) low (g60_4_ticket n)
      (by unfold buyer60 g60_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g60_4 ⟨9573811005858414664058,239299329230617529590083⟩ ⟨9573811005858414662827,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b60 ⟨9573811005858414664058,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b60) ⟨1063756778428712740454,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b60 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer61 (n : ℕ) : ℕ := 28905337514648271250+598349372392350941184*n
private def b61 : Form := ⟨28905337514648271250,598349372392350941184⟩
private def g61_0 : Form := ⟨28383054253602251043803698,587537948332709778907201536⟩
private theorem g61_0_ticket (n : ℕ) : Ticket (value g61_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_1 : Form := ⟨7266061888922176267265116210,150409714773173703400243593216⟩
private theorem g61_1_ticket (n : ℕ) : Ticket (value g61_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_2 : Form := ⟨1816515472230544066819116850,37602428693293425850060898304⟩
private theorem g61_2_ticket (n : ℕ) : Ticket (value g61_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_3 : Form := ⟨4364559819325414900784468530,90347729976818176392425373696⟩
private theorem g61_3_ticket (n : ℕ) : Ticket (value g61_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_4 : Form := ⟨16348639250074896601430397490,338421858239640832650548084736⟩
private theorem g61_4_ticket (n : ℕ) : Ticket (value g61_4 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_4) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_5 : Form := ⟨7759217456578515379250515762,160618186625454535808756219904⟩
private theorem g61_5_ticket (n : ℕ) : Ticket (value g61_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_6 : Form := ⟨17223257810778491892989202994,356526731314189519170947776512⟩
private theorem g61_6_ticket (n : ℕ) : Ticket (value g61_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:197:12. -/
theorem pay61 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer61 n)) : Q P (buyer61 n) := by
  apply transfer inv low (by constructor <;> unfold buyer61 <;> omega) (by unfold buyer61; omega)
  intro budget
  have paid0 : Q P (value g61_0 n) :=
    cheap (x:=buyer61 n) low (g61_0_ticket n)
      (by unfold buyer61 g61_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g61_0 ⟨15857589013818246337,328256967394537077627⟩ ⟨1284464710119277953292,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g61_1 n) :=
    cheap (x:=buyer61 n) low (g61_1_ticket n)
      (by unfold buyer61 g61_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g61_1 ⟨15857589013818246337,328256967394537077627⟩ ⟨5285863004606082113,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g61_2 n) :=
    cheap (x:=buyer61 n) low (g61_2_ticket n)
      (by unfold buyer61 g61_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g61_2 ⟨5285863004606082112,109418989131512359209⟩ ⟨5285863004606082113,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g61_3 n) :=
    cheap (x:=buyer61 n) low (g61_3_ticket n)
      (by unfold buyer61 g61_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g61_3 ⟨142718301124364217017,2954312706550833698643⟩ ⟨5285863004606082112,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g61_4 n) :=
    cheap (x:=buyer61 n) low (g61_4_ticket n)
      (by unfold buyer61 g61_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g61_4 ⟨142718301124364217023,2954312706550833698643⟩ ⟨142718301124364217017,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g61_5 n) :=
    cheap (x:=buyer61 n) low (g61_5_ticket n)
      (by unfold buyer61 g61_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g61_5 ⟨34680547173220504735108,717897987691852588770249⟩ ⟨142718301124364217023,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g61_6 n) :=
    cheap (x:=buyer61 n) low (g61_6_ticket n)
      (by unfold buyer61 g61_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g61_6 ⟨1284464710119277953290,26588814358957503287787⟩ ⟨34680547173220504735108,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b61 ⟨1284464710119277953290,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b61) ⟨1284464710119277953292,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b61 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer62 (n : ℕ) : ℕ := 33287779206975060370+598349372392350941184*n
private def b62 : Form := ⟨33287779206975060370,598349372392350941184⟩
private def g62_0 : Form := ⟨32686310711117215244784178,587537948332709778907201536⟩
private theorem g62_0_ticket (n : ℕ) : Ticket (value g62_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_1 : Form := ⟨8367695542046007102716119090,150409714773173703400243593216⟩
private theorem g62_1_ticket (n : ℕ) : Ticket (value g62_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_2 : Form := ⟨5295182335200988869879041842,95181147629898984182966648832⟩
private theorem g62_2_ticket (n : ℕ) : Ticket (value g62_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g62_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨46758142534900496357,840479776858391445504⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g62_3 : Form := ⟨165474447975030902179663666,2974410863434343255717707776⟩
private theorem g62_3_ticket (n : ℕ) : Ticket (value g62_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g62_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨1461191954215640510,26264993026824732672⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g62_4 : Form := ⟨8935620190651668717693554482,160618186625454535808756219904⟩
private theorem g62_4_ticket (n : ℕ) : Ticket (value g62_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_5 : Form := ⟨19834537581146090910354543154,356526731314189519170947776512⟩
private theorem g62_5_ticket (n : ℕ) : Ticket (value g62_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:227:12. -/
theorem pay62 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer62 n)) : Q P (buyer62 n) := by
  apply transfer inv low (by constructor <;> unfold buyer62 <;> omega) (by unfold buyer62; omega)
  intro budget
  have paid0 : Q P (value g62_0 n) :=
    cheap (x:=buyer62 n) low (g62_0_ticket n)
      (by unfold buyer62 g62_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g62_0 ⟨54785444547682360343,984770902183611232881⟩ ⟨493069000929141243109,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g62_1 n) :=
    cheap (x:=buyer62 n) low (g62_1_ticket n)
      (by unfold buyer62 g62_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g62_1 ⟨54785444547682360343,984770902183611232881⟩ ⟨6087271616409151151,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g62_2 n) :=
    cheap (x:=buyer62 n) low (g62_2_ticket n)
      (by unfold buyer62 g62_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g62_2 ⟨164356333643047081025,2954312706550833698643⟩ ⟨6087271616409151151,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g62_3 n) :=
    cheap (x:=buyer62 n) low (g62_3_ticket n)
      (by unfold buyer62 g62_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g62_3 ⟨1479207002787423729206,26588814358957503287787⟩ ⟨164356333643047081025,2954312706550833698643⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g62_4 n) :=
    cheap (x:=buyer62 n) low (g62_4_ticket n)
      (by unfold buyer62 g62_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g62_4 ⟨13312863025086813562673,239299329230617529590083⟩ ⟨1479207002787423729206,26588814358957503287787⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g62_5 n) :=
    cheap (x:=buyer62 n) low (g62_5_ticket n)
      (by unfold buyer62 g62_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g62_5 ⟨1479207002787423729323,26588814358957503287787⟩ ⟨13312863025086813562673,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b62 ⟨1479207002787423729323,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b62) ⟨493069000929141243109,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b62 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer63 (n : ℕ) : ℕ := 61335406037866510738+598349372392350941184*n
private def b63 : Form := ⟨61335406037866510738,598349372392350941184⟩
private def g63_0 : Form := ⟨17345419787293340006684860210,169210929119820416325274042368⟩
private theorem g63_0_ticket (n : ℕ) : Ticket (value g63_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_1 : Form := ⟨18273364055749362311577036082,178263365657094759585473888256⟩
private theorem g63_1_ticket (n : ℕ) : Ticket (value g63_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_2 : Form := ⟨192944504164685743148347954,1882244374517045341508861952⟩
private theorem g63_2_ticket (n : ℕ) : Ticket (value g63_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_3 : Form := ⟨38112494649814467782389810,371801357929292906964713472⟩
private theorem g63_3_ticket (n : ℕ) : Ticket (value g63_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_4 : Form := ⟨16464597688719850083729002290,160618186625454535808756219904⟩
private theorem g63_4_ticket (n : ℕ) : Ticket (value g63_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_5 : Form := ⟨36546728111498724621492720178,356526731314189519170947776512⟩
private theorem g63_5_ticket (n : ℕ) : Ticket (value g63_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:419:12. -/
theorem pay63 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer63 n)) : Q P (buyer63 n) := by
  apply transfer inv low (by constructor <;> unfold buyer63 <;> omega) (by unfold buyer63; omega)
  intro budget
  have paid0 : Q P (value g63_0 n) :=
    cheap (x:=buyer63 n) low (g63_0_ticket n)
      (by unfold buyer63 g63_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g63_0 ⟨100946580587539136887,984770902183611232881⟩ ⟨302839741762617410660,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g63_1 n) :=
    cheap (x:=buyer63 n) low (g63_1_ticket n)
      (by unfold buyer63 g63_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g63_1 ⟨2725557675863556695948,26588814358957503287787⟩ ⟨100946580587539136887,984770902183611232881⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g63_2 n) :=
    cheap (x:=buyer63 n) low (g63_2_ticket n)
      (by unfold buyer63 g63_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g63_2 ⟨8176673027590670086540,79766443076872509863361⟩ ⟨2725557675863556695948,26588814358957503287787⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g63_3 n) :=
    cheap (x:=buyer63 n) low (g63_3_ticket n)
      (by unfold buyer63 g63_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g63_3 ⟨11216286731948792987,109418989131512359209⟩ ⟨8176673027590670086540,79766443076872509863361⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g63_4 n) :=
    cheap (x:=buyer63 n) low (g63_4_ticket n)
      (by unfold buyer63 g63_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g63_4 ⟨24530019082772010262207,239299329230617529590083⟩ ⟨11216286731948792987,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g63_5 n) :=
    cheap (x:=buyer63 n) low (g63_5_ticket n)
      (by unfold buyer63 g63_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g63_5 ⟨8176673027590670087813,79766443076872509863361⟩ ⟨24530019082772010262207,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b63 ⟨8176673027590670087813,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b63) ⟨302839741762617410660,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b63 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths7
