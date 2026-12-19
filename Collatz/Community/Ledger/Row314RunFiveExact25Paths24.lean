import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths24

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


abbrev buyer192 (n : ℕ) : ℕ := 136457760713834887570+149587343098087735296*n
private def b192 : Form := ⟨136457760713834887570,149587343098087735296⟩
private def g192_0 : Form := ⟨133992139815115330809532978,146884487083177444726800384⟩
private theorem g192_0_ticket (n : ℕ) : Ticket (value g192_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_1 : Form := ⟨34301987792669524687291811890,37602428693293425850060898304⟩
private theorem g192_1_ticket (n : ℕ) : Ticket (value g192_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_2 : Form := ⟨77179472533506430546131923506,84605464559910208162637021184⟩
private theorem g192_2_ticket (n : ℕ) : Ticket (value g192_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_3 : Form := ⟨15453323953013174158189280818,16940199370653408073579757568⟩
private theorem g192_3_ticket (n : ℕ) : Ticket (value g192_3 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g192_3) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨272915521427669775188,299174686196175470592⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g192_4 : Form := ⟨77179472533506430546490462770,84605464559910208162637021184⟩
private theorem g192_4_ticket (n : ℕ) : Ticket (value g192_4 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_4) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_5 : Form := ⟨36630101221957153560206757682,40154546656363633952189054976⟩
private theorem g192_5_ticket (n : ℕ) : Ticket (value g192_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g192_6 : Form := ⟨81308415508549984444163592754,89131682828547379792736944128⟩
private theorem g192_6_ticket (n : ℕ) : Ticket (value g192_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g192_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1868:11. -/
theorem pay192 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer192 n)) : Q P (buyer192 n) := by
  apply transfer inv low (by constructor <;> unfold buyer192 <;> omega) (by unfold buyer192; omega)
  intro budget
  have paid0 : Q P (value g192_0 n) :=
    cheap (x:=buyer192 n) low (g192_0_ticket n)
      (by unfold buyer192 g192_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g192_0 ⟨33271688025697424089,36472996377170786403⟩ ⟨898335576693830450389,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g192_1 n) :=
    cheap (x:=buyer192 n) low (g192_1_ticket n)
      (by unfold buyer192 g192_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g192_1 ⟨33271688025697424089,36472996377170786403⟩ ⟨11090562675232474700,12157665459056928801⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g192_2 n) :=
    cheap (x:=buyer192 n) low (g192_2_ticket n)
      (by unfold buyer192 g192_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g192_2 ⟨99815064077092272263,109418989131512359209⟩ ⟨11090562675232474700,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g192_3 n) :=
    cheap (x:=buyer192 n) low (g192_3_ticket n)
      (by unfold buyer192 g192_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g192_3 ⟨99815064077092272263,109418989131512359209⟩ ⟨8085020190244474053293,8862938119652501095929⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g192_4 n) :=
    cheap (x:=buyer192 n) low (g192_4_ticket n)
      (by unfold buyer192 g192_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g192_4 ⟨898335576693830450371,984770902183611232881⟩ ⟨8085020190244474053293,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g192_5 n) :=
    cheap (x:=buyer192 n) low (g192_5_ticket n)
      (by unfold buyer192 g192_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g192_5 ⟨654886635409802398317482,717897987691852588770249⟩ ⟨898335576693830450371,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g192_6 n) :=
    cheap (x:=buyer192 n) low (g192_6_ticket n)
      (by unfold buyer192 g192_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g192_6 ⟨8085020190244474053485,8862938119652501095929⟩ ⟨654886635409802398317482,717897987691852588770249⟩
    93 93 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b192 ⟨8085020190244474053485,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b192) ⟨898335576693830450389,984770902183611232881⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b192 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer193 (n : ℕ) : ℕ := 14918044446638602642+299174686196175470592*n
private def b193 : Form := ⟨14918044446638602642,299174686196175470592⟩
private def g193_0 : Form := ⟨4218766289289693208014004018,84605464559910208162637021184⟩
private theorem g193_0_ticket (n : ℕ) : Ticket (value g193_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g193_1 : Form := ⟨8437532578579386416057098546,169210929119820416325274042368⟩
private theorem g193_1_ticket (n : ℕ) : Ticket (value g193_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g193_2 : Form := ⟨1666673101941607193299257394,33424381060705267422276354048⟩
private theorem g193_2_ticket (n : ℕ) : Ticket (value g193_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g193_3 : Form := ⟨15000057917474464739516781106,300819429546347406800487186432⟩
private theorem g193_3_ticket (n : ℕ) : Ticket (value g193_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g193_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:204:12. -/
theorem pay193 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer193 n)) : Q P (buyer193 n) := by
  apply transfer inv low (by constructor <;> unfold buyer193 <;> omega) (by unfold buyer193; omega)
  intro budget
  have paid0 : Q P (value g193_0 n) :=
    cheap (x:=buyer193 n) low (g193_0_ticket n)
      (by unfold buyer193 g193_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g193_0 ⟨16368203111607720614,328256967394537077627⟩ ⟨1818689234623080068,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g193_1 n) :=
    cheap (x:=buyer193 n) low (g193_1_ticket n)
      (by unfold buyer193 g193_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g193_1 ⟨16368203111607720614,328256967394537077627⟩ ⟨441941484013408456517,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g193_2 n) :=
    cheap (x:=buyer193 n) low (g193_2_ticket n)
      (by unfold buyer193 g193_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g193_2 ⟨441941484013408456517,8862938119652501095929⟩ ⟨147313828004469485507,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g193_3 n) :=
    cheap (x:=buyer193 n) low (g193_3_ticket n)
      (by unfold buyer193 g193_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g193_3 ⟨1325824452040225369565,26588814358957503287787⟩ ⟨147313828004469485507,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b193 ⟨1325824452040225369565,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b193) ⟨1818689234623080068,36472996377170786403⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b193 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer194 (n : ℕ) : ℕ := 15356288615871281554+299174686196175470592*n
private def b194 : Form := ⟨15356288615871281554,299174686196175470592⟩
private def g194_0 : Form := ⟨15078819705785153389105714,293768974166354889453600768⟩
private theorem g194_0_ticket (n : ℕ) : Ticket (value g194_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_1 : Form := ⟨3860177844680999267662432306,75204857386586851700121796608⟩
private theorem g194_1_ticket (n : ℕ) : Ticket (value g194_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_2 : Form := ⟨610692198084298712066180914,11897643453737373022870831104⟩
private theorem g194_2_ticket (n : ℕ) : Ticket (value g194_2 n) := by
  let r := Row314JointInterior.b41472_19684[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_2) (r:=r) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_3 : Form := ⟨3431269195271999347908704050,66848762121410534844552708096⟩
private theorem g194_3_ticket (n : ℕ) : Ticket (value g194_3 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_3) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_4 : Form := ⟨4122172337069016307897454386,80309093312727267904378109952⟩
private theorem g194_4_ticket (n : ℕ) : Ticket (value g194_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g194_5 : Form := ⟨9150051187391998264301359666,178263365657094759585473888256⟩
private theorem g194_5_ticket (n : ℕ) : Ticket (value g194_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g194_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:210:12. -/
theorem pay194 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer194 n)) : Q P (buyer194 n) := by
  apply transfer inv low (by constructor <;> unfold buyer194 <;> omega) (by unfold buyer194; omega)
  intro budget
  have paid0 : Q P (value g194_0 n) :=
    cheap (x:=buyer194 n) low (g194_0_ticket n)
      (by unfold buyer194 g194_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g194_0 ⟨16849048278689562032,328256967394537077627⟩ ⟨151641434508206058310,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g194_1 n) :=
    cheap (x:=buyer194 n) low (g194_1_ticket n)
      (by unfold buyer194 g194_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g194_1 ⟨16849048278689562032,328256967394537077627⟩ ⟨624038825136650446,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g194_2 n) :=
    cheap (x:=buyer194 n) low (g194_2_ticket n)
      (by unfold buyer194 g194_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g194_2 ⟨624038825136650446,12157665459056928801⟩ ⟨4094318731721563572074,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g194_3 n) :=
    cheap (x:=buyer194 n) low (g194_3_ticket n)
      (by unfold buyer194 g194_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g194_3 ⟨1872116475409951337,36472996377170786403⟩ ⟨4094318731721563572074,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g194_4 n) :=
    cheap (x:=buyer194 n) low (g194_4_ticket n)
      (by unfold buyer194 g194_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g194_4 ⟨4094318731721563573490,79766443076872509863361⟩ ⟨1872116475409951337,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g194_5 n) :=
    cheap (x:=buyer194 n) low (g194_5_ticket n)
      (by unfold buyer194 g194_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g194_5 ⟨1364772910573854524771,26588814358957503287787⟩ ⟨4094318731721563573490,79766443076872509863361⟩
    94 94 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b194 ⟨1364772910573854524771,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b194) ⟨151641434508206058310,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b194 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer195 (n : ℕ) : ℕ := 43842159615995410834+299174686196175470592*n
private def b195 : Form := ⟨43842159615995410834,299174686196175470592⟩
private def g195_0 : Form := ⟨43049986679632420695478834,293768974166354889453600768⟩
private theorem g195_0_ticket (n : ℕ) : Ticket (value g195_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_1 : Form := ⟨408177651480959248061681458,2785365088392105618523029504⟩
private theorem g195_1_ticket (n : ℕ) : Ticket (value g195_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_2 : Form := ⟨2449065908885755488458139442,16712190530352633711138177024⟩
private theorem g195_2_ticket (n : ℕ) : Ticket (value g195_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_3 : Form := ⟨6199198081867068580159665202,42302732279955104081318510592⟩
private theorem g195_3_ticket (n : ℕ) : Ticket (value g195_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g195_4 : Form := ⟨1224532954442877744229069618,8356095265176316855569088512⟩
private theorem g195_4_ticket (n : ℕ) : Ticket (value g195_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g195_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:600:12. -/
theorem pay195 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer195 n)) : Q P (buyer195 n) := by
  apply transfer inv low (by constructor <;> unfold buyer195 <;> omega) (by unfold buyer195; omega)
  intro budget
  have paid0 : Q P (value g195_0 n) :=
    cheap (x:=buyer195 n) low (g195_0_ticket n)
      (by unfold buyer195 g195_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g195_0 ⟨1781629042185527944,12157665459056928801⟩ ⟨144311952417027763454,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g195_1 n) :=
    cheap (x:=buyer195 n) low (g195_1_ticket n)
      (by unfold buyer195 g195_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g195_1 ⟨1781629042185527944,12157665459056928801⟩ ⟨48103984139009254481,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g195_2 n) :=
    cheap (x:=buyer195 n) low (g195_2_ticket n)
      (by unfold buyer195 g195_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g195_2 ⟨48103984139009254481,328256967394537077627⟩ ⟨8521476478273072403390672,58149737003040059690390169⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g195_3 n) :=
    cheap (x:=buyer195 n) low (g195_3_ticket n)
      (by unfold buyer195 g195_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g195_3 ⟨8521476478273072403390672,58149737003040059690390169⟩ ⟨315610239936039718644100,2153693963075557766310747⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g195_4 n) :=
    cheap (x:=buyer195 n) low (g195_4_ticket n)
      (by unfold buyer195 g195_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g195_4 ⟨1298807571753249871070,8862938119652501095929⟩ ⟨315610239936039718644100,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b195 ⟨1298807571753249871070,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b195) ⟨144311952417027763454,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b195 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer196 (n : ℕ) : ℕ := 61664089164791019922+299174686196175470592*n
private def b196 : Form := ⟨61664089164791019922,299174686196175470592⟩
private def g196_0 : Form := ⟨60549896273526608446132786,293768974166354889453600768⟩
private theorem g196_0_ticket (n : ℕ) : Ticket (value g196_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_1 : Form := ⟨15500773446022811762261362738,75204857386586851700121796608⟩
private theorem g196_1_ticket (n : ℕ) : Ticket (value g196_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_2 : Form := ⟨4138206973443834146078925106,20077273328181816976094527488⟩
private theorem g196_2_ticket (n : ℕ) : Ticket (value g196_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_3 : Form := ⟨3269694398770436856161126194,15863524604983164030494441472⟩
private theorem g196_3_ticket (n : ℕ) : Ticket (value g196_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g196_4 : Form := ⟨8719185063387831616531182898,42302732279955104081318510592⟩
private theorem g196_4_ticket (n : ℕ) : Ticket (value g196_4 n) := by
  let donor := Row314JointCheap.book729_13[8]'(by decide +kernel)
  let origin := Row314FootRank.b243_65[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g196_4) (g:=donor) (e:=origin)
    .of729_13 (List.getElem_mem (by decide +kernel))
    .of243_65 (List.getElem_mem (by decide +kernel))
    ⟨15208528312658392119,73786976294838206464⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g196_5 : Form := ⟨861154080334600653485001010,4178047632588158427784544256⟩
private theorem g196_5_ticket (n : ℕ) : Ticket (value g196_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g196_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:844:12. -/
theorem pay196 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer196 n)) : Q P (buyer196 n) := by
  apply transfer inv low (by constructor <;> unfold buyer196 <;> omega) (by unfold buyer196; omega)
  intro budget
  have paid0 : Q P (value g196_0 n) :=
    cheap (x:=buyer196 n) low (g196_0_ticket n)
      (by unfold buyer196 g196_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g196_0 ⟨67658354267004138995,328256967394537077627⟩ ⟨608925188403037250923,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g196_1 n) :=
    cheap (x:=buyer196 n) low (g196_1_ticket n)
      (by unfold buyer196 g196_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g196_1 ⟨67658354267004138995,328256967394537077627⟩ ⟨2505864972852005150,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g196_2 n) :=
    cheap (x:=buyer196 n) low (g196_2_ticket n)
      (by unfold buyer196 g196_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g196_2 ⟨1826775565209111752693,8862938119652501095929⟩ ⟨2505864972852005150,12157665459056928801⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g196_3 n) :=
    cheap (x:=buyer196 n) low (g196_3_ticket n)
      (by unfold buyer196 g196_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g196_3 ⟨67658354267004138991,328256967394537077627⟩ ⟨1826775565209111752693,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g196_4 n) :=
    cheap (x:=buyer196 n) low (g196_4_ticket n)
      (by unfold buyer196 g196_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g196_4 ⟨1826775565209111752714,8862938119652501095929⟩ ⟨67658354267004138991,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g196_5 n) :=
    cheap (x:=buyer196 n) low (g196_5_ticket n)
      (by unfold buyer196 g196_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g196_5 ⟨5480326695627335258281,26588814358957503287787⟩ ⟨1826775565209111752714,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b196 ⟨5480326695627335258281,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b196) ⟨608925188403037250923,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b196 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer197 (n : ℕ) : ℕ := 62102333334023698834+299174686196175470592*n
private def b197 : Form := ⟨62102333334023698834,299174686196175470592⟩
private def g197_0 : Form := ⟨60980221919278104866230834,293768974166354889453600768⟩
private theorem g197_0_ticket (n : ℕ) : Ticket (value g197_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_1 : Form := ⟨15610936811335194845806463026,75204857386586851700121796608⟩
private theorem g197_1_ticket (n : ℕ) : Ticket (value g197_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_2 : Form := ⟨4167617041795662979540001074,20077273328181816976094527488⟩
private theorem g197_2_ticket (n : ℕ) : Ticket (value g197_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_3 : Form := ⟨3292931983641017662846420786,15863524604983164030494441472⟩
private theorem g197_3_ticket (n : ℕ) : Ticket (value g197_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_4 : Form := ⟨13876388276742395418293452594,66848762121410534844552708096⟩
private theorem g197_4_ticket (n : ℕ) : Ticket (value g197_4 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_4) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_5 : Form := ⟨5854101304250698067092550194,28201821519970069387545673728⟩
private theorem g197_5_ticket (n : ℕ) : Ticket (value g197_5 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_5) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_6 : Form := ⟨29636387852769158964636158002,142771721444848476274449973248⟩
private theorem g197_6_ticket (n : ℕ) : Ticket (value g197_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_7 : Form := ⟨694602840299277163231482418,3346212221363636162682421248⟩
private theorem g197_7_ticket (n : ℕ) : Ticket (value g197_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_8 : Form := ⟨3469097069185598854616475442,16712190530352633711138177024⟩
private theorem g197_8_ticket (n : ℕ) : Ticket (value g197_8 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_8) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_9 : Form := ⟨8781151956376047100747953202,42302732279955104081318510592⟩
private theorem g197_9_ticket (n : ℕ) : Ticket (value g197_9 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_9) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g197_10 : Form := ⟨1734548534592799427308237618,8356095265176316855569088512⟩
private theorem g197_10_ticket (n : ℕ) : Ticket (value g197_10 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g197_10) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:850:12. -/
theorem pay197 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer197 n)) : Q P (buyer197 n) := by
  apply transfer inv low (by constructor <;> unfold buyer197 <;> omega) (by unfold buyer197; omega)
  intro budget
  have paid0 : Q P (value g197_0 n) :=
    cheap (x:=buyer197 n) low (g197_0_ticket n)
      (by unfold buyer197 g197_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g197_0 ⟨22713066478028660138,109418989131512359209⟩ ⟨1839758384720321471168,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g197_1 n) :=
    cheap (x:=buyer197 n) low (g197_1_ticket n)
      (by unfold buyer197 g197_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g197_1 ⟨22713066478028660138,109418989131512359209⟩ ⟨280408228123810619,1350851717672992089⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g197_2 n) :=
    cheap (x:=buyer197 n) low (g197_2_ticket n)
      (by unfold buyer197 g197_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g197_2 ⟨49673476387448679719537,239299329230617529590083⟩ ⟨280408228123810619,1350851717672992089⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g197_3 n) :=
    cheap (x:=buyer197 n) low (g197_3_ticket n)
      (by unfold buyer197 g197_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g197_3 ⟨68139199434085980416,328256967394537077627⟩ ⟨49673476387448679719537,239299329230617529590083⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g197_4 n) :=
    cheap (x:=buyer197 n) low (g197_4_ticket n)
      (by unfold buyer197 g197_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g197_4 ⟨68139199434085980416,328256967394537077627⟩ ⟨1341183862461114352383661,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g197_5 n) :=
    cheap (x:=buyer197 n) low (g197_5_ticket n)
      (by unfold buyer197 g197_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g197_5 ⟨1341183862461114352383661,6461081889226673298932241⟩ ⟨613252794906773823685,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g197_6 n) :=
    cheap (x:=buyer197 n) low (g197_6_ticket n)
      (by unfold buyer197 g197_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g197_6 ⟨613252794906773823685,2954312706550833698643⟩ ⟨68139199434085980409,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g197_7 n) :=
    cheap (x:=buyer197 n) low (g197_7_ticket n)
      (by unfold buyer197 g197_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g197_7 ⟨68139199434085980410,328256967394537077627⟩ ⟨68139199434085980409,328256967394537077627⟩
    74 74 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g197_8 n) :=
    cheap (x:=buyer197 n) low (g197_8_ticket n)
      (by unfold buyer197 g197_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g197_8 ⟨68139199434085980410,328256967394537077627⟩ ⟨149020429162346039155592,717897987691852588770249⟩
    89 89 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g197_9 n) :=
    cheap (x:=buyer197 n) low (g197_9_ticket n)
      (by unfold buyer197 g197_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g197_9 ⟨149020429162346039155592,717897987691852588770249⟩ ⟨1341183862461114352400330,6461081889226673298932241⟩
    84 84 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g197_10 n) :=
    cheap (x:=buyer197 n) low (g197_10_ticket n)
      (by unfold buyer197 g197_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g197_10 ⟨16557825462482893240460,79766443076872509863361⟩ ⟨1341183862461114352400330,6461081889226673298932241⟩
    88 88 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b197 ⟨16557825462482893240460,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b197) ⟨1839758384720321471168,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b197 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer198 (n : ℕ) : ℕ := 100083494667522537874+299174686196175470592*n
private def b198 : Form := ⟨100083494667522537874,299174686196175470592⟩
private def g198_0 : Form := ⟨28303232030709444848061554482,84605464559910208162637021184⟩
private theorem g198_0_ticket (n : ℕ) : Ticket (value g198_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g198_1 : Form := ⟨63682272069096250908130509874,190362295259797968365933297664⟩
private theorem g198_1_ticket (n : ℕ) : Ticket (value g198_1 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_1) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g198_2 : Form := ⟨100633713886966915015241404978,300819429546347406800487186432⟩
private theorem g198_2_ticket (n : ℕ) : Ticket (value g198_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g198_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1370:12. -/
theorem pay198 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer198 n)) : Q P (buyer198 n) := by
  apply transfer inv low (by constructor <;> unfold buyer198 <;> omega) (by unfold buyer198; omega)
  intro budget
  have paid0 : Q P (value g198_0 n) :=
    cheap (x:=buyer198 n) low (g198_0_ticket n)
      (by unfold buyer198 g198_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g198_0 ⟨36604149082615190116,109418989131512359209⟩ ⟨329437341743536711040,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g198_1 n) :=
    cheap (x:=buyer198 n) low (g198_1_ticket n)
      (by unfold buyer198 g198_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g198_1 ⟨36604149082615190116,109418989131512359209⟩ ⟨988312025230610133116,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g198_2 n) :=
    cheap (x:=buyer198 n) low (g198_2_ticket n)
      (by unfold buyer198 g198_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g198_2 ⟨8894808227075491198069,26588814358957503287787⟩ ⟨988312025230610133116,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b198 ⟨8894808227075491198069,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b198) ⟨329437341743536711040,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b198 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer199 (n : ℕ) : ℕ := 108848378052176116114+299174686196175470592*n
private def b199 : Form := ⟨108848378052176116114,299174686196175470592⟩
private def g199_0 : Form := ⟨106881624132771056343355954,293768974166354889453600768⟩
private theorem g199_0_ticket (n : ℕ) : Ticket (value g199_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_1 : Form := ⟨27361695777989390423950493746,75204857386586851700121796608⟩
private theorem g199_1_ticket (n : ℕ) : Ticket (value g199_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_2 : Form := ⟨4328705777377227781713315634,11897643453737373022870831104⟩
private theorem g199_2_ticket (n : ℕ) : Ticket (value g199_2 n) := by
  let r := Row314JointInterior.b41472_19684[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_2) (r:=r) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_3 : Form := ⟨24321507358212791486831425330,66848762121410534844552708096⟩
private theorem g199_3_ticket (n : ℕ) : Ticket (value g199_3 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_3) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_4 : Form := ⟨6080376839553197871981815602,16712190530352633711138177024⟩
private theorem g199_4_ticket (n : ℕ) : Ticket (value g199_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_5 : Form := ⟨15390953875119032113453970482,42302732279955104081318510592⟩
private theorem g199_5_ticket (n : ℕ) : Ticket (value g199_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g199_6 : Form := ⟨3040188419776598935990907698,8356095265176316855569088512⟩
private theorem g199_6_ticket (n : ℕ) : Ticket (value g199_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g199_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1490:12. -/
theorem pay199 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer199 n)) : Q P (buyer199 n) := by
  apply transfer inv low (by constructor <;> unfold buyer199 <;> omega) (by unfold buyer199; omega)
  intro budget
  have paid0 : Q P (value g199_0 n) :=
    cheap (x:=buyer199 n) low (g199_0_ticket n)
      (by unfold buyer199 g199_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g199_0 ⟨119429350589482398791,328256967394537077627⟩ ⟨119429350589482398793,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g199_1 n) :=
    cheap (x:=buyer199 n) low (g199_1_ticket n)
      (by unfold buyer199 g199_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g199_1 ⟨119429350589482398791,328256967394537077627⟩ ⟨13269927843275822090,36472996377170786403⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g199_2 n) :=
    cheap (x:=buyer199 n) low (g199_2_ticket n)
      (by unfold buyer199 g199_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g199_2 ⟨13269927843275822090,36472996377170786403⟩ ⟨1074864155305341589051,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g199_3 n) :=
    cheap (x:=buyer199 n) low (g199_3_ticket n)
      (by unfold buyer199 g199_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g199_3 ⟨39809783529827466263,109418989131512359209⟩ ⟨1074864155305341589051,2954312706550833698643⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g199_4 n) :=
    cheap (x:=buyer199 n) low (g199_4_ticket n)
      (by unfold buyer199 g199_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g199_4 ⟨39809783529827466263,109418989131512359209⟩ ⟨2350727907652782055358491,6461081889226673298932241⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g199_5 n) :=
    cheap (x:=buyer199 n) low (g199_5_ticket n)
      (by unfold buyer199 g199_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g199_5 ⟨2350727907652782055358491,6461081889226673298932241⟩ ⟨261191989739198006150944,717897987691852588770249⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g199_6 n) :=
    cheap (x:=buyer199 n) low (g199_6_ticket n)
      (by unfold buyer199 g199_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g199_6 ⟨29021332193244222906611,79766443076872509863361⟩ ⟨261191989739198006150944,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b199 ⟨29021332193244222906611,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b199) ⟨119429350589482398793,328256967394537077627⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b199 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths24
