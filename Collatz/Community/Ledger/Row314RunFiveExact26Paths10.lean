import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths10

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


abbrev buyer80 (n : ℕ) : ℕ := 397906928008563915154+598349372392350941184*n
private def b80 : Form := ⟨397906928008563915154,598349372392350941184⟩
private def g80_0 : Form := ⟨390717247976362236766360114,587537948332709778907201536⟩
private theorem g80_0_ticket (n : ℕ) : Ticket (value g80_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_1 : Form := ⟨100023615481948732612239558706,150409714773173703400243593216⟩
private theorem g80_1_ticket (n : ℕ) : Ticket (value g80_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_2 : Form := ⟨126592388344341364713089868082,190362295259797968365933297664⟩
private theorem g80_2_ticket (n : ℕ) : Ticket (value g80_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_3 : Form := ⟨63296194172170682356550848306,95181147629898984182966648832⟩
private theorem g80_3_ticket (n : ℕ) : Ticket (value g80_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_4 : Form := ⟨142416436887384035302247106610,214157582167272714411674959872⟩
private theorem g80_4_ticket (n : ℕ) : Ticket (value g80_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_5 : Form := ⟨94944291258256023534876117298,142771721444848476274449973248⟩
private theorem g80_5_ticket (n : ℕ) : Ticket (value g80_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_6 : Form := ⟨5556867526774929589604059186,8356095265176316855569088512⟩
private theorem g80_6_ticket (n : ℕ) : Ticket (value g80_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2723:12. -/
theorem pay80 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer80 n)) : Q P (buyer80 n) := by
  apply transfer inv low (by constructor <;> unfold buyer80 <;> omega) (by unfold buyer80; omega)
  intro budget
  have paid0 : Q P (value g80_0 n) :=
    cheap (x:=buyer80 n) low (g80_0_ticket n)
      (by unfold buyer80 g80_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g80_0 ⟨218293404355273485127,328256967394537077627⟩ ⟨5893921917592384098440,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g80_1 n) :=
    cheap (x:=buyer80 n) low (g80_1_ticket n)
      (by unfold buyer80 g80_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g80_1 ⟨218293404355273485127,328256967394537077627⟩ ⟨218293404355273485131,328256967394537077627⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g80_2 n) :=
    cheap (x:=buyer80 n) low (g80_2_ticket n)
      (by unfold buyer80 g80_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g80_2 ⟨5893921917592384098428,8862938119652501095929⟩ ⟨218293404355273485131,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g80_3 n) :=
    cheap (x:=buyer80 n) low (g80_3_ticket n)
      (by unfold buyer80 g80_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g80_3 ⟨5893921917592384098428,8862938119652501095929⟩ ⟨1964640639197461366141,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g80_4 n) :=
    cheap (x:=buyer80 n) low (g80_4_ticket n)
      (by unfold buyer80 g80_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g80_4 ⟨1964640639197461366141,2954312706550833698643⟩ ⟨1964640639197461366142,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g80_5 n) :=
    cheap (x:=buyer80 n) low (g80_5_ticket n)
      (by unfold buyer80 g80_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g80_5 ⟨17681765752777152295282,26588814358957503287787⟩ ⟨1964640639197461366142,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g80_6 n) :=
    cheap (x:=buyer80 n) low (g80_6_ticket n)
      (by unfold buyer80 g80_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g80_6 ⟨17681765752777152295282,26588814358957503287787⟩ ⟨53045297258331456885953,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b80 ⟨53045297258331456885953,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b80) ⟨5893921917592384098440,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b80 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer81 (n : ℕ) : ℕ := 403458020818844514706+598349372392350941184*n
private def b81 : Form := ⟨403458020818844514706,598349372392350941184⟩
private def g81_0 : Form := ⟨114096395372893783130169188146,169210929119820416325274042368⟩
private theorem g81_0_ticket (n : ℕ) : Ticket (value g81_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_1 : Form := ⟨405676072436955673351624102450,601638859092694813600974372864⟩
private theorem g81_1_ticket (n : ℕ) : Ticket (value g81_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2761:12. -/
theorem pay81 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer81 n)) : Q P (buyer81 n) := by
  apply transfer inv low (by constructor <;> unfold buyer81 <;> omega) (by unfold buyer81; omega)
  intro budget
  have paid0 : Q P (value g81_0 n) :=
    cheap (x:=buyer81 n) low (g81_0_ticket n)
      (by unfold buyer81 g81_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g81_0 ⟨664016271240375442406,984770902183611232881⟩ ⟨221338757080125147469,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g81_1 n) :=
    cheap (x:=buyer81 n) low (g81_1_ticket n)
      (by unfold buyer81 g81_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g81_1 ⟨53785317970470410834881,79766443076872509863361⟩ ⟨664016271240375442406,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b81 ⟨53785317970470410834881,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b81) ⟨221338757080125147469,328256967394537077627⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b81 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer82 (n : ℕ) : ℕ := 407256136952194398610+598349372392350941184*n
private def b82 : Form := ⟨407256136952194398610,598349372392350941184⟩
private def g82_0 : Form := ⟨19195081364114919698965687090,28201821519970069387545673728⟩
private theorem g82_0_ticket (n : ℕ) : Ticket (value g82_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_1 : Form := ⟨2024481237621495437003231026,2974410863434343255717707776⟩
private theorem g82_1_ticket (n : ℕ) : Ticket (value g82_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g82_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨17876812595981098430,26264993026824732672⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g82_2 : Form := ⟨109321986831560753598166191922,160618186625454535808756219904⟩
private theorem g82_2_ticket (n : ℕ) : Ticket (value g82_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_3 : Form := ⟨242663744652514540392196903474,356526731314189519170947776512⟩
private theorem g82_3_ticket (n : ℕ) : Ticket (value g82_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2787:12. -/
theorem pay82 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer82 n)) : Q P (buyer82 n) := by
  apply transfer inv low (by constructor <;> unfold buyer82 <;> omega) (by unfold buyer82; omega)
  intro budget
  have paid0 : Q P (value g82_0 n) :=
    cheap (x:=buyer82 n) low (g82_0_ticket n)
      (by unfold buyer82 g82_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g82_0 ⟨223422419470813126964,328256967394537077627⟩ ⟨670267258412439380896,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g82_1 n) :=
    cheap (x:=buyer82 n) low (g82_1_ticket n)
      (by unfold buyer82 g82_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g82_1 ⟨2010801775237318142675,2954312706550833698643⟩ ⟨223422419470813126964,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g82_2 n) :=
    cheap (x:=buyer82 n) low (g82_2_ticket n)
      (by unfold buyer82 g82_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g82_2 ⟨54291647931407589852158,79766443076872509863361⟩ ⟨2010801775237318142675,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g82_3 n) :=
    cheap (x:=buyer82 n) low (g82_3_ticket n)
      (by unfold buyer82 g82_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g82_3 ⟨54291647931407589852569,79766443076872509863361⟩ ⟨54291647931407589852158,79766443076872509863361⟩
    95 95 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b82 ⟨54291647931407589852569,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b82) ⟨670267258412439380896,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b82 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer83 (n : ℕ) : ℕ := 463351390613977299346+598349372392350941184*n
private def b83 : Form := ⟨463351390613977299346,598349372392350941184⟩
private def g83_0 : Form := ⟨454979211075252368834335282,587537948332709778907201536⟩
private theorem g83_0_ticket (n : ℕ) : Ticket (value g83_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_1 : Form := ⟨2303332256068465117226766130,2974410863434343255717707776⟩
private theorem g83_1_ticket (n : ℕ) : Ticket (value g83_1 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g83_1) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨20339155692245917118,26264993026824732672⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g83_2 : Form := ⟨124379941827697116330237087538,160618186625454535808756219904⟩
private theorem g83_2_ticket (n : ℕ) : Ticket (value g83_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_3 : Form := ⟨276088125713219807814473257522,356526731314189519170947776512⟩
private theorem g83_3_ticket (n : ℕ) : Ticket (value g83_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3171:12. -/
theorem pay83 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer83 n)) : Q P (buyer83 n) := by
  apply transfer inv low (by constructor <;> unfold buyer83 <;> omega) (by unfold buyer83; omega)
  intro budget
  have paid0 : Q P (value g83_0 n) :=
    cheap (x:=buyer83 n) low (g83_0_ticket n)
      (by unfold buyer83 g83_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g83_0 ⟨254196510164050977992,328256967394537077627⟩ ⟨20589917323288129217423,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g83_1 n) :=
    cheap (x:=buyer83 n) low (g83_1_ticket n)
      (by unfold buyer83 g83_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g83_1 ⟨2287768591476458801923,2954312706550833698643⟩ ⟨254196510164050977992,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g83_2 n) :=
    cheap (x:=buyer83 n) low (g83_2_ticket n)
      (by unfold buyer83 g83_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g83_2 ⟨61769751969864387651848,79766443076872509863361⟩ ⟨2287768591476458801923,2954312706550833698643⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g83_3 n) :=
    cheap (x:=buyer83 n) low (g83_3_ticket n)
      (by unfold buyer83 g83_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g83_3 ⟨185309255909593162956775,239299329230617529590083⟩ ⟨61769751969864387651848,79766443076872509863361⟩
    95 95 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b83 ⟨185309255909593162956775,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b83) ⟨20589917323288129217423,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b83 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer84 (n : ℕ) : ℕ := 510097435332129716626+598349372392350941184*n
private def b84 : Form := ⟨510097435332129716626,598349372392350941184⟩
private def g84_0 : Form := ⟨144253616627158652250640391986,169210929119820416325274042368⟩
private theorem g84_0_ticket (n : ℕ) : Ticket (value g84_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_1 : Form := ⟨151970888298570432000682452274,178263365657094759585473888256⟩
private theorem g84_1_ticket (n : ℕ) : Ticket (value g84_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_2 : Form := ⟨85483624667945868000388110898,100273143182115802266829062144⟩
private theorem g84_2_ticket (n : ℕ) : Ticket (value g84_2 n) := by
  let r := Row314JointInterior.b41472_26596[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_3 : Form := ⟨512901748007675208002188382770,601638859092694813600974372864⟩
private theorem g84_3_ticket (n : ℕ) : Ticket (value g84_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3491:12. -/
theorem pay84 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer84 n)) : Q P (buyer84 n) := by
  apply transfer inv low (by constructor <;> unfold buyer84 <;> omega) (by unfold buyer84; omega)
  intro budget
  have paid0 : Q P (value g84_0 n) :=
    cheap (x:=buyer84 n) low (g84_0_ticket n)
      (by unfold buyer84 g84_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g84_0 ⟨839524757225247561548,984770902183611232881⟩ ⟨7555722815027228053927,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g84_1 n) :=
    cheap (x:=buyer84 n) low (g84_1_ticket n)
      (by unfold buyer84 g84_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g84_1 ⟨2518574271675742684643,2954312706550833698643⟩ ⟨839524757225247561548,984770902183611232881⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g84_2 n) :=
    cheap (x:=buyer84 n) low (g84_2_ticket n)
      (by unfold buyer84 g84_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g84_2 ⟨2518574271675742684643,2954312706550833698643⟩ ⟨7555722815027228053922,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g84_3 n) :=
    cheap (x:=buyer84 n) low (g84_3_ticket n)
      (by unfold buyer84 g84_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g84_3 ⟨204004516005735157456001,239299329230617529590083⟩ ⟨7555722815027228053922,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b84 ⟨204004516005735157456001,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b84) ⟨7555722815027228053927,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b84 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer85 (n : ℕ) : ℕ := 587520571896569657746+598349372392350941184*n
private def b85 : Form := ⟨587520571896569657746,598349372392350941184⟩
private def g85_0 : Form := ⟨166148585482994790105229074226,169210929119820416325274042368⟩
private theorem g85_0_ticket (n : ℕ) : Ticket (value g85_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_1 : Form := ⟨175037192936817556654076290354,178263365657094759585473888256⟩
private theorem g85_1_ticket (n : ℕ) : Ticket (value g85_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_2 : Form := ⟨1848179913591052276379529778,1882244374517045341508861952⟩
private theorem g85_2_ticket (n : ℕ) : Ticket (value g85_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_3 : Form := ⟨365072575524158474346573874,371801357929292906964713472⟩
private theorem g85_3_ticket (n : ℕ) : Ticket (value g85_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_4 : Form := ⟨157711352626436460919456517938,160618186625454535808756219904⟩
private theorem g85_4_ticket (n : ℕ) : Ticket (value g85_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_5 : Form := ⟨350074385873635113306491228722,356526731314189519170947776512⟩
private theorem g85_5_ticket (n : ℕ) : Ticket (value g85_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4021:12. -/
theorem pay85 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer85 n)) : Q P (buyer85 n) := by
  apply transfer inv low (by constructor <;> unfold buyer85 <;> omega) (by unfold buyer85; omega)
  intro budget
  have paid0 : Q P (value g85_0 n) :=
    cheap (x:=buyer85 n) low (g85_0_ticket n)
      (by unfold buyer85 g85_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g85_0 ⟨966948726501935538458,984770902183611232881⟩ ⟨2900846179505806615376,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g85_1 n) :=
    cheap (x:=buyer85 n) low (g85_1_ticket n)
      (by unfold buyer85 g85_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g85_1 ⟨35812915796367982906,36472996377170786403⟩ ⟨966948726501935538458,984770902183611232881⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g85_2 n) :=
    cheap (x:=buyer85 n) low (g85_2_ticket n)
      (by unfold buyer85 g85_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g85_2 ⟨6344150594579199067721141,6461081889226673298932241⟩ ⟨35812915796367982906,36472996377170786403⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g85_3 n) :=
    cheap (x:=buyer85 n) low (g85_3_ticket n)
      (by unfold buyer85 g85_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g85_3 ⟨966948726501935538455,984770902183611232881⟩ ⟨6344150594579199067721141,6461081889226673298932241⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g85_4 n) :=
    cheap (x:=buyer85 n) low (g85_4_ticket n)
      (by unfold buyer85 g85_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g85_4 ⟨234968540539970335844111,239299329230617529590083⟩ ⟨966948726501935538455,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g85_5 n) :=
    cheap (x:=buyer85 n) low (g85_5_ticket n)
      (by unfold buyer85 g85_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g85_5 ⟨78322846846656778615115,79766443076872509863361⟩ ⟨234968540539970335844111,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b85 ⟨78322846846656778615115,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b85) ⟨2900846179505806615376,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b85 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer86 (n : ℕ) : ℕ := 594240315824804067730+598349372392350941184*n
private def b86 : Form := ⟨594240315824804067730,598349372392350941184⟩
private def g86_0 : Form := ⟨168048903534633398296382054194,169210929119820416325274042368⟩
private theorem g86_0_ticket (n : ℕ) : Ticket (value g86_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4067:12. -/
theorem pay86 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer86 n)) : Q P (buyer86 n) := by
  apply transfer inv low (by constructor <;> unfold buyer86 <;> omega) (by unfold buyer86; omega)
  intro budget
  have paid0 : Q P (value g86_0 n) :=
    cheap (x:=buyer86 n) low (g86_0_ticket n)
      (by unfold buyer86 g86_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g86_0 ⟨8802073488103361020541,8862938119652501095929⟩ ⟨2934024496034453673515,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b86 ⟨8802073488103361020541,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b86) ⟨2934024496034453673515,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b86 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer87 (n : ℕ) : ℕ := 42636988150605543826+1196698744784701882368*n
private def b87 : Form := ⟨42636988150605543826,1196698744784701882368⟩
private def g87_0 : Form := ⟨41866591153815805540209202,1175075896665419557814403072⟩
private theorem g87_0_ticket (n : ℕ) : Ticket (value g87_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_1 : Form := ⟨10717847335376846218344925234,300819429546347406800487186432⟩
private theorem g87_1_ticket (n : ℕ) : Ticket (value g87_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_2 : Form := ⟨2861319839168598959977210162,80309093312727267904378109952⟩
private theorem g87_2_ticket (n : ℕ) : Ticket (value g87_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_3 : Form := ⟨2260795922306053499241252658,63454098419932656121977765888⟩
private theorem g87_3_ticket (n : ℕ) : Ticket (value g87_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_4 : Form := ⟨6437969638129347660007907122,180695459953636352784850747392⟩
private theorem g87_4_ticket (n : ℕ) : Ticket (value g87_4 n) := by
  let r := Row314JointInterior.b41472_34660[14]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_4) (r:=r) .b41472_34660Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_5 : Form := ⟨2414238614298505372502889010,67760797482613632294319030272⟩
private theorem g87_5_ticket (n : ℕ) : Ticket (value g87_5 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_5) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_6 : Form := ⟨11445279356674395839705370418,321236373250909071617512439808⟩
private theorem g87_6_ticket (n : ℕ) : Ticket (value g87_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_7 : Form := ⟨25405267757930302147400602162,713053462628379038341895553024⟩
private theorem g87_7_ticket (n : ℕ) : Ticket (value g87_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:291:13. -/
theorem pay87 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer87 n)) : Q P (buyer87 n) := by
  apply transfer inv low (by constructor <;> unfold buyer87 <;> omega) (by unfold buyer87; omega)
  intro budget
  have paid0 : Q P (value g87_0 n) :=
    cheap (x:=buyer87 n) low (g87_0_ticket n)
      (by unfold buyer87 g87_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g87_0 ⟨3898471660794515881,109418989131512359209⟩ ⟨315776204524355786366,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g87_1 n) :=
    cheap (x:=buyer87 n) low (g87_1_ticket n)
      (by unfold buyer87 g87_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g87_1 ⟨3898471660794515881,109418989131512359209⟩ ⟨3898471660794515882,109418989131512359209⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g87_2 n) :=
    cheap (x:=buyer87 n) low (g87_2_ticket n)
      (by unfold buyer87 g87_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g87_2 ⟨2841985840719202077137,79766443076872509863361⟩ ⟨3898471660794515882,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g87_3 n) :=
    cheap (x:=buyer87 n) low (g87_3_ticket n)
      (by unfold buyer87 g87_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g87_3 ⟨105258734841451928786,2954312706550833698643⟩ ⟨2841985840719202077137,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g87_4 n) :=
    cheap (x:=buyer87 n) low (g87_4_ticket n)
      (by unfold buyer87 g87_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g87_4 ⟨76733617699418456083394,2153693963075557766310747⟩ ⟨105258734841451928786,2954312706550833698643⟩
    75 75 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g87_5 n) :=
    cheap (x:=buyer87 n) low (g87_5_ticket n)
      (by unfold buyer87 g87_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g87_5 ⟨76733617699418456083394,2153693963075557766310747⟩ ⟨35086244947150642928,984770902183611232881⟩
    72 72 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g87_6 n) :=
    cheap (x:=buyer87 n) low (g87_6_ticket n)
      (by unfold buyer87 g87_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g87_6 ⟨230200853098255368243979,6461081889226673298932241⟩ ⟨35086244947150642928,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g87_7 n) :=
    cheap (x:=buyer87 n) low (g87_7_ticket n)
      (by unfold buyer87 g87_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g87_7 ⟨25577872566472818695621,717897987691852588770249⟩ ⟨230200853098255368243979,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b87 ⟨25577872566472818695621,717897987691852588770249⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b87) ⟨315776204524355786366,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b87 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths10
