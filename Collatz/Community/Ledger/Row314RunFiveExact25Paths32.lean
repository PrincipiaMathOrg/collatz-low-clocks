import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths32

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


abbrev buyer256 (n : ℕ) : ℕ := 950861508537896532370+1196698744784701882368*n
private def b256 : Form := ⟨950861508537896532370,1196698744784701882368⟩
private def g256_0 : Form := ⟨933680631503312844825072178,1175075896665419557814403072⟩
private theorem g256_0_ticket (n : ℕ) : Ticket (value g256_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g256_1 : Form := ⟨21270411886434845746171873330,26769697770909089301459369984⟩
private theorem g256_1_ticket (n : ℕ) : Ticket (value g256_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g256_2 : Form := ⟨605025049214146723446666875698,761449181039191873463733190656⟩
private theorem g256_2_ticket (n : ℕ) : Ticket (value g256_2 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g256_2) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨21370253711776264453699,26895352859468526256128⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g256_3 : Form := ⟨537800043745908198619441041970,676843716479281665301096169472⟩
private theorem g256_3_ticket (n : ℕ) : Ticket (value g256_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g256_4 : Form := ⟨255244942637218148954204786482,321236373250909071617512439808⟩
private theorem g256_4_ticket (n : ℕ) : Ticket (value g256_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g256_5 : Form := ⟨566571239501862135171222639154,713053462628379038341895553024⟩
private theorem g256_5_ticket (n : ℕ) : Ticket (value g256_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:13018:14. -/
theorem pay256 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer256 n)) : Q P (buyer256 n) := by
  apply transfer inv low (by constructor <;> unfold buyer256 <;> omega) (by unfold buyer256; omega)
  intro budget
  have paid0 : Q P (value g256_0 n) :=
    cheap (x:=buyer256 n) low (g256_0_ticket n)
      (by unfold buyer256 g256_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g256_0 ⟨86941099856338365404,109418989131512359209⟩ ⟨2347409696121135865910,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g256_1 n) :=
    cheap (x:=buyer256 n) low (g256_1_ticket n)
      (by unfold buyer256 g256_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g256_1 ⟨86941099856338365404,109418989131512359209⟩ ⟨1711261668472308046240964,2153693963075557766310747⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g256_2 n) :=
    cheap (x:=buyer256 n) low (g256_2_ticket n)
      (by unfold buyer256 g256_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g256_2 ⟨1711261668472308046240964,2153693963075557766310747⟩ ⟨2347409696121135865901,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g256_3 n) :=
    cheap (x:=buyer256 n) low (g256_3_ticket n)
      (by unfold buyer256 g256_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g256_3 ⟨782469898707045288635,984770902183611232881⟩ ⟨2347409696121135865901,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g256_4 n) :=
    cheap (x:=buyer256 n) low (g256_4_ticket n)
      (by unfold buyer256 g256_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g256_4 ⟨15401355016250772416177180,19383245667680019896796723⟩ ⟨782469898707045288635,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g256_5 n) :=
    cheap (x:=buyer256 n) low (g256_5_ticket n)
      (by unfold buyer256 g256_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g256_5 ⟨63380061795270668379535,79766443076872509863361⟩ ⟨15401355016250772416177180,19383245667680019896796723⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b256 ⟨63380061795270668379535,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b256) ⟨2347409696121135865910,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b256 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer257 (n : ℕ) : ℕ := 988258344312418466194+1196698744784701882368*n
private def b257 : Form := ⟨988258344312418466194,1196698744784701882368⟩
private def g257_0 : Form := ⟨279475704942942875330890211122,338421858239640832650548084736⟩
private theorem g257_0_ticket (n : ℕ) : Ticket (value g257_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g257_1 : Form := ⟨248422848838171444738599457330,300819429546347406800487186432⟩
private theorem g257_1_ticket (n : ℕ) : Ticket (value g257_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g257_2 : Form := ⟨993691395352685778954187739698,1203277718185389627201948745728⟩
private theorem g257_2_ticket (n : ℕ) : Ticket (value g257_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:13530:14. -/
theorem pay257 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer257 n)) : Q P (buyer257 n) := by
  apply transfer inv low (by constructor <;> unfold buyer257 <;> omega) (by unfold buyer257; omega)
  intro budget
  have paid0 : Q P (value g257_0 n) :=
    cheap (x:=buyer257 n) low (g257_0_ticket n)
      (by unfold buyer257 g257_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g257_0 ⟨813243989400283139665,984770902183611232881⟩ ⟨271081329800094379888,328256967394537077627⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g257_1 n) :=
    cheap (x:=buyer257 n) low (g257_1_ticket n)
      (by unfold buyer257 g257_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g257_1 ⟨2439731968200849418991,2954312706550833698643⟩ ⟨813243989400283139665,984770902183611232881⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g257_2 n) :=
    cheap (x:=buyer257 n) low (g257_2_ticket n)
      (by unfold buyer257 g257_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g257_2 ⟨65872763141422934312765,79766443076872509863361⟩ ⟨2439731968200849418991,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b257 ⟨65872763141422934312765,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b257) ⟨271081329800094379888,328256967394537077627⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b257 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer258 (n : ℕ) : ℕ := 1137845687410506201490+1196698744784701882368*n
private def b258 : Form := ⟨1137845687410506201490,1196698744784701882368⟩
private def g258_0 : Form := ⟨1117286240357284650733572658,1175075896665419557814403072⟩
private theorem g258_0_ticket (n : ℕ) : Ticket (value g258_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g258_1 : Form := ⟨286025277531464870587845969970,300819429546347406800487186432⟩
private theorem g258_1_ticket (n : ℕ) : Ticket (value g258_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g258_2 : Form := ⟨76359531489418172848661143858,80309093312727267904378109952⟩
private theorem g258_2_ticket (n : ℕ) : Ticket (value g258_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g258_3 : Form := ⟨63561172784769971241736365874,66848762121410534844552708096⟩
private theorem g258_3_ticket (n : ℕ) : Ticket (value g258_3 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g258_4 : Form := ⟨160889218611448989705645175858,169210929119820416325274042368⟩
private theorem g258_4_ticket (n : ℕ) : Ticket (value g258_4 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g258_5 : Form := ⟨31780586392384985620868182834,33424381060705267422276354048⟩
private theorem g258_5_ticket (n : ℕ) : Ticket (value g258_5 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:15578:14. -/
theorem pay258 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer258 n)) : Q P (buyer258 n) := by
  apply transfer inv low (by constructor <;> unfold buyer258 <;> omega) (by unfold buyer258; omega)
  intro budget
  have paid0 : Q P (value g258_0 n) :=
    cheap (x:=buyer258 n) low (g258_0_ticket n)
      (by unfold buyer258 g258_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g258_0 ⟨312113450724411514591,328256967394537077627⟩ ⟨2809021056519703631323,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g258_1 n) :=
    cheap (x:=buyer258 n) low (g258_1_ticket n)
      (by unfold buyer258 g258_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g258_1 ⟨312113450724411514591,328256967394537077627⟩ ⟨34679272302712390511,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g258_2 n) :=
    cheap (x:=buyer258 n) low (g258_2_ticket n)
      (by unfold buyer258 g258_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g258_2 ⟨936340352173234543772,984770902183611232881⟩ ⟨34679272302712390511,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g258_3 n) :=
    cheap (x:=buyer258 n) low (g258_3_ticket n)
      (by unfold buyer258 g258_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g258_3 ⟨936340352173234543772,984770902183611232881⟩ ⟨6143329050608591841681262,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g258_4 n) :=
    cheap (x:=buyer258 n) low (g258_4_ticket n)
      (by unfold buyer258 g258_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g258_4 ⟨6143329050608591841681262,6461081889226673298932241⟩ ⟨55289961455477326575131353,58149737003040059690390169⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g258_5 n) :=
    cheap (x:=buyer258 n) low (g258_5_ticket n)
      (by unfold buyer258 g258_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g258_5 ⟨682592116734287982411167,717897987691852588770249⟩ ⟨55289961455477326575131353,58149737003040059690390169⟩
    90 90 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b258 ⟨682592116734287982411167,717897987691852588770249⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b258) ⟨2809021056519703631323,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b258 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer259 (n : ℕ) : ℕ := 10097358585079134610+2393397489569403764736*n
private def b259 : Form := ⟨10097358585079134610,2393397489569403764736⟩
private def g259_0 : Form := ⟨9914911956767196347929138,2350151793330839115628806144⟩
private theorem g259_0_ticket (n : ℕ) : Ticket (value g259_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g259_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g259_1 : Form := ⟨2538217460932402265121228850,601638859092694813600974372864⟩
private theorem g259_1_ticket (n : ℕ) : Ticket (value g259_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g259_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g259_2 : Form := ⟨677622264045308075492319538,160618186625454535808756219904⟩
private theorem g259_2_ticket (n : ℕ) : Ticket (value g259_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g259_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g259_3 : Form := ⟨2710489056181232301765807922,642472746501818143235024879616⟩
private theorem g259_3_ticket (n : ℕ) : Ticket (value g259_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g259_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g259_4 : Form := ⟨6016515462950879443462951474,1426106925256758076683791106048⟩
private theorem g259_4_ticket (n : ℕ) : Ticket (value g259_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g259_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:138:15. -/
theorem pay259 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer259 n)) : Q P (buyer259 n) := by
  apply transfer inv low (by constructor <;> unfold buyer259 <;> omega) (by unfold buyer259; omega)
  intro budget
  have paid0 : Q P (value g259_0 n) :=
    cheap (x:=buyer259 n) low (g259_0_ticket n)
      (by unfold buyer259 g259_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g259_0 ⟨51291232748645672,12157665459056928801⟩ ⟨12463769557920898088,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g259_1 n) :=
    cheap (x:=buyer259 n) low (g259_1_ticket n)
      (by unfold buyer259 g259_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g259_1 ⟨51291232748645672,12157665459056928801⟩ ⟨461621094737811043,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g259_2 n) :=
    cheap (x:=buyer259 n) low (g259_2_ticket n)
      (by unfold buyer259 g259_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g259_2 ⟨4154589852640299362,984770902183611232881⟩ ⟨461621094737811043,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g259_3 n) :=
    cheap (x:=buyer259 n) low (g259_3_ticket n)
      (by unfold buyer259 g259_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g259_3 ⟨3028696002574778234306,717897987691852588770249⟩ ⟨4154589852640299362,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g259_4 n) :=
    cheap (x:=buyer259 n) low (g259_4_ticket n)
      (by unfold buyer259 g259_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g259_4 ⟨112173926021288082787,26588814358957503287787⟩ ⟨3028696002574778234306,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b259 ⟨112173926021288082787,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b259) ⟨12463769557920898088,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b259 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer260 (n : ℕ) : ℕ := 309272044781254605202+2393397489569403764736*n
private def b260 : Form := ⟨309272044781254605202,2393397489569403764736⟩
private def g260_0 : Form := ⟨303683886123122085801529906,2350151793330839115628806144⟩
private theorem g260_0_ticket (n : ℕ) : Ticket (value g260_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g260_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g260_1 : Form := ⟨77743074847519253965243025458,601638859092694813600974372864⟩
private theorem g260_1_ticket (n : ℕ) : Ticket (value g260_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g260_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g260_2 : Form := ⟨34552477710008557317772572466,267395048485642139378210832384⟩
private theorem g260_2_ticket (n : ℕ) : Ticket (value g260_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g260_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g260_3 : Form := ⟨2879373142500713109807943474,22282920707136844948184236032⟩
private theorem g260_3_ticket (n : ℕ) : Ticket (value g260_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g260_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g260_4 : Form := ⟨17276238855004278658935711538,133697524242821069689105416192⟩
private theorem g260_4_ticket (n : ℕ) : Ticket (value g260_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g260_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g260_5 : Form := ⟨43730479601729580355431019570,338421858239640832650548084736⟩
private theorem g260_5_ticket (n : ℕ) : Ticket (value g260_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g260_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g260_6 : Form := ⟨8638119427502139329467855666,66848762121410534844552708096⟩
private theorem g260_6_ticket (n : ℕ) : Ticket (value g260_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g260_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4234:15. -/
theorem pay260 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer260 n)) : Q P (buyer260 n) := by
  apply transfer inv low (by constructor <;> unfold buyer260 <;> omega) (by unfold buyer260; omega)
  intro budget
  have paid0 : Q P (value g260_0 n) :=
    cheap (x:=buyer260 n) low (g260_0_ticket n)
      (by unfold buyer260 g260_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g260_0 ⟨523666471710253924,4052555153018976267⟩ ⟨381752857876775110418,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g260_1 n) :=
    cheap (x:=buyer260 n) low (g260_1_ticket n)
      (by unfold buyer260 g260_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g260_1 ⟨523666471710253924,4052555153018976267⟩ ⟨4712998245392285315,36472996377170786403⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g260_2 n) :=
    cheap (x:=buyer260 n) low (g260_2_ticket n)
      (by unfold buyer260 g260_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g260_2 ⟨4712998245392285315,36472996377170786403⟩ ⟨1145258573630325331241,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g260_3 n) :=
    cheap (x:=buyer260 n) low (g260_3_ticket n)
      (by unfold buyer260 g260_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g260_3 ⟨10307327162672927981171,79766443076872509863361⟩ ⟨1145258573630325331241,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g260_4 n) :=
    cheap (x:=buyer260 n) low (g260_4_ticket n)
      (by unfold buyer260 g260_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g260_4 ⟨10307327162672927981171,79766443076872509863361⟩ ⟨834893500176507166473952,6461081889226673298932241⟩
    92 92 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g260_5 n) :=
    cheap (x:=buyer260 n) low (g260_5_ticket n)
      (by unfold buyer260 g260_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g260_5 ⟨834893500176507166473952,6461081889226673298932241⟩ ⟨834893500176507166473953,6461081889226673298932241⟩
    87 87 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g260_6 n) :=
    cheap (x:=buyer260 n) low (g260_6_ticket n)
      (by unfold buyer260 g260_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g260_6 ⟨3435775720890975993761,26588814358957503287787⟩ ⟨834893500176507166473953,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b260 ⟨3435775720890975993761,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b260) ⟨381752857876775110418,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b260 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer261 (n : ℕ) : ℕ := 333229392699307719058+2393397489569403764736*n
private def b261 : Form := ⟨333229392699307719058,2393397489569403764736⟩
private def g261_0 : Form := ⟨327208354757537223433556530,2350151793330839115628806144⟩
private theorem g261_0_ticket (n : ℕ) : Ticket (value g261_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g261_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g261_1 : Form := ⟨7454215331820144871346407474,53539395541818178602918739968⟩
private theorem g261_1_ticket (n : ℕ) : Ticket (value g261_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g261_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g261_2 : Form := ⟨212031013882884120784964735794,1522898362078383746927466381312⟩
private theorem g261_2_ticket (n : ℕ) : Ticket (value g261_2 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g261_2) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨7489204897099393236547,53790705718937052512256⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g261_3 : Form := ⟨18614519737317673155335448370,133697524242821069689105416192⟩
private theorem g261_3_ticket (n : ℕ) : Ticket (value g261_3 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g261_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g261_4 : Form := ⟨47118003085085360174442853426,338421858239640832650548084736⟩
private theorem g261_4_ticket (n : ℕ) : Ticket (value g261_4 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g261_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g261_5 : Form := ⟨9307259868658836577667724082,66848762121410534844552708096⟩
private theorem g261_5_ticket (n : ℕ) : Ticket (value g261_5 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g261_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4562:15. -/
theorem pay261 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer261 n)) : Q P (buyer261 n) := by
  apply transfer inv low (by constructor <;> unfold buyer261 <;> omega) (by unfold buyer261; omega)
  intro budget
  have paid0 : Q P (value g261_0 n) :=
    cheap (x:=buyer261 n) low (g261_0_ticket n)
      (by unfold buyer261 g261_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g261_0 ⟨15234253172307716959,109418989131512359209⟩ ⟨411324835652308357892,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g261_1 n) :=
    cheap (x:=buyer261 n) low (g261_1_ticket n)
      (by unfold buyer261 g261_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g261_1 ⟨15234253172307716959,109418989131512359209⟩ ⟨11105770562612325662897,79766443076872509863361⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g261_2 n) :=
    cheap (x:=buyer261 n) low (g261_2_ticket n)
      (by unfold buyer261 g261_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g261_2 ⟨11105770562612325662897,79766443076872509863361⟩ ⟨411324835652308357886,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g261_3 n) :=
    cheap (x:=buyer261 n) low (g261_3_ticket n)
      (by unfold buyer261 g261_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g261_3 ⟨411324835652308357886,2954312706550833698643⟩ ⟨899567415571598378694709,6461081889226673298932241⟩
    92 92 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g261_4 n) :=
    cheap (x:=buyer261 n) low (g261_4_ticket n)
      (by unfold buyer261 g261_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g261_4 ⟨899567415571598378694709,6461081889226673298932241⟩ ⟨2698702246714795136084132,19383245667680019896796723⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g261_5 n) :=
    cheap (x:=buyer261 n) low (g261_5_ticket n)
      (by unfold buyer261 g261_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g261_5 ⟨299855805190532792901445,2153693963075557766310747⟩ ⟨2698702246714795136084132,19383245667680019896796723⟩
    91 91 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b261 ⟨299855805190532792901445,2153693963075557766310747⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b261) ⟨411324835652308357892,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b261 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer262 (n : ℕ) : ℕ := 689083658116242995602+2393397489569403764736*n
private def b262 : Form := ⟨689083658116242995602,2393397489569403764736⟩
private def g262_0 : Form := ⟨676632779107752316553171506,2350151793330839115628806144⟩
private theorem g262_0_ticket (n : ℕ) : Ticket (value g262_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g262_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g262_1 : Form := ⟨230957321935446124050273571378,802185145456926418134632497152⟩
private theorem g262_1_ticket (n : ℕ) : Ticket (value g262_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g262_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g262_2 : Form := ⟨38492886989241020675029100338,133697524242821069689105416192⟩
private theorem g262_2_ticket (n : ℕ) : Ticket (value g262_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g262_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g262_3 : Form := ⟨97435120191516333583667409970,338421858239640832650548084736⟩
private theorem g262_3_ticket (n : ℕ) : Ticket (value g262_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g262_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g262_4 : Form := ⟨19246443494620510337514550066,66848762121410534844552708096⟩
private theorem g262_4_ticket (n : ℕ) : Ticket (value g262_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g262_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:9434:15. -/
theorem pay262 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer262 n)) : Q P (buyer262 n) := by
  apply transfer inv low (by constructor <;> unfold buyer262 <;> omega) (by unfold buyer262; omega)
  intro budget
  have paid0 : Q P (value g262_0 n) :=
    cheap (x:=buyer262 n) low (g262_0_ticket n)
      (by unfold buyer262 g262_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g262_0 ⟨2551730687344711491493,8862938119652501095929⟩ ⟨283525631927190165722,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g262_1 n) :=
    cheap (x:=buyer262 n) low (g262_1_ticket n)
      (by unfold buyer262 g262_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g262_1 ⟨850576895781570497162,2954312706550833698643⟩ ⟨2551730687344711491493,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g262_2 n) :=
    cheap (x:=buyer262 n) low (g262_2_ticket n)
      (by unfold buyer262 g262_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g262_2 ⟨850576895781570497162,2954312706550833698643⟩ ⟨16741905039668652095617523,58149737003040059690390169⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g262_3 n) :=
    cheap (x:=buyer262 n) low (g262_3_ticket n)
      (by unfold buyer262 g262_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g262_3 ⟨16741905039668652095617523,58149737003040059690390169⟩ ⟨150677145357017868860557679,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g262_4 n) :=
    cheap (x:=buyer262 n) low (g262_4_ticket n)
      (by unfold buyer262 g262_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g262_4 ⟨206690185674921630811162,717897987691852588770249⟩ ⟨150677145357017868860557679,523347633027360537213511521⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b262 ⟨206690185674921630811162,717897987691852588770249⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b262) ⟨283525631927190165722,984770902183611232881⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b262 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer263 (n : ℕ) : ℕ := 856346849373382113682+2393397489569403764736*n
private def b263 : Form := ⟨856346849373382113682,2393397489569403764736⟩
private def g263_0 : Form := ⟨840873733902906783557259826,2350151793330839115628806144⟩
private theorem g263_0_ticket (n : ℕ) : Ticket (value g263_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_1 : Form := ⟨215263675879144136590709884978,601638859092694813600974372864⟩
private theorem g263_1_ticket (n : ℕ) : Ticket (value g263_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_2 : Form := ⟨57468464251426785488830013746,160618186625454535808756219904⟩
private theorem g263_2_ticket (n : ℕ) : Ticket (value g263_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_3 : Form := ⟨45407181630756966312161986354,126908196839865312243955531776⟩
private theorem g263_3_ticket (n : ℕ) : Ticket (value g263_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_4 : Form := ⟨95672744835175171817980065586,267395048485642139378210832384⟩
private theorem g263_4_ticket (n : ℕ) : Ticket (value g263_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_5 : Form := ⟨408664634676812696808476248114,1142173771558787810195599785984⟩
private theorem g263_5_ticket (n : ℕ) : Ticket (value g263_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_6 : Form := ⟨80723878454679051221431333426,225614572159760555100365389824⟩
private theorem g263_6_ticket (n : ℕ) : Ticket (value g263_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_7 : Form := ⟨191345489670350343635985383218,534790096971284278756421664768⟩
private theorem g263_7_ticket (n : ℕ) : Ticket (value g263_7 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_8 : Form := ⟨5979546552198448238637650482,16712190530352633711138177024⟩
private theorem g263_8_ticket (n : ℕ) : Ticket (value g263_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_9 : Form := ⟨229873857005707141955116584754,642472746501818143235024879616⟩
private theorem g263_9_ticket (n : ℕ) : Ticket (value g263_9 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_9) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g263_10 : Form := ⟨510254639120934249696710136370,1426106925256758076683791106048⟩
private theorem g263_10_ticket (n : ℕ) : Ticket (value g263_10 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g263_10) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:11724:15. -/
theorem pay263 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer263 n)) : Q P (buyer263 n) := by
  apply transfer inv low (by constructor <;> unfold buyer263 <;> omega) (by unfold buyer263; omega)
  intro budget
  have paid0 : Q P (value g263_0 n) :=
    cheap (x:=buyer263 n) low (g263_0_ticket n)
      (by unfold buyer263 g263_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g263_0 ⟨13049873943176989604,36472996377170786403⟩ ⟨3171119368192008473605,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g263_1 n) :=
    cheap (x:=buyer263 n) low (g263_1_ticket n)
      (by unfold buyer263 g263_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g263_1 ⟨13049873943176989604,36472996377170786403⟩ ⟨4349957981058996536,12157665459056928801⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g263_2 n) :=
    cheap (x:=buyer263 n) low (g263_2_ticket n)
      (by unfold buyer263 g263_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g263_2 ⟨28540074313728076262348,79766443076872509863361⟩ ⟨4349957981058996536,12157665459056928801⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g263_3 n) :=
    cheap (x:=buyer263 n) low (g263_3_ticket n)
      (by unfold buyer263 g263_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g263_3 ⟨1057039789397336157869,2954312706550833698643⟩ ⟨28540074313728076262348,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g263_4 n) :=
    cheap (x:=buyer263 n) low (g263_4_ticket n)
      (by unfold buyer263 g263_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g263_4 ⟨1057039789397336157869,2954312706550833698643⟩ ⟨1057039789397336157863,2954312706550833698643⟩
    93 93 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g263_5 n) :=
    cheap (x:=buyer263 n) low (g263_5_ticket n)
      (by unfold buyer263 g263_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g263_5 ⟨1057039789397336157865,2954312706550833698643⟩ ⟨1057039789397336157863,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g263_6 n) :=
    cheap (x:=buyer263 n) low (g263_6_ticket n)
      (by unfold buyer263 g263_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g263_6 ⟨20805714174707767595201842,58149737003040059690390169⟩ ⟨1057039789397336157865,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g263_7 n) :=
    cheap (x:=buyer263 n) low (g263_7_ticket n)
      (by unfold buyer263 g263_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g263_7 ⟨352346596465778719289,984770902183611232881⟩ ⟨20805714174707767595201842,58149737003040059690390169⟩
    94 94 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g263_8 n) :=
    cheap (x:=buyer263 n) low (g263_8_ticket n)
      (by unfold buyer263 g263_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g263_8 ⟨352346596465778719289,984770902183611232881⟩ ⟨3171119368192008473594,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g263_9 n) :=
    cheap (x:=buyer263 n) low (g263_9_ticket n)
      (by unfold buyer263 g263_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g263_9 ⟨770582006470658059082684,2153693963075557766310747⟩ ⟨3171119368192008473594,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g263_10 n) :=
    cheap (x:=buyer263 n) low (g263_10_ticket n)
      (by unfold buyer263 g263_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g263_10 ⟨3171119368192008473603,8862938119652501095929⟩ ⟨770582006470658059082684,2153693963075557766310747⟩
    97 97 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b263 ⟨3171119368192008473603,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b263) ⟨3171119368192008473605,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b263 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm))))))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths32
