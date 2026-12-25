import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths8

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


abbrev buyer64 (n : ℕ) : ℕ := 43968028964436971383733650+52284565958806815041912832*n
private def b64 : Form := ⟨43968028964436971383733650,52284565958806815041912832⟩
private def g64_0 : Form := ⟨39297553500413888144274374711363890,46730671726813448656774466962980864⟩
private theorem g64_0_ticket (n : ℕ) : Ticket (value g64_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_1 : Form := ⟨14937637660369961592637051305313330,17763086495282268024161967871623168⟩
private theorem g64_1_ticket (n : ℕ) : Ticket (value g64_1 n) := by
  let r := Row314JointInterior.b41472_31204[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_2 : Form := ⟨29875275320739923185274102610617650,35526172990564536048323935743246336⟩
private theorem g64_2_ticket (n : ℕ) : Ticket (value g64_2 n) := by
  let r := Row314JointInterior.b41472_31204[14]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_3 : Form := ⟨14937637660369961592637051305308722,17763086495282268024161967871623168⟩
private theorem g64_3_ticket (n : ℕ) : Ticket (value g64_3 n) := by
  let r := Row314JointInterior.b41472_31204[18]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_3) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_4 : Form := ⟨14937637660369961592637049749184818,17763086495282268024161967871623168⟩
private theorem g64_4_ticket (n : ℕ) : Ticket (value g64_4 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_4) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_5 : Form := ⟨466801176886561299769907816302642,555096452977570875755061495988224⟩
private theorem g64_5_ticket (n : ℕ) : Ticket (value g64_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g64_6 : Form := ⟨4144663845746777265216438029142322,4928625533687355913019182062501888⟩
private theorem g64_6_ticket (n : ℕ) : Ticket (value g64_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g64_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 64. -/
theorem pay64 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer64 n)) (budget : L*(buyer64 n) ≤ old (buyer64 n)) : Q P (buyer64 n) := by
  have paid0 : Q P (value g64_0 n) :=
    cheap (x:=buyer64 n) low (g64_0_ticket n)
      (by unfold buyer64 g64_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g64_0 ⟨48900268634503258225813184,58149737003040059690390169⟩ ⟨233888468970501414493059457340597,278128389443693511257285776231761⟩
    112 112 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g64_1 n) :=
    cheap (x:=buyer64 n) low (g64_1_ticket n)
      (by unfold buyer64 g64_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g64_1 ⟨48900268634503258225813184,58149737003040059690390169⟩ ⟨35648295834552875246617810697,42391158275216203514294433201⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g64_2 n) :=
    cheap (x:=buyer64 n) low (g64_2_ticket n)
      (by unfold buyer64 g64_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g64_2 ⟨35648295834552875246617810697,42391158275216203514294433201⟩ ⟨1320307253131587972096955952,1570042899082081611640534563⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g64_3 n) :=
    cheap (x:=buyer64 n) low (g64_3_ticket n)
      (by unfold buyer64 g64_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g64_3 ⟨1320307253131587972096955952,1570042899082081611640534563⟩ ⟨440102417710529324032318655,523347633027360537213511521⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g64_4 n) :=
    cheap (x:=buyer64 n) low (g64_4_ticket n)
      (by unfold buyer64 g64_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g64_4 ⟨16300089544834419408604394,19383245667680019896796723⟩ ⟨440102417710529324032318655,523347633027360537213511521⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g64_5 n) :=
    cheap (x:=buyer64 n) low (g64_5_ticket n)
      (by unfold buyer64 g64_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g64_5 ⟨16300089544834419408604394,19383245667680019896796723⟩ ⟨146700805903509774677439554,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g64_6 n) :=
    cheap (x:=buyer64 n) low (g64_6_ticket n)
      (by unfold buyer64 g64_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g64_6 ⟨233888468970501414493059457340594,278128389443693511257285776231761⟩ ⟨146700805903509774677439554,174449211009120179071170507⟩
    104 104 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b64 ⟨233888468970501414493059457340594,278128389443693511257285776231761⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b64) ⟨233888468970501414493059457340597,278128389443693511257285776231761⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b64 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer65 (n : ℕ) : ℕ := 47848524094192164687625618+52284565958806815041912832*n
private def b65 : Form := ⟨47848524094192164687625618,52284565958806815041912832⟩
private def g65_0 : Form := ⟨42765845542638323786769354681272626,46730671726813448656774466962980864⟩
private theorem g65_0_ticket (n : ℕ) : Ticket (value g65_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_1 : Form := ⟨2031998967023961552819415265970226,2220385811910283503020245983952896⟩
private theorem g65_1_ticket (n : ℕ) : Ticket (value g65_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_2 : Form := ⟨24383987604287538633832964749871410,26644629742923402036242951807434752⟩
private theorem g65_2_ticket (n : ℕ) : Ticket (value g65_2 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_3 : Form := ⟨1354665978015974368546275621107506,1480257207940189002013497322635264⟩
private theorem g65_3_ticket (n : ℕ) : Ticket (value g65_3 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_3) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_4 : Form := ⟨1627434719561061004400411567567410,1778314369133712165932108630458368⟩
private theorem g65_4_ticket (n : ℕ) : Ticket (value g65_4 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_4) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_5 : Form := ⟨36575981406431307950749441909419826,39966944614385103054364427711152128⟩
private theorem g65_5_ticket (n : ℕ) : Ticket (value g65_5 n) := by
  let r := Row314JointInterior.b13824_8882[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_5) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_6 : Form := ⟨8127995868095846211277653757648690,8881543247641134012080983935811584⟩
private theorem g65_6_ticket (n : ℕ) : Ticket (value g65_6 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_6) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g65_7 : Form := ⟨4510460272075135711885830447843634,4928625533687355913019182062501888⟩
private theorem g65_7_ticket (n : ℕ) : Ticket (value g65_7 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g65_7) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 65. -/
theorem pay65 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer65 n)) (budget : L*(buyer65 n) ≤ old (buyer65 n)) : Q P (buyer65 n) := by
  have paid0 : Q P (value g65_0 n) :=
    cheap (x:=buyer65 n) low (g65_0_ticket n)
      (by unfold buyer65 g65_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g65_0 ⟨478944624849278738903633954,523347633027360537213511521⟩ ⟨254530810374525542281686136045298,278128389443693511257285776231761⟩
    112 112 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g65_1 n) :=
    cheap (x:=buyer65 n) low (g65_1_ticket n)
      (by unfold buyer65 g65_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g65_1 ⟨478944624849278738903633954,523347633027360537213511521⟩ ⟨478944624849278738903633962,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g65_2 n) :=
    cheap (x:=buyer65 n) low (g65_2_ticket n)
      (by unfold buyer65 g65_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g65_2 ⟨17738689809232545885319763,19383245667680019896796723⟩ ⟨478944624849278738903633962,523347633027360537213511521⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g65_3 n) :=
    cheap (x:=buyer65 n) low (g65_3_ticket n)
      (by unfold buyer65 g65_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g65_3 ⟨17738689809232545885319763,19383245667680019896796723⟩ ⟨159648208283092912967877848,174449211009120179071170507⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g65_4 n) :=
    cheap (x:=buyer65 n) low (g65_4_ticket n)
      (by unfold buyer65 g65_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g65_4 ⟨159648208283092912967877842,174449211009120179071170507⟩ ⟨159648208283092912967877848,174449211009120179071170507⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g65_5 n) :=
    cheap (x:=buyer65 n) low (g65_5_ticket n)
      (by unfold buyer65 g65_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g65_5 ⟨159648208283092912967877842,174449211009120179071170507⟩ ⟨1436833874547836216710900571,1570042899082081611640534563⟩
    88 88 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g65_6 n) :=
    cheap (x:=buyer65 n) low (g65_6_ticket n)
      (by unfold buyer65 g65_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g65_6 ⟨53216069427697637655959330,58149737003040059690390169⟩ ⟨1436833874547836216710900571,1570042899082081611640534563⟩
    89 89 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g65_7 n) :=
    cheap (x:=buyer65 n) low (g65_7_ticket n)
      (by unfold buyer65 g65_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g65_7 ⟨84843603458175180760562045348432,92709463147897837085761925410587⟩ ⟨53216069427697637655959330,58149737003040059690390169⟩
    104 104 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b65 ⟨84843603458175180760562045348432,92709463147897837085761925410587⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b65) ⟨254530810374525542281686136045298,278128389443693511257285776231761⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b65 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer66 (n : ℕ) : ℕ := 771991072688372237778322+3267785372425425940119552*n
private def b66 : Form := ⟨771991072688372237778322,3267785372425425940119552⟩
private def g66_0 : Form := ⟨129372528724300029804521420097586,547625059298595101446575784722432⟩
private theorem g66_0_ticket (n : ℕ) : Ticket (value g66_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_1 : Form := ⟨280076088429623453298111313758514,1185542912755808110621405753638912⟩
private theorem g66_1_ticket (n : ℕ) : Ticket (value g66_1 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_1) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_2 : Form := ⟨299085158884563716974106169422386,1266007006932105633754401554300928⟩
private theorem g66_2_ticket (n : ℕ) : Ticket (value g66_2 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_3 : Form := ⟨124478261524277090354716138515250,526907961224803604720624779395072⟩
private theorem g66_3_ticket (n : ℕ) : Ticket (value g66_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g66_4 : Form := ⟨72772047407418766765043473598770,308039095855459744563698878906368⟩
private theorem g66_4_ticket (n : ℕ) : Ticket (value g66_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g66_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 66. -/
theorem pay66 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer66 n)) (budget : L*(buyer66 n) ≤ old (buyer66 n)) : Q P (buyer66 n) := by
  have paid0 : Q P (value g66_0 n) :=
    cheap (x:=buyer66 n) low (g66_0_ticket n)
      (by unfold buyer66 g66_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g66_0 ⟨169598298063164723218097,717897987691852588770249⟩ ⟨811183402088876913045740282542,3433683820292512484657849089281⟩
    104 104 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g66_1 n) :=
    cheap (x:=buyer66 n) low (g66_1_ticket n)
      (by unfold buyer66 g66_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g66_1 ⟨169598298063164723218097,717897987691852588770249⟩ ⟨123637159288047083225992415,523347633027360537213511521⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g66_2 n) :=
    cheap (x:=buyer66 n) low (g66_2_ticket n)
      (by unfold buyer66 g66_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g66_2 ⟨370911477864141249677977243,1570042899082081611640534563⟩ ⟨123637159288047083225992415,523347633027360537213511521⟩
    64 64 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g66_3 n) :=
    cheap (x:=buyer66 n) low (g66_3_ticket n)
      (by unfold buyer66 g66_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g66_3 ⟨1526384682568482508962877,6461081889226673298932241⟩ ⟨370911477864141249677977243,1570042899082081611640534563⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g66_4 n) :=
    cheap (x:=buyer66 n) low (g66_4_ticket n)
      (by unfold buyer66 g66_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g66_4 ⟨21901951856399676652234987628633,92709463147897837085761925410587⟩ ⟨1526384682568482508962877,6461081889226673298932241⟩
    100 100 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b66 ⟨21901951856399676652234987628633,92709463147897837085761925410587⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b66) ⟨811183402088876913045740282542,3433683820292512484657849089281⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b66 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer67 (n : ℕ) : ℕ := 2405883758901085207838098+3267785372425425940119552*n
private def b67 : Form := ⟨2405883758901085207838098,3267785372425425940119552⟩
private def g67_0 : Form := ⟨403185058373597580527809312458802,547625059298595101446575784722432⟩
private theorem g67_0_ticket (n : ℕ) : Ticket (value g67_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_1 : Form := ⟨1089828850337336587490232107141170,1480257207940189002013497322635264⟩
private theorem g67_1_ticket (n : ℕ) : Ticket (value g67_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g67_2 : Form := ⟨226791595335148639046892913051954,308039095855459744563698878906368⟩
private theorem g67_2_ticket (n : ℕ) : Ticket (value g67_2 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g67_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 67. -/
theorem pay67 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer67 n)) (budget : L*(buyer67 n) ≤ old (buyer67 n)) : Q P (buyer67 n) := by
  have paid0 : Q P (value g67_0 n) :=
    cheap (x:=buyer67 n) low (g67_0_ticket n)
      (by unfold buyer67 g67_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g67_0 ⟨1585641875727273052809665,2153693963075557766310747⟩ ⟨7584075936705399466123994481548,10301051460877537453973547267843⟩
    104 104 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g67_1 n) :=
    cheap (x:=buyer67 n) low (g67_1_ticket n)
      (by unfold buyer67 g67_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g67_1 ⟨1585641875727273052809665,2153693963075557766310747⟩ ⟨14270776881545457475286993,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g67_2 n) :=
    cheap (x:=buyer67 n) low (g67_2_ticket n)
      (by unfold buyer67 g67_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g67_2 ⟨22752227810116198398371983444642,30903154382632612361920641803529⟩ ⟨14270776881545457475286993,19383245667680019896796723⟩
    100 100 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b67 ⟨22752227810116198398371983444642,30903154382632612361920641803529⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b67) ⟨7584075936705399466123994481548,10301051460877537453973547267843⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b67 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer68 (n : ℕ) : ℕ := 1180464244241550480293266+6535570744850851880239104*n
private def b68 : Form := ⟨1180464244241550480293266,6535570744850851880239104⟩
private def g68_0 : Form := ⟨791302644546497669941374509745202,4381000474388760811572606277779456⟩
private theorem g68_0_ticket (n : ℕ) : Ticket (value g68_0 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_0) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_1 : Form := ⟨267366198679882855867585184490802,1480257207940189002013497322635264⟩
private theorem g68_1_ticket (n : ℕ) : Ticket (value g68_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_2 : Form := ⟨50131162252478035475171875000882,277548226488785437877530747994112⟩
private theorem g68_2_ticket (n : ℕ) : Ticket (value g68_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_3 : Form := ⟨180675964346104462693690497675826,1000301832637713093336811104632832⟩
private theorem g68_3_ticket (n : ℕ) : Ticket (value g68_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_4 : Form := ⟨75196743378717053212757840341810,416322339733178156816296121991168⟩
private theorem g68_4_ticket (n : ℕ) : Ticket (value g68_4 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g68_5 : Form := ⟨111276934389351234835505833462066,616078191710919489127397757812736⟩
private theorem g68_5_ticket (n : ℕ) : Ticket (value g68_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g68_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 68. -/
theorem pay68 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer68 n)) (budget : L*(buyer68 n) ≤ old (buyer68 n)) : Q P (buyer68 n) := by
  have paid0 : Q P (value g68_0 n) :=
    cheap (x:=buyer68 n) low (g68_0_ticket n)
      (by unfold buyer68 g68_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g68_0 ⟨620196939812720486813985709351,3433683820292512484657849089281⟩ ⟨1167009959360908335664703,6461081889226673298932241⟩
    107 107 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g68_1 n) :=
    cheap (x:=buyer68 n) low (g68_1_ticket n)
      (by unfold buyer68 g68_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g68_1 ⟨1167009959360908335664703,6461081889226673298932241⟩ ⟨389003319786969445221568,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g68_2 n) :=
    cheap (x:=buyer68 n) low (g68_2_ticket n)
      (by unfold buyer68 g68_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g68_2 ⟨1167009959360908335664694,6461081889226673298932241⟩ ⟨389003319786969445221568,2153693963075557766310747⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g68_3 n) :=
    cheap (x:=buyer68 n) low (g68_3_ticket n)
      (by unfold buyer68 g68_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g68_3 ⟨850750260374102176699561844,4710128697246244834921603689⟩ ⟨1167009959360908335664694,6461081889226673298932241⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g68_4 n) :=
    cheap (x:=buyer68 n) low (g68_4_ticket n)
      (by unfold buyer68 g68_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g68_4 ⟨3501029878082725006994111,19383245667680019896796723⟩ ⟨850750260374102176699561844,4710128697246244834921603689⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g68_5 n) :=
    cheap (x:=buyer68 n) low (g68_5_ticket n)
      (by unfold buyer68 g68_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g68_5 ⟨16745317374943453143977614152478,92709463147897837085761925410587⟩ ⟨3501029878082725006994111,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b68 ⟨16745317374943453143977614152478,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b68) ⟨620196939812720486813985709351,3433683820292512484657849089281⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b68 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer69 (n : ℕ) : ℕ := 1997410587347906965323154+6535570744850851880239104*n
private def b69 : Form := ⟨1997410587347906965323154,6535570744850851880239104⟩
private def g69_0 : Form := ⟨423645093794736384696968738858290,1386175931349568850536644955078656⟩
private theorem g69_0_ticket (n : ℕ) : Ticket (value g69_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g69_1 : Form := ⟨188286708353216170976430553188658,616078191710919489127397757812736⟩
private theorem g69_1_ticket (n : ℕ) : Ticket (value g69_1 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g69_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 69. -/
theorem pay69 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer69 n)) (budget : L*(buyer69 n) ≤ old (buyer69 n)) : Q P (buyer69 n) := by
  have paid0 : Q P (value g69_0 n) :=
    cheap (x:=buyer69 n) low (g69_0_ticket n)
      (by unfold buyer69 g69_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g69_0 ⟨9444666756143560926565951609601,30903154382632612361920641803529⟩ ⟨5923935586542727494093701,19383245667680019896796723⟩
    99 99 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g69_1 n) :=
    cheap (x:=buyer69 n) low (g69_1_ticket n)
      (by unfold buyer69 g69_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g69_1 ⟨85002000805292048339093564486404,278128389443693511257285776231761⟩ ⟨5923935586542727494093701,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b69 ⟨85002000805292048339093564486404,278128389443693511257285776231761⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b69) ⟨9444666756143560926565951609601,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b69 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer70 (n : ℕ) : ℕ := 4448249616666976420412818+6535570744850851880239104*n
private def b70 : Form := ⟨4448249616666976420412818,6535570744850851880239104⟩
private def g70_0 : Form := ⟨745450720435219518931919177910322,1095250118597190202893151569444864⟩
private theorem g70_0_ticket (n : ℕ) : Ticket (value g70_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_1 : Form := ⟨1700147479471836789725438606610994,2497934038399068940897776731947008⟩
private theorem g70_1_ticket (n : ℕ) : Ticket (value g70_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_2 : Form := ⟨4029979210599909427497335957054770,5921028831760756008053989290541056⟩
private theorem g70_2_ticket (n : ℕ) : Ticket (value g70_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_3 : Form := ⟨1511242203974966035311499814969650,2220385811910283503020245983952896⟩
private theorem g70_3_ticket (n : ℕ) : Ticket (value g70_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_4 : Form := ⟨717249717902181145665418239822130,1053815922449607209441249558790144⟩
private theorem g70_4_ticket (n : ℕ) : Ticket (value g70_4 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_4) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_5 : Form := ⟨302589724739982670827598319039026,444578592283428041483027157614592⟩
private theorem g70_5_ticket (n : ℕ) : Ticket (value g70_5 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_6 : Form := ⟨318777652400969398073519216765746,468362632199825426418333137240064⟩
private theorem g70_6_ticket (n : ℕ) : Ticket (value g70_6 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g70_7 : Form := ⟨419316030244810979399204712368434,616078191710919489127397757812736⟩
private theorem g70_7_ticket (n : ℕ) : Ticket (value g70_7 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g70_7) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 70. -/
theorem pay70 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer70 n)) (budget : L*(buyer70 n) ≤ old (buyer70 n)) : Q P (buyer70 n) := by
  have paid0 : Q P (value g70_0 n) :=
    cheap (x:=buyer70 n) low (g70_0_ticket n)
      (by unfold buyer70 g70_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g70_0 ⟨13192652711922734955392468,19383245667680019896796723⟩ ⟨7011116549876930187428730761975,10301051460877537453973547267843⟩
    105 105 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g70_1 n) :=
    cheap (x:=buyer70 n) low (g70_1_ticket n)
      (by unfold buyer70 g70_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g70_1 ⟨13192652711922734955392468,19383245667680019896796723⟩ ⟨1068604869665741531386789907,1570042899082081611640534563⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g70_2 n) :=
    cheap (x:=buyer70 n) low (g70_2_ticket n)
      (by unfold buyer70 g70_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g70_2 ⟨118733874407304614598532249,174449211009120179071170507⟩ ⟨1068604869665741531386789907,1570042899082081611640534563⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g70_3 n) :=
    cheap (x:=buyer70 n) low (g70_3_ticket n)
      (by unfold buyer70 g70_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g70_3 ⟨4397550903974244985130821,6461081889226673298932241⟩ ⟨118733874407304614598532249,174449211009120179071170507⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g70_4 n) :=
    cheap (x:=buyer70 n) low (g70_4_ticket n)
      (by unfold buyer70 g70_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g70_4 ⟨4397550903974244985130821,6461081889226673298932241⟩ ⟨356201623221913843795596053,523347633027360537213511521⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g70_5 n) :=
    cheap (x:=buyer70 n) low (g70_5_ticket n)
      (by unfold buyer70 g70_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g70_5 ⟨9617443826991673782481093397,14130386091738734504764811067⟩ ⟨356201623221913843795596053,523347633027360537213511521⟩
    72 72 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g70_6 n) :=
    cheap (x:=buyer70 n) low (g70_6_ticket n)
      (by unfold buyer70 g70_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g70_6 ⟨4397550903974244985130824,6461081889226673298932241⟩ ⟨9617443826991673782481093397,14130386091738734504764811067⟩
    80 80 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g70_7 n) :=
    cheap (x:=buyer70 n) low (g70_7_ticket n)
      (by unfold buyer70 g70_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g70_7 ⟨189300146846677115060575730573315,278128389443693511257285776231761⟩ ⟨4397550903974244985130824,6461081889226673298932241⟩
    101 101 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b70 ⟨189300146846677115060575730573315,278128389443693511257285776231761⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b70) ⟨7011116549876930187428730761975,10301051460877537453973547267843⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b70 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer71 (n : ℕ) : ℕ := 4856722788220154662927762+6535570744850851880239104*n
private def b71 : Form := ⟨4856722788220154662927762,6535570744850851880239104⟩
private def g71_0 : Form := ⟨813903852847543906612741151000626,1095250118597190202893151569444864⟩
private theorem g71_0_ticket (n : ℕ) : Ticket (value g71_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_1 : Form := ⟨2200021756292478339000355099117618,2960514415880378004026994645270528⟩
private theorem g71_1_ticket (n : ℕ) : Ticket (value g71_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g71_2 : Form := ⟨457820917226743447469667072231730,616078191710919489127397757812736⟩
private theorem g71_2_ticket (n : ℕ) : Ticket (value g71_2 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g71_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 71. -/
theorem pay71 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer71 n)) (budget : L*(buyer71 n) ≤ old (buyer71 n)) : Q P (buyer71 n) := by
  have paid0 : Q P (value g71_0 n) :=
    cheap (x:=buyer71 n) low (g71_0_ticket n)
      (by unfold buyer71 g71_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g71_0 ⟨4801368522050912066314088,6461081889226673298932241⟩ ⟨2551644088727258759434025822072,3433683820292512484657849089281⟩
    105 105 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g71_1 n) :=
    cheap (x:=buyer71 n) low (g71_1_ticket n)
      (by unfold buyer71 g71_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g71_1 ⟨4801368522050912066314088,6461081889226673298932241⟩ ⟨1600456174016970688771363,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g71_2 n) :=
    cheap (x:=buyer71 n) low (g71_2_ticket n)
      (by unfold buyer71 g71_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g71_2 ⟨68894390395635986504718697195934,92709463147897837085761925410587⟩ ⟨1600456174016970688771363,2153693963075557766310747⟩
    101 101 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b71 ⟨68894390395635986504718697195934,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b71) ⟨2551644088727258759434025822072,3433683820292512484657849089281⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b71 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths8
