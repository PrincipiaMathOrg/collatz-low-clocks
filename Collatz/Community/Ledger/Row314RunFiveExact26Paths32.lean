import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths32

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


abbrev buyer256 (n : ℕ) : ℕ := 2281932111486873594100114+4901678058638138910179328*n
private def b256 : Form := ⟨2281932111486873594100114,4901678058638138910179328⟩
private def g256_0 : Form := ⟨382412877667315514876725662880306,821437588947892652169863677083648⟩
private theorem g256_0_ticket (n : ℕ) : Ticket (value g256_0 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_0) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g256_1 : Form := ⟨483991298297696198515855537359154,1039631948512176637902483716308992⟩
private theorem g256_1_ticket (n : ℕ) : Ticket (value g256_1 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_1) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g256_2 : Form := ⟨612551486908021751246629656317746,1315784184835723557345330953453568⟩
private theorem g256_2_ticket (n : ℕ) : Ticket (value g256_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g256_3 : Form := ⟨1359690231706010719561690160861746,2920666982925840541048404185186304⟩
private theorem g256_3_ticket (n : ℕ) : Ticket (value g256_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g256_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:15620963:25. -/
theorem pay256 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer256 n)) : Q P (buyer256 n) := by
  apply transfer inv low (by constructor <;> unfold buyer256 <;> omega) (by unfold buyer256; omega)
  intro budget
  have paid0 : Q P (value g256_0 n) :=
    cheap (x:=buyer256 n) low (g256_0_ticket n)
      (by unfold buyer256 g256_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g256_0 ⟨1002632844071972153204236,2153693963075557766310747⟩ ⟨3007898532215916459612704,6461081889226673298932241⟩
    103 103 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g256_1 n) :=
    cheap (x:=buyer256 n) low (g256_1_ticket n)
      (by unfold buyer256 g256_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g256_1 ⟨9023695596647749378838110,19383245667680019896796723⟩ ⟨3007898532215916459612704,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g256_2 n) :=
    cheap (x:=buyer256 n) low (g256_2_ticket n)
      (by unfold buyer256 g256_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g256_2 ⟨81213260369829744409542944,174449211009120179071170507⟩ ⟨9023695596647749378838110,19383245667680019896796723⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g256_3 n) :=
    cheap (x:=buyer256 n) low (g256_3_ticket n)
      (by unfold buyer256 g256_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g256_3 ⟨730919343328467699685887476,1570042899082081611640534563⟩ ⟨81213260369829744409542944,174449211009120179071170507⟩
    108 108 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b256 ⟨730919343328467699685887476,1570042899082081611640534563⟩
    63 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b256) ⟨1002632844071972153204236,2153693963075557766310747⟩
    63 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b256 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer257 (n : ℕ) : ℕ := 4732771140805943049189778+9803356117276277820358656*n
private def b257 : Form := ⟨4732771140805943049189778,9803356117276277820358656⟩
private def g257_0 : Form := ⟨4647255891452706099384709583410,9626221745483117017615589965824⟩
private theorem g257_0_ticket (n : ℕ) : Ticket (value g257_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g257_1 : Form := ⟨1410011861584465495042945564428082,2920666982925840541048404185186304⟩
private theorem g257_1_ticket (n : ℕ) : Ticket (value g257_1 n) := by
  let r := Row314JointInterior.b41472_30052[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_1) (r:=r) .b41472_30052Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g257_2 : Form := ⟨4758790032847571045769941279945266,9857251067374711826038364125003776⟩
private theorem g257_2_ticket (n : ℕ) : Ticket (value g257_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g257_3 : Form := ⟨1003807272553784517467097395513650,2079263897024353275804967432617984⟩
private theorem g257_3_ticket (n : ℕ) : Ticket (value g257_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g257_4 : Form := ⟨1270443579325883529919295133044530,2631568369671447114690661906907136⟩
private theorem g257_4_ticket (n : ℕ) : Ticket (value g257_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g257_5 : Form := ⟨2820023723168930990085892253454898,5841333965851681082096808370372608⟩
private theorem g257_5_ticket (n : ℕ) : Ticket (value g257_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g257_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:32398179:26. -/
theorem pay257 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer257 n)) : Q P (buyer257 n) := by
  apply transfer inv low (by constructor <;> unfold buyer257 <;> omega) (by unfold buyer257; omega)
  intro budget
  have paid0 : Q P (value g257_0 n) :=
    cheap (x:=buyer257 n) low (g257_0_ticket n)
      (by unfold buyer257 g257_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g257_0 ⟨1039739912804875518179810,2153693963075557766310747⟩ ⟨9357659215243879663618244,19383245667680019896796723⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g257_1 n) :=
    cheap (x:=buyer257 n) low (g257_1_ticket n)
      (by unfold buyer257 g257_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g257_1 ⟨1039739912804875518179810,2153693963075557766310747⟩ ⟨28072977645731638990854689,58149737003040059690390169⟩
    108 108 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g257_2 n) :=
    cheap (x:=buyer257 n) low (g257_2_ticket n)
      (by unfold buyer257 g257_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g257_2 ⟨28072977645731638990854689,58149737003040059690390169⟩ ⟨1039739912804875518179804,2153693963075557766310747⟩
    105 105 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g257_3 n) :=
    cheap (x:=buyer257 n) low (g257_3_ticket n)
      (by unfold buyer257 g257_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g257_3 ⟨84218932937194916972564123,174449211009120179071170507⟩ ⟨1039739912804875518179804,2153693963075557766310747⟩
    98 98 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g257_4 n) :=
    cheap (x:=buyer257 n) low (g257_4_ticket n)
      (by unfold buyer257 g257_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g257_4 ⟨84218932937194916972564099,174449211009120179071170507⟩ ⟨84218932937194916972564123,174449211009120179071170507⟩
    92 92 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g257_5 n) :=
    cheap (x:=buyer257 n) low (g257_5_ticket n)
      (by unfold buyer257 g257_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g257_5 ⟨757970396434754252753077379,1570042899082081611640534563⟩ ⟨84218932937194916972564099,174449211009120179071170507⟩
    109 109 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b257 ⟨757970396434754252753077379,1570042899082081611640534563⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b257) ⟨9357659215243879663618244,19383245667680019896796723⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b257 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer258 (n : ℕ) : ℕ := 9634449199444081959369106+9803356117276277820358656*n
private def b258 : Form := ⟨9634449199444081959369106,9803356117276277820358656⟩
private def g258_0 : Form := ⟨1816390418725298804772961457823538,1848234575132758467382193273438208⟩
private theorem g258_0_ticket (n : ℕ) : Ticket (value g258_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g258_1 : Form := ⟨5449171256175896414318884373464114,5544703725398275402146579820314624⟩
private theorem g258_1_ticket (n : ℕ) : Ticket (value g258_1 n) := by
  let r := Row314JointInterior.b41472_3762[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_1) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g258_2 : Form := ⟨134547438424096207760960102991922,136906264824648775361643946180608⟩
private theorem g258_2_ticket (n : ℕ) : Ticket (value g258_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g258_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:65952611:26. -/
theorem pay258 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer258 n)) : Q P (buyer258 n) := by
  apply transfer inv low (by constructor <;> unfold buyer258 <;> omega) (by unfold buyer258; omega)
  intro budget
  have paid0 : Q P (value g258_0 n) :=
    cheap (x:=buyer258 n) low (g258_0_ticket n)
      (by unfold buyer258 g258_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g258_0 ⟨6349760683027963204005535,6461081889226673298932241⟩ ⟨4628975537927385175720033718,4710128697246244834921603689⟩
    101 101 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g258_1 n) :=
    cheap (x:=buyer258 n) low (g258_1_ticket n)
      (by unfold buyer258 g258_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g258_1 ⟨4628975537927385175720033718,4710128697246244834921603689⟩ ⟨514330615325265019524448193,523347633027360537213511521⟩
    101 101 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g258_2 n) :=
    cheap (x:=buyer258 n) low (g258_2_ticket n)
      (by unfold buyer258 g258_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g258_2 ⟨514330615325265019524448193,523347633027360537213511521⟩ ⟨514330615325265019524448220,523347633027360537213511521⟩
    102 102 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b258 ⟨514330615325265019524448220,523347633027360537213511521⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b258) ⟨6349760683027963204005535,6461081889226673298932241⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b258 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths32
