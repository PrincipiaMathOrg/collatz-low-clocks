import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths28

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


abbrev buyer224 (n : ℕ) : ℕ := 73125403300510094719378+76588719666220920471552*n
private def b224 : Form := ⟨73125403300510094719378,76588719666220920471552⟩
private def g224_0 : Form := ⟨71804118811728696144877621810,75204857386586851700121796608⟩
private theorem g224_0_ticket (n : ℕ) : Ticket (value g224_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_1 : Form := ⟨7754844831666699183646839706162,8122124597751379983613154033664⟩
private theorem g224_1_ticket (n : ℕ) : Ticket (value g224_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_2 : Form := ⟨1552720243547522379879971965234,1626259139582727175063656726528⟩
private theorem g224_2_ticket (n : ℕ) : Ticket (value g224_2 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_2) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_3 : Form := ⟨43571803059680109542136443867698,45635421608216258453881315393536⟩
private theorem g224_3_ticket (n : ℕ) : Ticket (value g224_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:500579:19. -/
theorem pay224 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer224 n)) : Q P (buyer224 n) := by
  apply transfer inv low (by constructor <;> unfold buyer224 <;> omega) (by unfold buyer224; omega)
  intro budget
  have paid0 : Q P (value g224_0 n) :=
    cheap (x:=buyer224 n) low (g224_0_ticket n)
      (by unfold buyer224 g224_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g224_0 ⟨8462159013122890455023,8862938119652501095929⟩ ⟨2820719671040963485007,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g224_1 n) :=
    cheap (x:=buyer224 n) low (g224_1_ticket n)
      (by unfold buyer224 g224_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g224_1 ⟨2820719671040963485009,2954312706550833698643⟩ ⟨8462159013122890455023,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g224_2 n) :=
    cheap (x:=buyer224 n) low (g224_2_ticket n)
      (by unfold buyer224 g224_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g224_2 ⟨2820719671040963485009,2954312706550833698643⟩ ⟨6168913920566587141710029,6461081889226673298932241⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g224_3 n) :=
    cheap (x:=buyer224 n) low (g224_3_ticket n)
      (by unfold buyer224 g224_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g224_3 ⟨685434880062954126856700,717897987691852588770249⟩ ⟨6168913920566587141710029,6461081889226673298932241⟩
    102 102 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b224 ⟨685434880062954126856700,717897987691852588770249⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b224) ⟨2820719671040963485007,2954312706550833698643⟩
    57 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b224 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer225 (n : ℕ) : ℕ := 22564881333356440189330+153177439332441840943104*n
private def b225 : Form := ⟨22564881333356440189330,153177439332441840943104⟩
private def g225_0 : Form := ⟨4254175138102026206826646757170,28878665236449351052846769897472⟩
private theorem g225_0_ticket (n : ℕ) : Ticket (value g225_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g225_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g225_1 : Form := ⟨12762525414306078620479940265010,86635995709348053158540309692416⟩
private theorem g225_1_ticket (n : ℕ) : Ticket (value g225_1 n) := by
  let r := Row314JointInterior.b41472_3762[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g225_1) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g225_2 : Form := ⟨315124084303853793098265135154,2139160387885137115025686659072⟩
private theorem g225_2_ticket (n : ℕ) : Ticket (value g225_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g225_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:154467:20. -/
theorem pay225 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer225 n)) : Q P (buyer225 n) := by
  apply transfer inv low (by constructor <;> unfold buyer225 <;> omega) (by unfold buyer225; omega)
  intro budget
  have paid0 : Q P (value g225_0 n) :=
    cheap (x:=buyer225 n) low (g225_0_ticket n)
      (by unfold buyer225 g225_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g225_0 ⟨11750557590319698127853,79766443076872509863361⟩ ⟨8566156483343059935204026,58149737003040059690390169⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g225_1 n) :=
    cheap (x:=buyer225 n) low (g225_1_ticket n)
      (by unfold buyer225 g225_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g225_1 ⟨8566156483343059935204026,58149737003040059690390169⟩ ⟨105755018312877283150667,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g225_2 n) :=
    cheap (x:=buyer225 n) low (g225_2_ticket n)
      (by unfold buyer225 g225_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g225_2 ⟨105755018312877283150667,717897987691852588770249⟩ ⟨951795164815895548356026,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b225 ⟨951795164815895548356026,6461081889226673298932241⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b225) ⟨11750557590319698127853,79766443076872509863361⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b225 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer226 (n : ℕ) : ℕ := 34831043467399634483602+153177439332441840943104*n
private def b226 : Form := ⟨34831043467399634483602,153177439332441840943104⟩
private def g226_0 : Form := ⟨9850086754109357844908156165938,43317997854674026579270154846208⟩
private theorem g226_0_ticket (n : ℕ) : Ticket (value g226_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g226_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:238435:20. -/
theorem pay226 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer226 n)) : Q P (buyer226 n) := by
  apply transfer inv low (by constructor <;> unfold buyer226 <;> omega) (by unfold buyer226; omega)
  intro budget
  have paid0 : Q P (value g226_0 n) :=
    cheap (x:=buyer226 n) low (g226_0_ticket n)
      (by unfold buyer226 g226_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g226_0 ⟨163242943108513916235788,717897987691852588770249⟩ ⟨6046034929944959860586,26588814358957503287787⟩
    94 94 0 0 n (by decide +kernel) paid0
  have lo := Row314DyadicAnchor.contact inv b226 ⟨163242943108513916235788,717897987691852588770249⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b226) ⟨6046034929944959860586,26588814358957503287787⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b226 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm).symm.trans hi.symm)


abbrev buyer227 (n : ℕ) : ℕ := 44404633425677249542546+153177439332441840943104*n
private def b227 : Form := ⟨44404633425677249542546,153177439332441840943104⟩
private def g227_0 : Form := ⟨2790547026672552112469403329842,9626221745483117017615589965824⟩
private theorem g227_0_ticket (n : ℕ) : Ticket (value g227_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g227_1 : Form := ⟨11919778022134514589785771986738,41118255776116361167041592295424⟩
private theorem g227_1_ticket (n : ℕ) : Ticket (value g227_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g227_2 : Form := ⟨26458519956599012621930950595122,91270843216432516907762630787072⟩
private theorem g227_2_ticket (n : ℕ) : Ticket (value g227_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:303971:20. -/
theorem pay227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer227 n)) : Q P (buyer227 n) := by
  apply transfer inv low (by constructor <;> unfold buyer227 <;> omega) (by unfold buyer227; omega)
  intro budget
  have paid0 : Q P (value g227_0 n) :=
    cheap (x:=buyer227 n) low (g227_0_ticket n)
      (by unfold buyer227 g227_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g227_0 ⟨69370522446418234344647,239299329230617529590083⟩ ⟨69370522446418234344641,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g227_1 n) :=
    cheap (x:=buyer227 n) low (g227_1_ticket n)
      (by unfold buyer227 g227_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g227_1 ⟨5619012318159876981915658,19383245667680019896796723⟩ ⟨69370522446418234344641,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g227_2 n) :=
    cheap (x:=buyer227 n) low (g227_2_ticket n)
      (by unfold buyer227 g227_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g227_2 ⟨208111567339254703033928,717897987691852588770249⟩ ⟨5619012318159876981915658,19383245667680019896796723⟩
    103 103 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b227 ⟨208111567339254703033928,717897987691852588770249⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b227) ⟨69370522446418234344647,239299329230617529590083⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b227 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer228 (n : ℕ) : ℕ := 59213780392387935336850+153177439332441840943104*n
private def b228 : Form := ⟨59213780392387935336850,153177439332441840943104⟩
private def g228_0 : Form := ⟨58143861512993193785285186098,150409714773173703400243593216⟩
private theorem g228_0_ticket (n : ℕ) : Ticket (value g228_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g228_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g228_1 : Form := ⟨26461917417468902416059768910642,68453132412324387680821973090304⟩
private theorem g228_1_ticket (n : ℕ) : Ticket (value g228_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g228_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g228_2 : Form := ⟨21193437521486019134737359177778,54824341034821814889388789727232⟩
private theorem g228_2_ticket (n : ℕ) : Ticket (value g228_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g228_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g228_3 : Form := ⟨14128958347657346089824950831410,36549560689881209926259193151488⟩
private theorem g228_3_ticket (n : ℕ) : Ticket (value g228_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g228_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g228_4 : Form := ⟨826934919295903200501871806514,2139160387885137115025686659072⟩
private theorem g228_4_ticket (n : ℕ) : Ticket (value g228_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g228_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:405347:20. -/
theorem pay228 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer228 n)) : Q P (buyer228 n) := by
  apply transfer inv low (by constructor <;> unfold buyer228 <;> omega) (by unfold buyer228; omega)
  intro budget
  have paid0 : Q P (value g228_0 n) :=
    cheap (x:=buyer228 n) low (g228_0_ticket n)
      (by unfold buyer228 g228_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g228_0 ⟨3426144696866442686572,8862938119652501095929⟩ ⟨832553161338545572836908,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g228_1 n) :=
    cheap (x:=buyer228 n) low (g228_1_ticket n)
      (by unfold buyer228 g228_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g228_1 ⟨3426144696866442686572,8862938119652501095929⟩ ⟨2497659484015636718510669,6461081889226673298932241⟩
    101 101 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g228_2 n) :=
    cheap (x:=buyer228 n) low (g228_2_ticket n)
      (by unfold buyer228 g228_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g228_2 ⟨2497659484015636718510669,6461081889226673298932241⟩ ⟨277517720446181857612298,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g228_3 n) :=
    cheap (x:=buyer228 n) low (g228_3_ticket n)
      (by unfold buyer228 g228_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g228_3 ⟨92505906815393952537434,239299329230617529590083⟩ ⟨277517720446181857612298,717897987691852588770249⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g228_4 n) :=
    cheap (x:=buyer228 n) low (g228_4_ticket n)
      (by unfold buyer228 g228_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g228_4 ⟨92505906815393952537434,239299329230617529590083⟩ ⟨2497659484015636718510713,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b228 ⟨2497659484015636718510713,6461081889226673298932241⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b228) ⟨832553161338545572836908,2153693963075557766310747⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b228 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4))))).symm.trans hi.symm)


abbrev buyer229 (n : ℕ) : ℕ := 63551813342232479660434+153177439332441840943104*n
private def b229 : Form := ⟨63551813342232479660434,153177439332441840943104⟩
private def g229_0 : Form := ⟨842447407118472085711922958898,2030531149437844995903288508416⟩
private theorem g229_0_ticket (n : ℕ) : Ticket (value g229_0 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g229_0) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g229_1 : Form := ⟨887516609968431497704738539826,2139160387885137115025686659072⟩
private theorem g229_1_ticket (n : ℕ) : Ticket (value g229_1 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g229_1) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:435043:20. -/
theorem pay229 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer229 n)) : Q P (buyer229 n) := by
  apply transfer inv low (by constructor <;> unfold buyer229 <;> omega) (by unfold buyer229; omega)
  intro budget
  have paid0 : Q P (value g229_0 n) :=
    cheap (x:=buyer229 n) low (g229_0_ticket n)
      (by unfold buyer229 g229_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g229_0 ⟨893546447402208829890608,2153693963075557766310747⟩ ⟨3677145874083163909015,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g229_1 n) :=
    cheap (x:=buyer229 n) low (g229_1_ticket n)
      (by unfold buyer229 g229_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g229_1 ⟨99282938600245425543403,239299329230617529590083⟩ ⟨893546447402208829890608,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b229 ⟨99282938600245425543403,239299329230617529590083⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b229) ⟨3677145874083163909015,8862938119652501095929⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b229 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer230 (n : ℕ) : ℕ := 70432831124744515484050+153177439332441840943104*n
private def b230 : Form := ⟨70432831124744515484050,153177439332441840943104⟩
private def g230_0 : Form := ⟨19918137036738672616261961686834,43317997854674026579270154846208⟩
private theorem g230_0_ticket (n : ℕ) : Ticket (value g230_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g230_1 : Form := ⟨5901670233107754849262800299314,12834962327310822690154119954432⟩
private theorem g230_1_ticket (n : ℕ) : Ticket (value g230_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g230_2 : Form := ⟨21270002782884510259650789729586,46258037748130906312921791332352⟩
private theorem g230_2_ticket (n : ℕ) : Ticket (value g230_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g230_3 : Form := ⟨29877205555108008924392792332594,64976996782011039868905232269312⟩
private theorem g230_3_ticket (n : ℕ) : Ticket (value g230_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g230_4 : Form := ⟨23606680932431019397051097075506,51339849309243290760616479817728⟩
private theorem g230_4_ticket (n : ℕ) : Ticket (value g230_4 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g230_5 : Form := ⟨983611705517959141543792216114,2139160387885137115025686659072⟩
private theorem g230_5_ticket (n : ℕ) : Ticket (value g230_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:482147:20. -/
theorem pay230 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer230 n)) : Q P (buyer230 n) := by
  apply transfer inv low (by constructor <;> unfold buyer230 <;> omega) (by unfold buyer230; omega)
  intro budget
  have paid0 : Q P (value g230_0 n) :=
    cheap (x:=buyer230 n) low (g230_0_ticket n)
      (by unfold buyer230 g230_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g230_0 ⟨990294418399743651424121,2153693963075557766310747⟩ ⟨12225857017280785820051,26588814358957503287787⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g230_1 n) :=
    cheap (x:=buyer230 n) low (g230_1_ticket n)
      (by unfold buyer230 g230_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g230_1 ⟨12225857017280785820054,26588814358957503287787⟩ ⟨990294418399743651424121,2153693963075557766310747⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g230_2 n) :=
    cheap (x:=buyer230 n) low (g230_2_ticket n)
      (by unfold buyer230 g230_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g230_2 ⟨110032713155527072380457,239299329230617529590083⟩ ⟨12225857017280785820054,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g230_3 n) :=
    cheap (x:=buyer230 n) low (g230_3_ticket n)
      (by unfold buyer230 g230_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g230_3 ⟨990294418399743651424108,2153693963075557766310747⟩ ⟨110032713155527072380457,239299329230617529590083⟩
    93 93 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g230_4 n) :=
    cheap (x:=buyer230 n) low (g230_4_ticket n)
      (by unfold buyer230 g230_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g230_4 ⟨990294418399743651424108,2153693963075557766310747⟩ ⟨330098139466581217141370,717897987691852588770249⟩
    99 99 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g230_5 n) :=
    cheap (x:=buyer230 n) low (g230_5_ticket n)
      (by unfold buyer230 g230_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g230_5 ⟨330098139466581217141370,717897987691852588770249⟩ ⟨8912649765597692862817054,19383245667680019896796723⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b230 ⟨8912649765597692862817054,19383245667680019896796723⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b230) ⟨12225857017280785820051,26588814358957503287787⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b230 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer231 (n : ℕ) : ℕ := 82698993258787709778322+153177439332441840943104*n
private def b231 : Form := ⟨82698993258787709778322,153177439332441840943104⟩
private def g231_0 : Form := ⟨23386961083694991150930079555378,43317997854674026579270154846208⟩
private theorem g231_0_ticket (n : ℕ) : Ticket (value g231_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g231_1 : Form := ⟨27717879802897767289991162586418,51339849309243290760616479817728⟩
private theorem g231_1_ticket (n : ℕ) : Ticket (value g231_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g231_2 : Form := ⟨1154911658454073637082958530610,2139160387885137115025686659072⟩
private theorem g231_2_ticket (n : ℕ) : Ticket (value g231_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:566115:20. -/
theorem pay231 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer231 n)) : Q P (buyer231 n) := by
  apply transfer inv low (by constructor <;> unfold buyer231 <;> omega) (by unfold buyer231; omega)
  intro budget
  have paid0 : Q P (value g231_0 n) :=
    cheap (x:=buyer231 n) low (g231_0_ticket n)
      (by unfold buyer231 g231_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g231_0 ⟨129195354754072616742164,239299329230617529590083⟩ ⟨43065118251357538914056,79766443076872509863361⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g231_1 n) :=
    cheap (x:=buyer231 n) low (g231_1_ticket n)
      (by unfold buyer231 g231_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g231_1 ⟨387586064262217850226488,717897987691852588770249⟩ ⟨129195354754072616742164,239299329230617529590083⟩
    99 99 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g231_2 n) :=
    cheap (x:=buyer231 n) low (g231_2_ticket n)
      (by unfold buyer231 g231_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g231_2 ⟨387586064262217850226488,717897987691852588770249⟩ ⟨1162758192786653550679471,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b231 ⟨1162758192786653550679471,2153693963075557766310747⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b231) ⟨43065118251357538914056,79766443076872509863361⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b231 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths28
