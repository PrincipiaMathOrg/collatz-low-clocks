import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths29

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


abbrev buyer232 (n : ℕ) : ℕ := 94427575878572151273874+153177439332441840943104*n
private def b232 : Form := ⟨94427575878572151273874,153177439332441840943104⟩
private def g232_0 : Form := ⟨53407519373040442060611143897650,86635995709348053158540309692416⟩
private theorem g232_0_ticket (n : ℕ) : Ticket (value g232_0 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_0) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_1 : Form := ⟨5346782449440282293085766718002,8673382077774544933672835874816⟩
private theorem g232_1_ticket (n : ℕ) : Ticket (value g232_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_2 : Form := ⟨469402025739613260298333359922,761449181039191873463733190656⟩
private theorem g232_2_ticket (n : ℕ) : Ticket (value g232_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g232_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨4144969037193839287742,6723838214867131564032⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g232_3 : Form := ⟨25347709389939116056109993152306,41118255776116361167041592295424⟩
private theorem g232_3_ticket (n : ℕ) : Ticket (value g232_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g232_4 : Form := ⟨56264711767482934845745889317426,91270843216432516907762630787072⟩
private theorem g232_4_ticket (n : ℕ) : Ticket (value g232_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g232_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:646403:20. -/
theorem pay232 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer232 n)) : Q P (buyer232 n) := by
  apply transfer inv low (by constructor <;> unfold buyer232 <;> omega) (by unfold buyer232; omega)
  intro budget
  have paid0 : Q P (value g232_0 n) :=
    cheap (x:=buyer232 n) low (g232_0_ticket n)
      (by unfold buyer232 g232_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g232_0 ⟨442554510646460347334165,717897987691852588770249⟩ ⟨5463635933906917868324,8862938119652501095929⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g232_1 n) :=
    cheap (x:=buyer232 n) low (g232_1_ticket n)
      (by unfold buyer232 g232_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g232_1 ⟨442554510646460347334165,717897987691852588770249⟩ ⟨49172723405162260814908,79766443076872509863361⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g232_2 n) :=
    cheap (x:=buyer232 n) low (g232_2_ticket n)
      (by unfold buyer232 g232_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g232_2 ⟨1327663531939381042002488,2153693963075557766310747⟩ ⟨49172723405162260814908,79766443076872509863361⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g232_3 n) :=
    cheap (x:=buyer232 n) low (g232_3_ticket n)
      (by unfold buyer232 g232_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g232_3 ⟨967866714783808779619804538,1570042899082081611640534563⟩ ⟨1327663531939381042002488,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g232_4 n) :=
    cheap (x:=buyer232 n) low (g232_4_ticket n)
      (by unfold buyer232 g232_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g232_4 ⟨35846915362363288134068003,58149737003040059690390169⟩ ⟨967866714783808779619804538,1570042899082081611640534563⟩
    103 103 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b232 ⟨35846915362363288134068003,58149737003040059690390169⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b232) ⟨5463635933906917868324,8862938119652501095929⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b232 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer233 (n : ℕ) : ℕ := 111419763133620554955154+153177439332441840943104*n
private def b233 : Form := ⟨111419763133620554955154,153177439332441840943104⟩
private def g233_0 : Form := ⟨31509085681446371134543233589042,43317997854674026579270154846208⟩
private theorem g233_0_ticket (n : ℕ) : Ticket (value g233_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_1 : Form := ⟨33194756931894119384539381458226,45635421608216258453881315393536⟩
private theorem g233_1_ticket (n : ℕ) : Ticket (value g233_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_2 : Form := ⟨350496268642797921098024202802,481854559876363607426268659712⟩
private theorem g233_2_ticket (n : ℕ) : Ticket (value g233_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_3 : Form := ⟨69233830843021811574918361138,95181147629898984182966648832⟩
private theorem g233_3_ticket (n : ℕ) : Ticket (value g233_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_4 : Form := ⟨9336025387095221076901051011634,12834962327310822690154119954432⟩
private theorem g233_4_ticket (n : ℕ) : Ticket (value g233_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_5 : Form := ⟨29909014924185422600366468615986,41118255776116361167041592295424⟩
private theorem g233_5_ticket (n : ℕ) : Ticket (value g233_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g233_6 : Form := ⟨66389513863788238769077101564466,91270843216432516907762630787072⟩
private theorem g233_6_ticket (n : ℕ) : Ticket (value g233_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g233_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:762723:20. -/
theorem pay233 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer233 n)) : Q P (buyer233 n) := by
  apply transfer inv low (by constructor <;> unfold buyer233 <;> omega) (by unfold buyer233; omega)
  intro budget
  have paid0 : Q P (value g233_0 n) :=
    cheap (x:=buyer233 n) low (g233_0_ticket n)
      (by unfold buyer233 g233_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g233_0 ⟨1566575810863320631862738,2153693963075557766310747⟩ ⟨6446814036474570501493,8862938119652501095929⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g233_1 n) :=
    cheap (x:=buyer233 n) low (g233_1_ticket n)
      (by unfold buyer233 g233_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g233_1 ⟨58021326328271134513435,79766443076872509863361⟩ ⟨1566575810863320631862738,2153693963075557766310747⟩
    102 102 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g233_2 n) :=
    cheap (x:=buyer233 n) low (g233_2_ticket n)
      (by unfold buyer233 g233_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g233_2 ⟨4699727432589961895587805,6461081889226673298932241⟩ ⟨58021326328271134513435,79766443076872509863361⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g233_3 n) :=
    cheap (x:=buyer233 n) low (g233_3_ticket n)
      (by unfold buyer233 g233_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g233_3 ⟨6446814036474570501496,8862938119652501095929⟩ ⟨4699727432589961895587805,6461081889226673298932241⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g233_4 n) :=
    cheap (x:=buyer233 n) low (g233_4_ticket n)
      (by unfold buyer233 g233_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g233_4 ⟨19340442109423711504478,26588814358957503287787⟩ ⟨6446814036474570501496,8862938119652501095929⟩
    97 97 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g233_5 n) :=
    cheap (x:=buyer233 n) low (g233_5_ticket n)
      (by unfold buyer233 g233_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g233_5 ⟨42297546893309657060292674,58149737003040059690390169⟩ ⟨19340442109423711504478,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g233_6 n) :=
    cheap (x:=buyer233 n) low (g233_6_ticket n)
      (by unfold buyer233 g233_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g233_6 ⟨174063978984813403540304,239299329230617529590083⟩ ⟨42297546893309657060292674,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b233 ⟨174063978984813403540304,239299329230617529590083⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b233) ⟨6446814036474570501493,8862938119652501095929⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b233 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer234 (n : ℕ) : ℕ := 120993353091898170014098+153177439332441840943104*n
private def b234 : Form := ⟨120993353091898170014098,153177439332441840943104⟩
private def g234_0 : Form := ⟨118807154678345478457453744690,150409714773173703400243593216⟩
private theorem g234_0_ticket (n : ℕ) : Ticket (value g234_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_1 : Form := ⟨30414631597656442485108210010162,38504886981932468070462359863296⟩
private theorem g234_1_ticket (n : ℕ) : Ticket (value g234_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_2 : Form := ⟨8119726477548173793326692901170,10279563944029090291760398073856⟩
private theorem g234_2_ticket (n : ℕ) : Ticket (value g234_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_3 : Form := ⟨6415586352630655836702572169010,8122124597751379983613154033664⟩
private theorem g234_3_ticket (n : ℕ) : Ticket (value g234_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_4 : Form := ⟨48718358865289042759960149046834,61677383664174541750562388443136⟩
private theorem g234_4_ticket (n : ℕ) : Ticket (value g234_4 n) := by
  let r := Row314JointInterior.b41472_23218[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_4) (r:=r) .b41472_23218Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_5 : Form := ⟨32478905910192695173306568134450,41118255776116361167041592295424⟩
private theorem g234_5_ticket (n : ℕ) : Ticket (value g234_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g234_6 : Form := ⟨72093941564815271075812265988658,91270843216432516907762630787072⟩
private theorem g234_6_ticket (n : ℕ) : Ticket (value g234_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g234_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:828259:20. -/
theorem pay234 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer234 n)) : Q P (buyer234 n) := by
  apply transfer inv low (by constructor <;> unfold buyer234 <;> omega) (by unfold buyer234; omega)
  intro budget
  have paid0 : Q P (value g234_0 n) :=
    cheap (x:=buyer234 n) low (g234_0_ticket n)
      (by unfold buyer234 g234_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g234_0 ⟨7000747668952851819989,8862938119652501095929⟩ ⟨63006729020575666379896,79766443076872509863361⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g234_1 n) :=
    cheap (x:=buyer234 n) low (g234_1_ticket n)
      (by unfold buyer234 g234_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g234_1 ⟨7000747668952851819989,8862938119652501095929⟩ ⟨21002243006858555459974,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g234_2 n) :=
    cheap (x:=buyer234 n) low (g234_2_ticket n)
      (by unfold buyer234 g234_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g234_2 ⟨1701181683555542992257124,2153693963075557766310747⟩ ⟨21002243006858555459974,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g234_3 n) :=
    cheap (x:=buyer234 n) low (g234_3_ticket n)
      (by unfold buyer234 g234_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g234_3 ⟨21002243006858555459965,26588814358957503287787⟩ ⟨1701181683555542992257124,2153693963075557766310747⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g234_4 n) :=
    cheap (x:=buyer234 n) low (g234_4_ticket n)
      (by unfold buyer234 g234_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g234_4 ⟨63006729020575666379894,79766443076872509863361⟩ ⟨21002243006858555459965,26588814358957503287787⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g234_5 n) :=
    cheap (x:=buyer234 n) low (g234_5_ticket n)
      (by unfold buyer234 g234_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g234_5 ⟨45931905455999660790942059,58149737003040059690390169⟩ ⟨63006729020575666379894,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g234_6 n) :=
    cheap (x:=buyer234 n) low (g234_6_ticket n)
      (by unfold buyer234 g234_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g234_6 ⟨1701181683555542992257158,2153693963075557766310747⟩ ⟨45931905455999660790942059,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b234 ⟨1701181683555542992257158,2153693963075557766310747⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b234) ⟨63006729020575666379896,79766443076872509863361⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b234 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer235 (n : ℕ) : ℕ := 135802500058608855808402+153177439332441840943104*n
private def b235 : Form := ⟨135802500058608855808402,153177439332441840943104⟩
private def g235_0 : Form := ⟨133348718899580045485406982706,150409714773173703400243593216⟩
private theorem g235_0_ticket (n : ℕ) : Ticket (value g235_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_1 : Form := ⟨60688483623631096256470755455794,68453132412324387680821973090304⟩
private theorem g235_1_ticket (n : ℕ) : Ticket (value g235_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_2 : Form := ⟨48605608038896926579431754041394,54824341034821814889388789727232⟩
private theorem g235_2_ticket (n : ℕ) : Ticket (value g235_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_3 : Form := ⟨36454206029172694934573284577074,41118255776116361167041592295424⟩
private theorem g235_3_ticket (n : ℕ) : Ticket (value g235_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g235_4 : Form := ⟨80917978164841461675293223457330,91270843216432516907762630787072⟩
private theorem g235_4_ticket (n : ℕ) : Ticket (value g235_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g235_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:929635:20. -/
theorem pay235 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer235 n)) : Q P (buyer235 n) := by
  apply transfer inv low (by constructor <;> unfold buyer235 <;> omega) (by unfold buyer235; omega)
  intro budget
  have paid0 : Q P (value g235_0 n) :=
    cheap (x:=buyer235 n) low (g235_0_ticket n)
      (by unfold buyer235 g235_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g235_0 ⟨23572841270078079703610,26588814358957503287787⟩ ⟨636466714292108151997427,717897987691852588770249⟩
    89 89 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g235_1 n) :=
    cheap (x:=buyer235 n) low (g235_1_ticket n)
      (by unfold buyer235 g235_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g235_1 ⟨23572841270078079703610,26588814358957503287787⟩ ⟨17184601285886920103930369,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g235_2 n) :=
    cheap (x:=buyer235 n) low (g235_2_ticket n)
      (by unfold buyer235 g235_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g235_2 ⟨17184601285886920103930369,19383245667680019896796723⟩ ⟨212155571430702717332474,239299329230617529590083⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g235_3 n) :=
    cheap (x:=buyer235 n) low (g235_3_ticket n)
      (by unfold buyer235 g235_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g235_3 ⟨17184601285886920103930110,19383245667680019896796723⟩ ⟨212155571430702717332474,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g235_4 n) :=
    cheap (x:=buyer235 n) low (g235_4_ticket n)
      (by unfold buyer235 g235_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g235_4 ⟨17184601285886920103930501,19383245667680019896796723⟩ ⟨17184601285886920103930110,19383245667680019896796723⟩
    103 103 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b235 ⟨17184601285886920103930501,19383245667680019896796723⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b235) ⟨636466714292108151997427,717897987691852588770249⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b235 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer236 (n : ℕ) : ℕ := 140140533008453400131986+153177439332441840943104*n
private def b236 : Form := ⟨140140533008453400131986,153177439332441840943104⟩
private def g236_0 : Form := ⟨39631210279197751118156387622706,43317997854674026579270154846208⟩
private theorem g236_0_ticket (n : ℕ) : Ticket (value g236_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g236_1 : Form := ⟨11742580823466000331305593169202,12834962327310822690154119954432⟩
private theorem g236_1_ticket (n : ℕ) : Ticket (value g236_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g236_2 : Form := ⟨42321023867483145359085901800754,46258037748130906312921791332352⟩
private theorem g236_2_ticket (n : ℕ) : Ticket (value g236_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g236_3 : Form := ⟨1957096803911000055217591027762,2139160387885137115025686659072⟩
private theorem g236_3_ticket (n : ℕ) : Ticket (value g236_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g236_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:959331:20. -/
theorem pay236 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer236 n)) : Q P (buyer236 n) := by
  apply transfer inv low (by constructor <;> unfold buyer236 <;> omega) (by unfold buyer236; omega)
  intro budget
  have paid0 : Q P (value g236_0 n) :=
    cheap (x:=buyer236 n) low (g236_0_ticket n)
      (by unfold buyer236 g236_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g236_0 ⟨1970393428939987713046004,2153693963075557766310747⟩ ⟨24325844801728243370939,26588814358957503287787⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g236_1 n) :=
    cheap (x:=buyer236 n) low (g236_1_ticket n)
      (by unfold buyer236 g236_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g236_1 ⟨2702871644636471485660,2954312706550833698643⟩ ⟨1970393428939987713046004,2153693963075557766310747⟩
    97 97 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g236_2 n) :=
    cheap (x:=buyer236 n) low (g236_2_ticket n)
      (by unfold buyer236 g236_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g236_2 ⟨218932603215554190338444,239299329230617529590083⟩ ⟨2702871644636471485660,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g236_3 n) :=
    cheap (x:=buyer236 n) low (g236_3_ticket n)
      (by unfold buyer236 g236_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g236_3 ⟨218932603215554190338444,239299329230617529590083⟩ ⟨656797809646662571015334,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b236 ⟨656797809646662571015334,717897987691852588770249⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b236) ⟨24325844801728243370939,26588814358957503287787⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b236 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer237 (n : ℕ) : ℕ := 147021550790965435955602+153177439332441840943104*n
private def b237 : Form := ⟨147021550790965435955602,153177439332441840943104⟩
private def g237_0 : Form := ⟨2598570997754730369117617689138,2707374865917126661204384677888⟩
private theorem g237_0_ticket (n : ℕ) : Ticket (value g237_0 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_0) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_1 : Form := ⟨46774277959585146644118129965362,48732747586508279901678924201984⟩
private theorem g237_1_ticket (n : ℕ) : Ticket (value g237_1 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_1) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_2 : Form := ⟨1154920443446546830718966172466,1203277718185389627201948745728⟩
private theorem g237_2_ticket (n : ℕ) : Ticket (value g237_2 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_3 : Form := ⟨16425535195684221592452689590066,17113283103081096920205493272576⟩
private theorem g237_3_ticket (n : ℕ) : Ticket (value g237_3 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_3) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_4 : Form := ⟨1368794599640351799371051028274,1426106925256758076683791106048⟩
private theorem g237_4_ticket (n : ℕ) : Ticket (value g237_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_5 : Form := ⟨4682709315381441454042982533426,4878777418748181525190970179584⟩
private theorem g237_5_ticket (n : ℕ) : Ticket (value g237_5 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_5) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_6 : Form := ⟨47412431818237094722185198283570,49397621364825337942558573068288⟩
private theorem g237_6_ticket (n : ℕ) : Ticket (value g237_6 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_7 : Form := ⟨324821374719341296139817322546,338421858239640832650548084736⟩
private theorem g237_7_ticket (n : ℕ) : Ticket (value g237_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g237_8 : Form := ⟨2053191899460527699056626387250,2139160387885137115025686659072⟩
private theorem g237_8_ticket (n : ℕ) : Ticket (value g237_8 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g237_8) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1006435:20. -/
theorem pay237 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer237 n)) : Q P (buyer237 n) := by
  apply transfer inv low (by constructor <;> unfold buyer237 <;> omega) (by unfold buyer237; omega)
  intro budget
  have paid0 : Q P (value g237_0 n) :=
    cheap (x:=buyer237 n) low (g237_0_ticket n)
      (by unfold buyer237 g237_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g237_0 ⟨76560792590278612391834,79766443076872509863361⟩ ⟨8506754732253179154647,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g237_1 n) :=
    cheap (x:=buyer237 n) low (g237_1_ticket n)
      (by unfold buyer237 g237_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g237_1 ⟨25520264196759537463936,26588814358957503287787⟩ ⟨8506754732253179154647,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g237_2 n) :=
    cheap (x:=buyer237 n) low (g237_2_ticket n)
      (by unfold buyer237 g237_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g237_2 ⟨25520264196759537463961,26588814358957503287787⟩ ⟨25520264196759537463936,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g237_3 n) :=
    cheap (x:=buyer237 n) low (g237_3_ticket n)
      (by unfold buyer237 g237_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g237_3 ⟨25520264196759537463961,26588814358957503287787⟩ ⟨229682377770835837175495,239299329230617529590083⟩
    99 99 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g237_4 n) :=
    cheap (x:=buyer237 n) low (g237_4_ticket n)
      (by unfold buyer237 g237_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g237_4 ⟨2835584910751059718216,2954312706550833698643⟩ ⟨229682377770835837175495,239299329230617529590083⟩
    97 97 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g237_5 n) :=
    cheap (x:=buyer237 n) low (g237_5_ticket n)
      (by unfold buyer237 g237_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g237_5 ⟨2835584910751059718216,2954312706550833698643⟩ ⟨502315360184817975902809580,523347633027360537213511521⟩
    75 75 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g237_6 n) :=
    cheap (x:=buyer237 n) low (g237_6_ticket n)
      (by unfold buyer237 g237_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g237_6 ⟨229682377770835837175497,239299329230617529590083⟩ ⟨502315360184817975902809580,523347633027360537213511521⟩
    72 72 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g237_7 n) :=
    cheap (x:=buyer237 n) low (g237_7_ticket n)
      (by unfold buyer237 g237_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g237_7 ⟨229682377770835837175497,239299329230617529590083⟩ ⟨689047133312507511526490,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g237_8 n) :=
    cheap (x:=buyer237 n) low (g237_8_ticket n)
      (by unfold buyer237 g237_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g237_8 ⟨55812817798313108433646247,58149737003040059690390169⟩ ⟨689047133312507511526490,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b237 ⟨55812817798313108433646247,58149737003040059690390169⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b237) ⟨76560792590278612391834,79766443076872509863361⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b237 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer238 (n : ℕ) : ℕ := 6110273592566789306770+306354878664883681886208*n
private def b238 : Form := ⟨6110273592566789306770,306354878664883681886208⟩
private def g238_0 : Form := ⟨2460321117158136447038357714482,123354767328349083501124776886272⟩
private theorem g238_0_ticket (n : ℕ) : Ticket (value g238_0 n) := by
  let r := Row314JointInterior.b41472_23218[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_0) (r:=r) .b41472_23218Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_1 : Form := ⟨1640214078105424298025373912882,82236511552232722334083184590848⟩
private theorem g238_1_ticket (n : ℕ) : Ticket (value g238_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g238_2 : Form := ⟨3640809152490883394990292898354,182541686432865033815525261574144⟩
private theorem g238_2_ticket (n : ℕ) : Ticket (value g238_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g238_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:41827:21. -/
theorem pay238 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer238 n)) : Q P (buyer238 n) := by
  apply transfer inv low (by constructor <;> unfold buyer238 <;> omega) (by unfold buyer238; omega)
  intro budget
  have paid0 : Q P (value g238_0 n) :=
    cheap (x:=buyer238 n) low (g238_0_ticket n)
      (by unfold buyer238 g238_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g238_0 ⟨4772845069381925973560,239299329230617529590083⟩ ⟨1590948356460641991188,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g238_1 n) :=
    cheap (x:=buyer238 n) low (g238_1_ticket n)
      (by unfold buyer238 g238_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g238_1 ⟨1159801351859808011574716,58149737003040059690390169⟩ ⟨4772845069381925973560,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g238_2 n) :=
    cheap (x:=buyer238 n) low (g238_2_ticket n)
      (by unfold buyer238 g238_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g238_2 ⟨386600450619936003858440,19383245667680019896796723⟩ ⟨1159801351859808011574716,58149737003040059690390169⟩
    104 104 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b238 ⟨386600450619936003858440,19383245667680019896796723⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b238) ⟨1590948356460641991188,79766443076872509863361⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b238 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer239 (n : ℕ) : ℕ := 17838856212351230802322+306354878664883681886208*n
private def b239 : Form := ⟨17838856212351230802322,306354878664883681886208⟩
private def g239_0 : Form := ⟨17516530413830582432881742386,300819429546347406800487186432⟩
private theorem g239_0_ticket (n : ℕ) : Ticket (value g239_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_1 : Form := ⟨1891785284693702902751284728370,32488498391005519934452616134656⟩
private theorem g239_1_ticket (n : ℕ) : Ticket (value g239_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_2 : Form := ⟨124561994053906363967167304242,2139160387885137115025686659072⟩
private theorem g239_2_ticket (n : ℕ) : Ticket (value g239_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_3 : Form := ⟨4788581501880935472589197004594,82236511552232722334083184590848⟩
private theorem g239_3_ticket (n : ℕ) : Ticket (value g239_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g239_4 : Form := ⟨10629290159266676391864573923890,182541686432865033815525261574144⟩
private theorem g239_4_ticket (n : ℕ) : Ticket (value g239_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g239_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:122115:21. -/
theorem pay239 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer239 n)) : Q P (buyer239 n) := by
  apply transfer inv low (by constructor <;> unfold buyer239 <;> omega) (by unfold buyer239; omega)
  intro budget
  have paid0 : Q P (value g239_0 n) :=
    cheap (x:=buyer239 n) low (g239_0_ticket n)
      (by unfold buyer239 g239_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g239_0 ⟨4644750933363002941615,79766443076872509863361⟩ ⟨516083437040333660180,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g239_1 n) :=
    cheap (x:=buyer239 n) low (g239_1_ticket n)
      (by unfold buyer239 g239_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g239_1 ⟨4644750933363002941619,79766443076872509863361⟩ ⟨4644750933363002941615,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g239_2 n) :=
    cheap (x:=buyer239 n) low (g239_2_ticket n)
      (by unfold buyer239 g239_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g239_2 ⟨4644750933363002941619,79766443076872509863361⟩ ⟨41802758400267026474519,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g239_3 n) :=
    cheap (x:=buyer239 n) low (g239_3_ticket n)
      (by unfold buyer239 g239_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g239_3 ⟨30474210873794662299922876,523347633027360537213511521⟩ ⟨41802758400267026474519,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g239_4 n) :=
    cheap (x:=buyer239 n) low (g239_4_ticket n)
      (by unfold buyer239 g239_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g239_4 ⟨1128674476807209714812153,19383245667680019896796723⟩ ⟨30474210873794662299922876,523347633027360537213511521⟩
    104 104 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b239 ⟨1128674476807209714812153,19383245667680019896796723⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b239) ⟨516083437040333660180,8862938119652501095929⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b239 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths29
