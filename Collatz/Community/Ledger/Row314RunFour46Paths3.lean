import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths3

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


abbrev buyer24 (n : ℕ) : ℕ := 1691055708683023283436946+6535570744850851880239104*n
private def b24 : Form := ⟨1691055708683023283436946,6535570744850851880239104⟩
private def g24_0 : Form := ⟨1511424408810826144460645565516082,5841333965851681082096808370372608⟩
private theorem g24_0_ticket (n : ℕ) : Ticket (value g24_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_1 : Form := ⟨71814617446914397809354358261810,277548226488785437877530747994112⟩
private theorem g24_1_ticket (n : ℕ) : Ticket (value g24_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_2 : Form := ⟨1723550818725945547424486633064754,6661157435730850509060737951858688⟩
private theorem g24_2_ticket (n : ℕ) : Ticket (value g24_2 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_3 : Form := ⟨1496137863477383287694817642802,5782254718516363289115223916544⟩
private theorem g24_3_ticket (n : ℕ) : Ticket (value g24_3 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_3) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_4 : Form := ⟨34083890702344138022797563507250,131726990306200901180156194848768⟩
private theorem g24_4_ticket (n : ℕ) : Ticket (value g24_4 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_4) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_5 : Form := ⟨430887704681486386856107469523250,1665289358932712627265184487964672⟩
private theorem g24_5_ticket (n : ℕ) : Ticket (value g24_5 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_5) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g24_6 : Form := ⟨159408043116766819923583783291186,616078191710919489127397757812736⟩
private theorem g24_6_ticket (n : ℕ) : Ticket (value g24_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g24_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24. -/
theorem pay24 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer24 n)) (budget : L*(buyer24 n) ≤ old (buyer24 n)) : Q P (buyer24 n) := by
  have paid0 : Q P (value g24_0 n) :=
    cheap (x:=buyer24 n) low (g24_0_ticket n)
      (by unfold buyer24 g24_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g24_0 ⟨1671781981956742187143784,6461081889226673298932241⟩ ⟨7996081394457657222100921525061,30903154382632612361920641803529⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g24_1 n) :=
    cheap (x:=buyer24 n) low (g24_1_ticket n)
      (by unfold buyer24 g24_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g24_1 ⟨1671781981956742187143784,6461081889226673298932241⟩ ⟨135414340538496117158646575,523347633027360537213511521⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g24_2 n) :=
    cheap (x:=buyer24 n) low (g24_2_ticket n)
      (by unfold buyer24 g24_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g24_2 ⟨185753553550749131904863,717897987691852588770249⟩ ⟨135414340538496117158646575,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g24_3 n) :=
    cheap (x:=buyer24 n) low (g24_3_ticket n)
      (by unfold buyer24 g24_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g24_3 ⟨185753553550749131904863,717897987691852588770249⟩ ⟨15046037837610679684293407,58149737003040059690390169⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g24_4 n) :=
    cheap (x:=buyer24 n) low (g24_4_ticket n)
      (by unfold buyer24 g24_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g24_4 ⟨15046037837610679684293407,58149737003040059690390169⟩ ⟨15046037837610679684293416,58149737003040059690390169⟩
    75 75 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g24_5 n) :=
    cheap (x:=buyer24 n) low (g24_5_ticket n)
      (by unfold buyer24 g24_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g24_5 ⟨15046037837610679684293416,58149737003040059690390169⟩ ⟨45138113512832039052882194,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g24_6 n) :=
    cheap (x:=buyer24 n) low (g24_6_ticket n)
      (by unfold buyer24 g24_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g24_6 ⟨7996081394457657222100921525060,30903154382632612361920641803529⟩ ⟨45138113512832039052882194,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b24 ⟨7996081394457657222100921525060,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b24) ⟨7996081394457657222100921525061,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b24 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer25 (n : ℕ) : ℕ := 2508002051789379768466834+6535570744850851880239104*n
private def b25 : Form := ⟨2508002051789379768466834,6535570744850851880239104⟩
private def g25_0 : Form := ⟨2241591154542286279722746611812658,5841333965851681082096808370372608⟩
private theorem g25_0_ticket (n : ℕ) : Ticket (value g25_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_1 : Form := ⟨106508145758012577544045701761074,277548226488785437877530747994112⟩
private theorem g25_1_ticket (n : ℕ) : Ticket (value g25_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_2 : Form := ⟨958573311822113197896411051174706,2497934038399068940897776731947008⟩
private theorem g25_2_ticket (n : ℕ) : Ticket (value g25_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_3 : Form := ⟨2156789951599754695266924867242290,5620351586397905117019997646880768⟩
private theorem g25_3_ticket (n : ℕ) : Ticket (value g25_3 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_3) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_4 : Form := ⟨2272173776170934987606308843292722,5921028831760756008053989290541056⟩
private theorem g25_4_ticket (n : ℕ) : Ticket (value g25_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g25_5 : Form := ⟨236417817080631756064508503017778,616078191710919489127397757812736⟩
private theorem g25_5_ticket (n : ℕ) : Ticket (value g25_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g25_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25. -/
theorem pay25 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer25 n)) (budget : L*(buyer25 n) ≤ old (buyer25 n)) : Q P (buyer25 n) := by
  have paid0 : Q P (value g25_0 n) :=
    cheap (x:=buyer25 n) low (g25_0_ticket n)
      (by unfold buyer25 g25_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g25_0 ⟨22314754962990687145592828,58149737003040059690390169⟩ ⟨3952991897428911255780333916834,10301051460877537453973547267843⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g25_1 n) :=
    cheap (x:=buyer25 n) low (g25_1_ticket n)
      (by unfold buyer25 g25_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g25_1 ⟨22314754962990687145592828,58149737003040059690390169⟩ ⟨602498384000748552931006544,1570042899082081611640534563⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g25_2 n) :=
    cheap (x:=buyer25 n) low (g25_2_ticket n)
      (by unfold buyer25 g25_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g25_2 ⟨602498384000748552931006544,1570042899082081611640534563⟩ ⟨602498384000748552931006151,1570042899082081611640534563⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g25_3 n) :=
    cheap (x:=buyer25 n) low (g25_3_ticket n)
      (by unfold buyer25 g25_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g25_3 ⟨7438251654330229048530944,19383245667680019896796723⟩ ⟨602498384000748552931006151,1570042899082081611640534563⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g25_4 n) :=
    cheap (x:=buyer25 n) low (g25_4_ticket n)
      (by unfold buyer25 g25_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g25_4 ⟨7438251654330229048530944,19383245667680019896796723⟩ ⟨2479417218110076349510315,6461081889226673298932241⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g25_5 n) :=
    cheap (x:=buyer25 n) low (g25_5_ticket n)
      (by unfold buyer25 g25_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g25_5 ⟨106730781230580603906069015754511,278128389443693511257285776231761⟩ ⟨2479417218110076349510315,6461081889226673298932241⟩
    101 101 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b25 ⟨106730781230580603906069015754511,278128389443693511257285776231761⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b25) ⟨3952991897428911255780333916834,10301051460877537453973547267843⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b25 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer26 (n : ℕ) : ℕ := 3120711809119147132239250+6535570744850851880239104*n
private def b26 : Form := ⟨3120711809119147132239250,6535570744850851880239104⟩
private def g26_0 : Form := ⟨2789216213840881381169322396535090,5841333965851681082096808370372608⟩
private theorem g26_0_ticket (n : ℕ) : Ticket (value g26_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_1 : Form := ⟨2547416378188936198816306820172082,5334943107401136497796325891375104⟩
private theorem g26_1_ticket (n : ℕ) : Ticket (value g26_1 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_1) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_2 : Form := ⟨1074691284548457458875629438874162,2250679123434854460007824985423872⟩
private theorem g26_2_ticket (n : ℕ) : Ticket (value g26_2 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_3 : Form := ⟨1132185056972860532807247474699058,2371085825511616221242811507277824⟩
private theorem g26_3_ticket (n : ℕ) : Ticket (value g26_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g26_4 : Form := ⟨294175147553530458170202042812722,616078191710919489127397757812736⟩
private theorem g26_4_ticket (n : ℕ) : Ticket (value g26_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g26_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26. -/
theorem pay26 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer26 n)) (budget : L*(buyer26 n) ≤ old (buyer26 n)) : Q P (buyer26 n) := by
  have paid0 : Q P (value g26_0 n) :=
    cheap (x:=buyer26 n) low (g26_0_ticket n)
      (by unfold buyer26 g26_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g26_0 ⟨27766292807025692741566907,58149737003040059690390169⟩ ⟨4918715471886180392090353973195,10301051460877537453973547267843⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g26_1 n) :=
    cheap (x:=buyer26 n) low (g26_1_ticket n)
      (by unfold buyer26 g26_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g26_1 ⟨27766292807025692741566907,58149737003040059690390169⟩ ⟨6747209152107243336200756207,14130386091738734504764811067⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g26_2 n) :=
    cheap (x:=buyer26 n) low (g26_2_ticket n)
      (by unfold buyer26 g26_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g26_2 ⟨6747209152107243336200756204,14130386091738734504764811067⟩ ⟨6747209152107243336200756207,14130386091738734504764811067⟩
    68 68 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g26_3 n) :=
    cheap (x:=buyer26 n) low (g26_3_ticket n)
      (by unfold buyer26 g26_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g26_3 ⟨27766292807025692741566916,58149737003040059690390169⟩ ⟨6747209152107243336200756204,14130386091738734504764811067⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g26_4 n) :=
    cheap (x:=buyer26 n) low (g26_4_ticket n)
      (by unfold buyer26 g26_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g26_4 ⟨4918715471886180392090353973194,10301051460877537453973547267843⟩ ⟨27766292807025692741566916,58149737003040059690390169⟩
    101 101 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b26 ⟨4918715471886180392090353973194,10301051460877537453973547267843⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b26) ⟨4918715471886180392090353973195,10301051460877537453973547267843⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b26 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer27 (n : ℕ) : ℕ := 3324948394895736253496722+6535570744850851880239104*n
private def b27 : Form := ⟨3324948394895736253496722,6535570744850851880239104⟩
private def g27_0 : Form := ⟨2971757900273746414984847658109234,5841333965851681082096808370372608⟩
private theorem g27_0_ticket (n : ℕ) : Ticket (value g27_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_1 : Form := ⟨141201674069110757278737045260338,277548226488785437877530747994112⟩
private theorem g27_1_ticket (n : ℕ) : Ticket (value g27_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_2 : Form := ⟨635407533310998407754316260289330,1248967019199534470448888365973504⟩
private theorem g27_2_ticket (n : ℕ) : Ticket (value g27_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_3 : Form := ⟨1429666949949746417447211587750194,2810175793198952558509998823440384⟩
private theorem g27_3_ticket (n : ℕ) : Ticket (value g27_3 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_3) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_4 : Form := ⟨753075595035257372153263993480498,1480257207940189002013497322635264⟩
private theorem g27_4_ticket (n : ℕ) : Ticket (value g27_4 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_4) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_5 : Form := ⟨134031276557788726635675595287346,263453980612401802360312389697536⟩
private theorem g27_5_ticket (n : ℕ) : Ticket (value g27_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_6 : Form := ⟨301570372255024634930270091495730,592771456377904055310702876819456⟩
private theorem g27_6_ticket (n : ℕ) : Ticket (value g27_6 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_6) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_7 : Form := ⟨3012302380141029488613018058750258,5921028831760756008053989290541056⟩
private theorem g27_7_ticket (n : ℕ) : Ticket (value g27_7 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_7) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_8 : Form := ⟨2541630133243993631017233936641842,4995868076798137881795553463894016⟩
private theorem g27_8_ticket (n : ℕ) : Ticket (value g27_8 n) := by
  let r := Row314JointInterior.b13824_8882[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_8) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_9 : Form := ⟨564806696276443029114940874809138,1110192905955141751510122991976448⟩
private theorem g27_9_ticket (n : ℕ) : Ticket (value g27_9 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_9) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g27_10 : Form := ⟨313427591044496692205433222744370,616078191710919489127397757812736⟩
private theorem g27_10_ticket (n : ℕ) : Ticket (value g27_10 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g27_10) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 27. -/
theorem pay27 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer27 n)) (budget : L*(buyer27 n) ≤ old (buyer27 n)) : Q P (buyer27 n) := by
  have paid0 : Q P (value g27_0 n) :=
    cheap (x:=buyer27 n) low (g27_0_ticket n)
      (by unfold buyer27 g27_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g27_0 ⟨9861157362790231535630533,19383245667680019896796723⟩ ⟨15721869990115810312581081975943,30903154382632612361920641803529⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g27_1 n) :=
    cheap (x:=buyer27 n) low (g27_1_ticket n)
      (by unfold buyer27 g27_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g27_1 ⟨9861157362790231535630533,19383245667680019896796723⟩ ⟨29583472088370694606891606,58149737003040059690390169⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g27_2 n) :=
    cheap (x:=buyer27 n) low (g27_2_ticket n)
      (by unfold buyer27 g27_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g27_2 ⟨29583472088370694606891606,58149737003040059690390169⟩ ⟨798753746386008754386072581,1570042899082081611640534563⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g27_3 n) :=
    cheap (x:=buyer27 n) low (g27_3_ticket n)
      (by unfold buyer27 g27_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g27_3 ⟨3287052454263410511876844,6461081889226673298932241⟩ ⟨798753746386008754386072581,1570042899082081611640534563⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g27_4 n) :=
    cheap (x:=buyer27 n) low (g27_4_ticket n)
      (by unfold buyer27 g27_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g27_4 ⟨3287052454263410511876844,6461081889226673298932241⟩ ⟨1095684151421136837292282,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g27_5 n) :=
    cheap (x:=buyer27 n) low (g27_5_ticket n)
      (by unfold buyer27 g27_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g27_5 ⟨1095684151421136837292282,2153693963075557766310747⟩ ⟨266251248795336251462023220,523347633027360537213511521⟩
    76 76 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g27_6 n) :=
    cheap (x:=buyer27 n) low (g27_6_ticket n)
      (by unfold buyer27 g27_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g27_6 ⟨121742683491237426365809,239299329230617529590083⟩ ⟨266251248795336251462023220,523347633027360537213511521⟩
    74 74 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g27_7 n) :=
    cheap (x:=buyer27 n) low (g27_7_ticket n)
      (by unfold buyer27 g27_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g27_7 ⟨3287052454263410511876802,6461081889226673298932241⟩ ⟨121742683491237426365809,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g27_8 n) :=
    cheap (x:=buyer27 n) low (g27_8_ticket n)
      (by unfold buyer27 g27_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g27_8 ⟨3287052454263410511876802,6461081889226673298932241⟩ ⟨266251248795336251462020952,523347633027360537213511521⟩
    85 85 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g27_9 n) :=
    cheap (x:=buyer27 n) low (g27_9_ticket n)
      (by unfold buyer27 g27_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g27_9 ⟨29583472088370694606891607,58149737003040059690390169⟩ ⟨266251248795336251462020952,523347633027360537213511521⟩
    86 86 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g27_10 n) :=
    cheap (x:=buyer27 n) low (g27_10_ticket n)
      (by unfold buyer27 g27_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g27_10 ⟨47165609970347430937743245927827,92709463147897837085761925410587⟩ ⟨29583472088370694606891607,58149737003040059690390169⟩
    101 101 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b27 ⟨47165609970347430937743245927827,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b27) ⟨15721869990115810312581081975943,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b27 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer28 (n : ℕ) : ℕ := 3529184980672325374754194+6535570744850851880239104*n
private def b28 : Form := ⟨3529184980672325374754194,6535570744850851880239104⟩
private def g28_0 : Form := ⟨9241112070429525728907333193522,17113283103081096920205493272576⟩
private theorem g28_0_ticket (n : ℕ) : Ticket (value g28_0 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_0) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_1 : Form := ⟨599500224587541208849638983538994,1110192905955141751510122991976448⟩
private theorem g28_1_ticket (n : ℕ) : Ticket (value g28_1 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_2 : Form := ⟨1199000449175082417699277967078194,2220385811910283503020245983952896⟩
private theorem g28_2_ticket (n : ℕ) : Ticket (value g28_2 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_3 : Form := ⟨3597001347525247253097819182025010,6661157435730850509060737951858688⟩
private theorem g28_3_ticket (n : ℕ) : Ticket (value g28_3 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_4 : Form := ⟨3197334531133553113864705224079666,5921028831760756008053989290541056⟩
private theorem g28_4_ticket (n : ℕ) : Ticket (value g28_4 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_4) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_5 : Form := ⟨2697751010643935439823344982388530,4995868076798137881795553463894016⟩
private theorem g28_5_ticket (n : ℕ) : Ticket (value g28_5 n) := by
  let r := Row314JointInterior.b13824_8882[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_5) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_6 : Form := ⟨599500224587541208849632218308402,1110192905955141751510122991976448⟩
private theorem g28_6_ticket (n : ℕ) : Ticket (value g28_6 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_6) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_7 : Form := ⟨332680034535462926240664402676018,616078191710919489127397757812736⟩
private theorem g28_7_ticket (n : ℕ) : Ticket (value g28_7 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_7) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 28. -/
theorem pay28 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer28 n)) (budget : L*(buyer28 n) ≤ old (buyer28 n)) : Q P (buyer28 n) := by
  have paid0 : Q P (value g28_0 n) :=
    cheap (x:=buyer28 n) low (g28_0_ticket n)
      (by unfold buyer28 g28_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g28_0 ⟨618059020910114053662633408604,1144561273430837494885949696427⟩ ⟨10466883789905232157405421,19383245667680019896796723⟩
    99 99 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g28_1 n) :=
    cheap (x:=buyer28 n) low (g28_1_ticket n)
      (by unfold buyer28 g28_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g28_1 ⟨282605862327441268249946360,523347633027360537213511521⟩ ⟨10466883789905232157405421,19383245667680019896796723⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g28_2 n) :=
    cheap (x:=buyer28 n) low (g28_2_ticket n)
      (by unfold buyer28 g28_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g28_2 ⟨282605862327441268249946690,523347633027360537213511521⟩ ⟨282605862327441268249946360,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g28_3 n) :=
    cheap (x:=buyer28 n) low (g28_3_ticket n)
      (by unfold buyer28 g28_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g28_3 ⟨387662362589082672496496,717897987691852588770249⟩ ⟨282605862327441268249946690,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g28_4 n) :=
    cheap (x:=buyer28 n) low (g28_4_ticket n)
      (by unfold buyer28 g28_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g28_4 ⟨10466883789905232157405303,19383245667680019896796723⟩ ⟨387662362589082672496496,717897987691852588770249⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g28_5 n) :=
    cheap (x:=buyer28 n) low (g28_5_ticket n)
      (by unfold buyer28 g28_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g28_5 ⟨10466883789905232157405303,19383245667680019896796723⟩ ⟨94201954109147089416647729,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g28_6 n) :=
    cheap (x:=buyer28 n) low (g28_6_ticket n)
      (by unfold buyer28 g28_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g28_6 ⟨1162987087767248017489493,2153693963075557766310747⟩ ⟨94201954109147089416647729,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g28_7 n) :=
    cheap (x:=buyer28 n) low (g28_7_ticket n)
      (by unfold buyer28 g28_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g28_7 ⟨16687593564573079448891102032303,30903154382632612361920641803529⟩ ⟨1162987087767248017489493,2153693963075557766310747⟩
    101 101 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b28 ⟨16687593564573079448891102032303,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b28) ⟨618059020910114053662633408604,1144561273430837494885949696427⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b28 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer29 (n : ℕ) : ℕ := 3733421566448914496011666+6535570744850851880239104*n
private def b29 : Form := ⟨3733421566448914496011666,6535570744850851880239104⟩
private def g29_0 : Form := ⟨3336841273139476482615898181257522,5841333965851681082096808370372608⟩
private theorem g29_0_ticket (n : ℕ) : Ticket (value g29_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_1 : Form := ⟨158548438224659847146082717009970,277548226488785437877530747994112⟩
private theorem g29_1_ticket (n : ℕ) : Ticket (value g29_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_2 : Form := ⟨317096876449319694292164113740594,555096452977570875755061495988224⟩
private theorem g29_2_ticket (n : ℕ) : Ticket (value g29_2 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_3 : Form := ⟨158548438224659847146082056870194,277548226488785437877530747994112⟩
private theorem g29_3_ticket (n : ℕ) : Ticket (value g29_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_4 : Form := ⟨3303092463013746815543325116722,5782254718516363289115223916544⟩
private theorem g29_4_ticket (n : ℕ) : Ticket (value g29_4 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_4) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_5 : Form := ⟨75248575173031919641596374397490,131726990306200901180156194848768⟩
private theorem g29_5_ticket (n : ℕ) : Ticket (value g29_5 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_5) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_6 : Form := ⟨951290629347959082876477622012210,1665289358932712627265184487964672⟩
private theorem g29_6_ticket (n : ℕ) : Ticket (value g29_6 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_6) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g29_7 : Form := ⟨351932478026429160275895582607666,616078191710919489127397757812736⟩
private theorem g29_7_ticket (n : ℕ) : Ticket (value g29_7 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g29_7) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 29. -/
theorem pay29 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer29 n)) (budget : L*(buyer29 n) ≤ old (buyer29 n)) : Q P (buyer29 n) := by
  have paid0 : Q P (value g29_0 n) :=
    cheap (x:=buyer29 n) low (g29_0_ticket n)
      (by unfold buyer29 g29_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g29_0 ⟨11072610217020232779180328,19383245667680019896796723⟩ ⟨5884439046343449528400374029555,10301051460877537453973547267843⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g29_1 n) :=
    cheap (x:=buyer29 n) low (g29_1_ticket n)
      (by unfold buyer29 g29_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g29_1 ⟨11072610217020232779180328,19383245667680019896796723⟩ ⟨33217830651060698337540992,58149737003040059690390169⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g29_2 n) :=
    cheap (x:=buyer29 n) low (g29_2_ticket n)
      (by unfold buyer29 g29_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g29_2 ⟨33217830651060698337540992,58149737003040059690390169⟩ ⟨298960475859546285037867607,523347633027360537213511521⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g29_3 n) :=
    cheap (x:=buyer29 n) low (g29_3_ticket n)
      (by unfold buyer29 g29_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g29_3 ⟨298960475859546285037867607,523347633027360537213511521⟩ ⟨410096674704453065895566,717897987691852588770249⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g29_4 n) :=
    cheap (x:=buyer29 n) low (g29_4_ticket n)
      (by unfold buyer29 g29_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g29_4 ⟨410096674704453065895566,717897987691852588770249⟩ ⟨1230290024113359197686679,2153693963075557766310747⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g29_5 n) :=
    cheap (x:=buyer29 n) low (g29_5_ticket n)
      (by unfold buyer29 g29_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g29_5 ⟨1230290024113359197686679,2153693963075557766310747⟩ ⟨3690870072340077593060039,6461081889226673298932241⟩
    75 75 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g29_6 n) :=
    cheap (x:=buyer29 n) low (g29_6_ticket n)
      (by unfold buyer29 g29_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g29_6 ⟨3690870072340077593060039,6461081889226673298932241⟩ ⟨11072610217020232779180331,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g29_7 n) :=
    cheap (x:=buyer29 n) low (g29_7_ticket n)
      (by unfold buyer29 g29_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g29_7 ⟨17653317139030348585201122088663,30903154382632612361920641803529⟩ ⟨11072610217020232779180331,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b29 ⟨17653317139030348585201122088663,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b29) ⟨5884439046343449528400374029555,10301051460877537453973547267843⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b29 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer30 (n : ℕ) : ℕ := 4550367909555270981041554+6535570744850851880239104*n
private def b30 : Form := ⟨4550367909555270981041554,6535570744850851880239104⟩
private def g30_0 : Form := ⟨4067008018870936617877999227554098,5841333965851681082096808370372608⟩
private theorem g30_0_ticket (n : ℕ) : Ticket (value g30_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_1 : Form := ⟨193241966535758026880774060509234,277548226488785437877530747994112⟩
private theorem g30_1_ticket (n : ℕ) : Ticket (value g30_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_2 : Form := ⟨4637807196858192645138559487002930,6661157435730850509060737951858688⟩
private theorem g30_2_ticket (n : ℕ) : Ticket (value g30_2 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_3 : Form := ⟨366857795845228129156468084421170,526907961224803604720624779395072⟩
private theorem g30_3_ticket (n : ℕ) : Ticket (value g30_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_4 : Form := ⟨489143727793637505541957397287474,702543948299738139627499705860096⟩
private theorem g30_4_ticket (n : ℕ) : Ticket (value g30_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_5 : Form := ⟨4025874302828292226682728106290,5782254718516363289115223916544⟩
private theorem g30_5_ticket (n : ℕ) : Ticket (value g30_5 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_5) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_6 : Form := ⟨91714448961307032289115898753586,131726990306200901180156194848768⟩
private theorem g30_6_ticket (n : ℕ) : Ticket (value g30_6 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_6) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_7 : Form := ⟨1159451799214548161284625683007794,1665289358932712627265184487964672⟩
private theorem g30_7_ticket (n : ℕ) : Ticket (value g30_7 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_7) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g30_8 : Form := ⟨428942251990294096416820302334258,616078191710919489127397757812736⟩
private theorem g30_8_ticket (n : ℕ) : Ticket (value g30_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g30_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 30. -/
theorem pay30 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer30 n)) (budget : L*(buyer30 n) ≤ old (buyer30 n)) : Q P (buyer30 n) := by
  have paid0 : Q P (value g30_0 n) :=
    cheap (x:=buyer30 n) low (g30_0_ticket n)
      (by unfold buyer30 g30_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g30_0 ⟨121459643329322117396519266,174449211009120179071170507⟩ ⟨2390690159651047236715689146012,3433683820292512484657849089281⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g30_1 n) :=
    cheap (x:=buyer30 n) low (g30_1_ticket n)
      (by unfold buyer30 g30_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g30_1 ⟨121459643329322117396519266,174449211009120179071170507⟩ ⟨364378929987966352189557866,523347633027360537213511521⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g30_2 n) :=
    cheap (x:=buyer30 n) low (g30_2_ticket n)
      (by unfold buyer30 g30_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g30_2 ⟨40486547776440705798839606,58149737003040059690390169⟩ ⟨364378929987966352189557866,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g30_3 n) :=
    cheap (x:=buyer30 n) low (g30_3_ticket n)
      (by unfold buyer30 g30_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g30_3 ⟨4498505308493411755426622,6461081889226673298932241⟩ ⟨40486547776440705798839606,58149737003040059690390169⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g30_4 n) :=
    cheap (x:=buyer30 n) low (g30_4_ticket n)
      (by unfold buyer30 g30_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g30_4 ⟨166611307721978213163949,239299329230617529590083⟩ ⟨4498505308493411755426622,6461081889226673298932241⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g30_5 n) :=
    cheap (x:=buyer30 n) low (g30_5_ticket n)
      (by unfold buyer30 g30_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g30_5 ⟨166611307721978213163949,239299329230617529590083⟩ ⟨13495515925480235266279702,19383245667680019896796723⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g30_6 n) :=
    cheap (x:=buyer30 n) low (g30_6_ticket n)
      (by unfold buyer30 g30_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g30_6 ⟨13495515925480235266279702,19383245667680019896796723⟩ ⟨13495515925480235266279706,19383245667680019896796723⟩
    75 75 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g30_7 n) :=
    cheap (x:=buyer30 n) low (g30_7_ticket n)
      (by unfold buyer30 g30_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g30_7 ⟨13495515925480235266279706,19383245667680019896796723⟩ ⟨13495515925480235266279922,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g30_8 n) :=
    cheap (x:=buyer30 n) low (g30_8_ticket n)
      (by unfold buyer30 g30_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g30_8 ⟨21516211436859425130441202314104,30903154382632612361920641803529⟩ ⟨13495515925480235266279922,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b30 ⟨21516211436859425130441202314104,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b30) ⟨2390690159651047236715689146012,3433683820292512484657849089281⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b30 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer31 (n : ℕ) : ℕ := 5775787424214805708586386+6535570744850851880239104*n
private def b31 : Form := ⟨5775787424214805708586386,6535570744850851880239104⟩
private def g31_0 : Form := ⟨5162258137468126820771150796998962,5841333965851681082096808370372608⟩
private theorem g31_0_ticket (n : ℕ) : Ticket (value g31_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_1 : Form := ⟨245282259002405296482811075758130,277548226488785437877530747994112⟩
private theorem g31_1_ticket (n : ℕ) : Ticket (value g31_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_2 : Form := ⟨1103770165510823834172649397529394,1248967019199534470448888365973504⟩
private theorem g31_2_ticket (n : ℕ) : Ticket (value g31_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_3 : Form := ⟨2483482872399353626888461146540338,2810175793198952558509998823440384⟩
private theorem g31_3_ticket (n : ℕ) : Ticket (value g31_3 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_3) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_4 : Form := ⟨1308172048012828247908325489468722,1480257207940189002013497322635264⟩
private theorem g31_4_ticket (n : ℕ) : Ticket (value g31_4 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_4) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_5 : Form := ⟨4190877347173909245374279145638194,4742171651023232442485623014555648⟩
private theorem g31_5_ticket (n : ℕ) : Ticket (value g31_5 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_5) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_6 : Form := ⟨4475316776498700937321068595360306,5064028027728422535017606217203712⟩
private theorem g31_6_ticket (n : ℕ) : Ticket (value g31_6 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_6) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_7 : Form := ⟨1862612154299515220166346286017330,2107631844899214418882499117580288⟩
private theorem g31_7_ticket (n : ℕ) : Ticket (value g31_7 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_7) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g31_8 : Form := ⟨544456912936091500628207381924146,616078191710919489127397757812736⟩
private theorem g31_8_ticket (n : ℕ) : Ticket (value g31_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g31_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 31. -/
theorem pay31 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer31 n)) (budget : L*(buyer31 n) ≤ old (buyer31 n)) : Q P (buyer31 n) := by
  have paid0 : Q P (value g31_0 n) :=
    cheap (x:=buyer31 n) low (g31_0_ticket n)
      (by unfold buyer31 g31_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g31_0 ⟨17129874488170238996929304,19383245667680019896796723⟩ ⟨27310552883603039948301322652267,30903154382632612361920641803529⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g31_1 n) :=
    cheap (x:=buyer31 n) low (g31_1_ticket n)
      (by unfold buyer31 g31_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g31_1 ⟨17129874488170238996929304,19383245667680019896796723⟩ ⟨462506611180596452917091275,523347633027360537213511521⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g31_2 n) :=
    cheap (x:=buyer31 n) low (g31_2_ticket n)
      (by unfold buyer31 g31_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g31_2 ⟨462506611180596452917091275,523347633027360537213511521⟩ ⟨462506611180596452917091014,523347633027360537213511521⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g31_3 n) :=
    cheap (x:=buyer31 n) low (g31_3_ticket n)
      (by unfold buyer31 g31_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g31_3 ⟨17129874488170238996929303,19383245667680019896796723⟩ ⟨462506611180596452917091014,523347633027360537213511521⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g31_4 n) :=
    cheap (x:=buyer31 n) low (g31_4_ticket n)
      (by unfold buyer31 g31_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g31_4 ⟨17129874488170238996929303,19383245667680019896796723⟩ ⟨1903319387574470999658812,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g31_5 n) :=
    cheap (x:=buyer31 n) low (g31_5_ticket n)
      (by unfold buyer31 g31_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g31_5 ⟨1903319387574470999658812,2153693963075557766310747⟩ ⟨462506611180596452917091120,523347633027360537213511521⟩
    77 77 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g31_6 n) :=
    cheap (x:=buyer31 n) low (g31_6_ticket n)
      (by unfold buyer31 g31_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g31_6 ⟨4162559500625368076253820079,4710128697246244834921603689⟩ ⟨462506611180596452917091120,523347633027360537213511521⟩
    66 66 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g31_7 n) :=
    cheap (x:=buyer31 n) low (g31_7_ticket n)
      (by unfold buyer31 g31_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g31_7 ⟨17129874488170238996929307,19383245667680019896796723⟩ ⟨4162559500625368076253820079,4710128697246244834921603689⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g31_8 n) :=
    cheap (x:=buyer31 n) low (g31_8_ticket n)
      (by unfold buyer31 g31_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g31_8 ⟨81931658650809119844903967956797,92709463147897837085761925410587⟩ ⟨17129874488170238996929307,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b31 ⟨81931658650809119844903967956797,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b31) ⟨27310552883603039948301322652267,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b31 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths3
