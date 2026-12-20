import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths2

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


abbrev buyer16 (n : ℕ) : ℕ := 159281315358604874005906+816946343106356485029888*n
private def b16 : Form := ⟨159281315358604874005906,816946343106356485029888⟩
private def g16_0 : Form := ⟨6673207526453362070821774182706,34226566206162193840410986545152⟩
private theorem g16_0_ticket (n : ℕ) : Ticket (value g16_0 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_0) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_1 : Form := ⟨160156980634880689699722580385074,821437588947892652169863677083648⟩
private theorem g16_1_ticket (n : ℕ) : Ticket (value g16_1 n) := by
  let r := Row314JointInterior.b41472_31204[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_2 : Form := ⟨6764251863605310806807695626802,34693528311098179734691343499264⟩
private theorem g16_2_ticket (n : ℕ) : Ticket (value g16_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_3 : Form := ⟨36076009939228324302976227829042,185032150992523625251687165329408⟩
private theorem g16_3_ticket (n : ℕ) : Ticket (value g16_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_4 : Form := ⟨72152019878456648605952697829426,370064301985047250503374330658816⟩
private theorem g16_4_ticket (n : ℕ) : Ticket (value g16_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_5 : Form := ⟨40039245158720172424932820292146,205359397236973163042465919270912⟩
private theorem g16_5_ticket (n : ℕ) : Ticket (value g16_5 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_5) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_6 : Form := ⟨36076009939228324302975899274034,185032150992523625251687165329408⟩
private theorem g16_6_ticket (n : ℕ) : Ticket (value g16_6 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_6) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_7 : Form := ⟨1691062965901327701701992515634,8673382077774544933672835874816⟩
private theorem g16_7_ticket (n : ℕ) : Ticket (value g16_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_8 : Form := ⟨15014716934520064659349933803826,77009773963864936140924719726592⟩
private theorem g16_8_ticket (n : ℕ) : Ticket (value g16_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 16. -/
theorem pay16 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer16 n)) (budget : L*(buyer16 n) ≤ old (buyer16 n)) : Q P (buyer16 n) := by
  have paid0 : Q P (value g16_0 n) :=
    cheap (x:=buyer16 n) low (g16_0_ticket n)
      (by unfold buyer16 g16_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g16_0 ⟨2008412229408369866068722939620,10301051460877537453973547267843⟩ ⟨918341211435011369944487927,4710128697246244834921603689⟩
    100 100 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g16_1 n) :=
    cheap (x:=buyer16 n) low (g16_1_ticket n)
      (by unfold buyer16 g16_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g16_1 ⟨918341211435011369944487927,4710128697246244834921603689⟩ ⟨1259727313353925061652247,6461081889226673298932241⟩
    103 103 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g16_2 n) :=
    cheap (x:=buyer16 n) low (g16_2_ticket n)
      (by unfold buyer16 g16_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g16_2 ⟨1259727313353925061652247,6461081889226673298932241⟩ ⟨419909104451308353884108,2153693963075557766310747⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g16_3 n) :=
    cheap (x:=buyer16 n) low (g16_3_ticket n)
      (by unfold buyer16 g16_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g16_3 ⟨1259727313353925061652317,6461081889226673298932241⟩ ⟨419909104451308353884108,2153693963075557766310747⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g16_4 n) :=
    cheap (x:=buyer16 n) low (g16_4_ticket n)
      (by unfold buyer16 g16_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g16_4 ⟨1259727313353925061652317,6461081889226673298932241⟩ ⟨1259727313353925061652326,6461081889226673298932241⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g16_5 n) :=
    cheap (x:=buyer16 n) low (g16_5_ticket n)
      (by unfold buyer16 g16_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g16_5 ⟨1259727313353925061652326,6461081889226673298932241⟩ ⟨2755023634305034109833639148,14130386091738734504764811067⟩
    101 101 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g16_6 n) :=
    cheap (x:=buyer16 n) low (g16_6_ticket n)
      (by unfold buyer16 g16_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g16_6 ⟨2755023634305034109833639148,14130386091738734504764811067⟩ ⟨3779181940061775184956899,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g16_7 n) :=
    cheap (x:=buyer16 n) low (g16_7_ticket n)
      (by unfold buyer16 g16_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g16_7 ⟨3779181940061775184956899,19383245667680019896796723⟩ ⟨3779181940061775184956980,19383245667680019896796723⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g16_8 n) :=
    cheap (x:=buyer16 n) low (g16_8_ticket n)
      (by unfold buyer16 g16_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g16_8 ⟨18075710064675328794618506456588,92709463147897837085761925410587⟩ ⟨3779181940061775184956980,19383245667680019896796723⟩
    98 98 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b16 ⟨18075710064675328794618506456588,92709463147897837085761925410587⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b16) ⟨2008412229408369866068722939620,10301051460877537453973547267843⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b16 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer17 (n : ℕ) : ℕ := 1078345951353255919664530+1633892686212712970059776*n
private def b17 : Form := ⟨1078345951353255919664530,1633892686212712970059776⟩
private def g17_0 : Form := ⟨963799349512231043014069780793650,1460333491462920270524202092593152⟩
private theorem g17_0_ticket (n : ℕ) : Ticket (value g17_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_1 : Form := ⟨880246657126081043254954979117362,1333735776850284124449081472843776⟩
private theorem g17_1_ticket (n : ℕ) : Ticket (value g17_1 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_1) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_2 : Form := ⟨371354058475065440123184130929202,562669780858713615001956246355968⟩
private theorem g17_2_ticket (n : ℕ) : Ticket (value g17_2 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_3 : Form := ⟨391220736500480463668868878674738,592771456377904055310702876819456⟩
private theorem g17_3_ticket (n : ℕ) : Ticket (value g17_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_4 : Form := ⟨101650712643868117817890243496242,154019547927729872281849439453184⟩
private theorem g17_4_ticket (n : ℕ) : Ticket (value g17_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 17. -/
theorem pay17 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer17 n)) (budget : L*(buyer17 n) ≤ old (buyer17 n)) : Q P (buyer17 n) := by
  have paid0 : Q P (value g17_0 n) :=
    cheap (x:=buyer17 n) low (g17_0_ticket n)
      (by unfold buyer17 g17_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g17_0 ⟨4264222219366966261475546,6461081889226673298932241⟩ ⟨755394173494199972321609089775,1144561273430837494885949696427⟩
    107 107 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g17_1 n) :=
    cheap (x:=buyer17 n) low (g17_1_ticket n)
      (by unfold buyer17 g17_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g17_1 ⟨4264222219366966261475546,6461081889226673298932241⟩ ⟨1036205999306172801538556777,1570042899082081611640534563⟩
    72 72 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g17_2 n) :=
    cheap (x:=buyer17 n) low (g17_2_ticket n)
      (by unfold buyer17 g17_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g17_2 ⟨345401999768724267179518925,523347633027360537213511521⟩ ⟨1036205999306172801538556777,1570042899082081611640534563⟩
    66 66 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g17_3 n) :=
    cheap (x:=buyer17 n) low (g17_3_ticket n)
      (by unfold buyer17 g17_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g17_3 ⟨1421407406455655420491850,2153693963075557766310747⟩ ⟨345401999768724267179518925,523347633027360537213511521⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g17_4 n) :=
    cheap (x:=buyer17 n) low (g17_4_ticket n)
      (by unfold buyer17 g17_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g17_4 ⟨2266182520482599916964827269324,3433683820292512484657849089281⟩ ⟨1421407406455655420491850,2153693963075557766310747⟩
    99 99 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b17 ⟨2266182520482599916964827269324,3433683820292512484657849089281⟩
    63 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b17) ⟨755394173494199972321609089775,1144561273430837494885949696427⟩
    63 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b17 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer18 (n : ℕ) : ℕ := 1895292294459612404694418+3267785372425425940119552*n
private def b18 : Form := ⟨1895292294459612404694418,3267785372425425940119552⟩
private def g18_0 : Form := ⟨317618642858192095926781846095922,547625059298595101446575784722432⟩
private theorem g18_0_ticket (n : ℕ) : Ticket (value g18_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_1 : Form := ⟨1833617239171819976864587127231026,3161447767348821628323748676370432⟩
private theorem g18_1_ticket (n : ℕ) : Ticket (value g18_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_2 : Form := ⟨1717077323193364111851245749240882,2960514415880378004026994645270528⟩
private theorem g18_2_ticket (n : ℕ) : Ticket (value g18_2 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_2) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_3 : Form := ⟨482927997148133656458144484772146,832644679466356313632592243982336⟩
private theorem g18_3_ticket (n : ℕ) : Ticket (value g18_3 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_4 : Form := ⟨38200359149412916184677444596274,65863495153100450590078097424384⟩
private theorem g18_4_ticket (n : ℕ) : Ticket (value g18_4 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_4) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_5 : Form := ⟨1676833323431019640479668390194,2891127359258181644557611958272⟩
private theorem g18_5_ticket (n : ℕ) : Ticket (value g18_5 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_5) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_6 : Form := ⟨26829333174896314247675436468274,46258037748130906312921791332352⟩
private theorem g18_6_ticket (n : ℕ) : Ticket (value g18_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_7 : Form := ⟨1717077323193364111851207901444402,2960514415880378004026994645270528⟩
private theorem g18_7_ticket (n : ℕ) : Ticket (value g18_7 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_7) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_8 : Form := ⟨1448783991444400969374456616415026,2497934038399068940897776731947008⟩
private theorem g18_8_ticket (n : ℕ) : Ticket (value g18_8 n) := by
  let r := Row314JointInterior.b13824_8882[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_8) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_9 : Form := ⟨321951998098755770972101470314290,555096452977570875755061495988224⟩
private theorem g18_9_ticket (n : ℕ) : Ticket (value g18_9 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_9) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_10 : Form := ⟨178660486607733053958814963222834,308039095855459744563698878906368⟩
private theorem g18_10_ticket (n : ℕ) : Ticket (value g18_10 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_10) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 18. -/
theorem pay18 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer18 n)) (budget : L*(buyer18 n) ≤ old (buyer18 n)) : Q P (buyer18 n) := by
  have paid0 : Q P (value g18_0 n) :=
    cheap (x:=buyer18 n) low (g18_0_ticket n)
      (by unfold buyer18 g18_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g18_0 ⟨3747381581990151455470831,6461081889226673298932241⟩ ⟨221279135034936453294097322998,381520424476945831628649898809⟩
    104 104 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g18_1 n) :=
    cheap (x:=buyer18 n) low (g18_1_ticket n)
      (by unfold buyer18 g18_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g18_1 ⟨3747381581990151455470831,6461081889226673298932241⟩ ⟨101179302713734089297712427,174449211009120179071170507⟩
    78 78 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g18_2 n) :=
    cheap (x:=buyer18 n) low (g18_2_ticket n)
      (by unfold buyer18 g18_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g18_2 ⟨33726434237911363099237514,58149737003040059690390169⟩ ⟨101179302713734089297712427,174449211009120179071170507⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g18_3 n) :=
    cheap (x:=buyer18 n) low (g18_3_ticket n)
      (by unfold buyer18 g18_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g18_3 ⟨11242144745970454366412071,19383245667680019896796723⟩ ⟨33726434237911363099237514,58149737003040059690390169⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g18_4 n) :=
    cheap (x:=buyer18 n) low (g18_4_ticket n)
      (by unfold buyer18 g18_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g18_4 ⟨1249127193996717151823563,2153693963075557766310747⟩ ⟨11242144745970454366412071,19383245667680019896796723⟩
    74 74 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g18_5 n) :=
    cheap (x:=buyer18 n) low (g18_5_ticket n)
      (by unfold buyer18 g18_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g18_5 ⟨416375731332239050607867,717897987691852588770249⟩ ⟨1249127193996717151823563,2153693963075557766310747⟩
    79 79 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g18_6 n) :=
    cheap (x:=buyer18 n) low (g18_6_ticket n)
      (by unfold buyer18 g18_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g18_6 ⟨416375731332239050607867,717897987691852588770249⟩ ⟨1249127193996717151823603,2153693963075557766310747⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g18_7 n) :=
    cheap (x:=buyer18 n) low (g18_7_ticket n)
      (by unfold buyer18 g18_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g18_7 ⟨33726434237911363099236734,58149737003040059690390169⟩ ⟨1249127193996717151823603,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g18_8 n) :=
    cheap (x:=buyer18 n) low (g18_8_ticket n)
      (by unfold buyer18 g18_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g18_8 ⟨33726434237911363099236734,58149737003040059690390169⟩ ⟨303537908141202267893130614,523347633027360537213511521⟩
    84 84 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g18_9 n) :=
    cheap (x:=buyer18 n) low (g18_9_ticket n)
      (by unfold buyer18 g18_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g18_9 ⟨1249127193996717151823612,2153693963075557766310747⟩ ⟨303537908141202267893130614,523347633027360537213511521⟩
    85 85 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g18_10 n) :=
    cheap (x:=buyer18 n) low (g18_10_ticket n)
      (by unfold buyer18 g18_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g18_10 ⟨5974536645943284238940627720947,10301051460877537453973547267843⟩ ⟨1249127193996717151823612,2153693963075557766310747⟩
    100 100 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b18 ⟨5974536645943284238940627720947,10301051460877537453973547267843⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b18) ⟨221279135034936453294097322998,381520424476945831628649898809⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b18 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer19 (n : ℕ) : ℕ := 2303765466012790647209362+3267785372425425940119552*n
private def b19 : Form := ⟨2303765466012790647209362,3267785372425425940119552⟩
private def g19_0 : Form := ⟨2059049468109421245907221350238514,2920666982925840541048404185186304⟩
private theorem g19_0_ticket (n : ℕ) : Ticket (value g19_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_1 : Form := ⟨1880548489763794136591766083750194,2667471553700568248898162945687552⟩
private theorem g19_1_ticket (n : ℕ) : Ticket (value g19_1 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_1) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_2 : Form := ⟨793356394119100651374651315696178,1125339561717427230003912492711936⟩
private theorem g19_2_ticket (n : ℕ) : Ticket (value g19_2 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_3 : Form := ⟨835799328783908505151896036289330,1185542912755808110621405753638912⟩
private theorem g19_3_ticket (n : ℕ) : Ticket (value g19_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_4 : Form := ⟨217165373589665522029277323086130,308039095855459744563698878906368⟩
private theorem g19_4_ticket (n : ℕ) : Ticket (value g19_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 19. -/
theorem pay19 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer19 n)) (budget : L*(buyer19 n) ≤ old (buyer19 n)) : Q P (buyer19 n) := by
  have paid0 : Q P (value g19_0 n) :=
    cheap (x:=buyer19 n) low (g19_0_ticket n)
      (by unfold buyer19 g19_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g19_0 ⟨13665050454430456853512090,19383245667680019896796723⟩ ⟨2420722692850992140229107043143,3433683820292512484657849089281⟩
    108 108 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g19_1 n) :=
    cheap (x:=buyer19 n) low (g19_1_ticket n)
      (by unfold buyer19 g19_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g19_1 ⟨13665050454430456853512090,19383245667680019896796723⟩ ⟨3320607260426601015403436549,4710128697246244834921603689⟩
    73 73 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g19_2 n) :=
    cheap (x:=buyer19 n) low (g19_2_ticket n)
      (by unfold buyer19 g19_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g19_2 ⟨9961821781279803046210309640,14130386091738734504764811067⟩ ⟨3320607260426601015403436549,4710128697246244834921603689⟩
    67 67 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g19_3 n) :=
    cheap (x:=buyer19 n) low (g19_3_ticket n)
      (by unfold buyer19 g19_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g19_3 ⟨1518338939381161872612455,2153693963075557766310747⟩ ⟨9961821781279803046210309640,14130386091738734504764811067⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g19_4 n) :=
    cheap (x:=buyer19 n) low (g19_4_ticket n)
      (by unfold buyer19 g19_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g19_4 ⟨21786504235658929262061963388282,30903154382632612361920641803529⟩ ⟨1518338939381161872612455,2153693963075557766310747⟩
    100 100 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b19 ⟨21786504235658929262061963388282,30903154382632612361920641803529⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b19) ⟨2420722692850992140229107043143,3433683820292512484657849089281⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b19 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer20 (n : ℕ) : ℕ := 2916475223342558010981778+3267785372425425940119552*n
private def b20 : Form := ⟨2916475223342558010981778,3267785372425425940119552⟩
private def g20_0 : Form := ⟨2606674527408016347353797134960946,2920666982925840541048404185186304⟩
private theorem g20_0_ticket (n : ℕ) : Ticket (value g20_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_1 : Form := ⟨123854909913561667411391373510706,138774113244392718938765373997056⟩
private theorem g20_1_ticket (n : ℕ) : Ticket (value g20_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_2 : Form := ⟨557347094611027503351260737415986,624483509599767235224444182986752⟩
private theorem g20_2_ticket (n : ℕ) : Ticket (value g20_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_3 : Form := ⟨1339143415921491009333845834969650,1500452748956569640005216656949248⟩
private theorem g20_3_ticket (n : ℕ) : Ticket (value g20_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_4 : Form := ⟨30963727478390416852847813593138,34693528311098179734691343499264⟩
private theorem g20_4_ticket (n : ℕ) : Ticket (value g20_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_5 : Form := ⟨274922704062564224134970862881074,308039095855459744563698878906368⟩
private theorem g20_5_ticket (n : ℕ) : Ticket (value g20_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 20. -/
theorem pay20 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer20 n)) (budget : L*(buyer20 n) ≤ old (buyer20 n)) : Q P (buyer20 n) := by
  have paid0 : Q P (value g20_0 n) :=
    cheap (x:=buyer20 n) low (g20_0_ticket n)
      (by unfold buyer20 g20_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g20_0 ⟨51898227051361381752484426,58149737003040059690390169⟩ ⟨3064538409155838231102453747383,3433683820292512484657849089281⟩
    108 108 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g20_1 n) :=
    cheap (x:=buyer20 n) low (g20_1_ticket n)
      (by unfold buyer20 g20_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g20_1 ⟨51898227051361381752484426,58149737003040059690390169⟩ ⟨51898227051361381752484441,58149737003040059690390169⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g20_2 n) :=
    cheap (x:=buyer20 n) low (g20_2_ticket n)
      (by unfold buyer20 g20_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g20_2 ⟨51898227051361381752484441,58149737003040059690390169⟩ ⟨4203756391160271921951235022,4710128697246244834921603689⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g20_3 n) :=
    cheap (x:=buyer20 n) low (g20_3_ticket n)
      (by unfold buyer20 g20_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g20_3 ⟨4203756391160271921951235022,4710128697246244834921603689⟩ ⟨17299409017120460584161461,19383245667680019896796723⟩
    69 69 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g20_4 n) :=
    cheap (x:=buyer20 n) low (g20_4_ticket n)
      (by unfold buyer20 g20_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g20_4 ⟨17299409017120460584161461,19383245667680019896796723⟩ ⟨1922156557457828953795720,2153693963075557766310747⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g20_5 n) :=
    cheap (x:=buyer20 n) low (g20_5_ticket n)
      (by unfold buyer20 g20_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g20_5 ⟨82742537047207632239766251179331,92709463147897837085761925410587⟩ ⟨1922156557457828953795720,2153693963075557766310747⟩
    100 100 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b20 ⟨82742537047207632239766251179331,92709463147897837085761925410587⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b20) ⟨3064538409155838231102453747383,3433683820292512484657849089281⟩
    64 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b20 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer21 (n : ℕ) : ℕ := 57163022470310313377170+6535570744850851880239104*n
private def b21 : Form := ⟨57163022470310313377170,6535570744850851880239104⟩
private def g21_0 : Form := ⟨51090917347905873936443472922930,5841333965851681082096808370372608⟩
private theorem g21_0_ticket (n : ℕ) : Ticket (value g21_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_1 : Form := ⟨2427560824718038339971671263282,277548226488785437877530747994112⟩
private theorem g21_1_ticket (n : ℕ) : Ticket (value g21_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_2 : Form := ⟨29130729896616460079641613388082,3330578717865425254530368975929344⟩
private theorem g21_2_ticket (n : ℕ) : Ticket (value g21_2 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_3 : Form := ⟨2304286251587825455518526059058,263453980612401802360312389697536⟩
private theorem g21_3_ticket (n : ℕ) : Ticket (value g21_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_4 : Form := ⟨1618373883145358893313224636210,185032150992523625251687165329408⟩
private theorem g21_4_ticket (n : ℕ) : Ticket (value g21_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_5 : Form := ⟨1944241524777227728093522539058,222289296141714020741513578807296⟩
private theorem g21_5_ticket (n : ℕ) : Ticket (value g21_5 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_5) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_6 : Form := ⟨14565364948308230039819034173746,1665289358932712627265184487964672⟩
private theorem g21_6_ticket (n : ℕ) : Ticket (value g21_6 n) := by
  let r := Row314JointInterior.b124416_115378[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_6) (r:=r) .b124416_115378Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_7 : Form := ⟨50574183848292465416011663666,5782254718516363289115223916544⟩
private theorem g21_7_ticket (n : ℕ) : Ticket (value g21_7 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_7) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_8 : Form := ⟨1152143125793912727758514795058,131726990306200901180156194848768⟩
private theorem g21_8_ticket (n : ℕ) : Ticket (value g21_8 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_8) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_9 : Form := ⟨14565364948308230039811347532082,1665289358932712627265184487964672⟩
private theorem g21_9_ticket (n : ℕ) : Ticket (value g21_9 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_9) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_10 : Form := ⟨5388495189036947641734343838002,616078191710919489127397757812736⟩
private theorem g21_10_ticket (n : ℕ) : Ticket (value g21_10 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_10) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 21. -/
theorem pay21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer21 n)) (budget : L*(buyer21 n) ≤ old (buyer21 n)) : Q P (buyer21 n) := by
  have paid0 : Q P (value g21_0 n) :=
    cheap (x:=buyer21 n) low (g21_0_ticket n)
      (by unfold buyer21 g21_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g21_0 ⟨508603586850664761696515,58149737003040059690390169⟩ ⟨810878396398512394862283222536,92709463147897837085761925410587⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g21_1 n) :=
    cheap (x:=buyer21 n) low (g21_1_ticket n)
      (by unfold buyer21 g21_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g21_1 ⟨508603586850664761696515,58149737003040059690390169⟩ ⟨1525810760551994285089565,174449211009120179071170507⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g21_2 n) :=
    cheap (x:=buyer21 n) low (g21_2_ticket n)
      (by unfold buyer21 g21_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g21_2 ⟨169534528950221587232066,19383245667680019896796723⟩ ⟨1525810760551994285089565,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g21_3 n) :=
    cheap (x:=buyer21 n) low (g21_3_ticket n)
      (by unfold buyer21 g21_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g21_3 ⟨18837169883357954136896,2153693963075557766310747⟩ ⟨169534528950221587232066,19383245667680019896796723⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g21_4 n) :=
    cheap (x:=buyer21 n) low (g21_4_ticket n)
      (by unfold buyer21 g21_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g21_4 ⟨18837169883357954136896,2153693963075557766310747⟩ ⟨508603586850664761696137,58149737003040059690390169⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g21_5 n) :=
    cheap (x:=buyer21 n) low (g21_5_ticket n)
      (by unfold buyer21 g21_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g21_5 ⟨508603586850664761696131,58149737003040059690390169⟩ ⟨508603586850664761696137,58149737003040059690390169⟩
    71 71 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g21_6 n) :=
    cheap (x:=buyer21 n) low (g21_6_ticket n)
      (by unfold buyer21 g21_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g21_6 ⟨18837169883357954136902,2153693963075557766310747⟩ ⟨508603586850664761696131,58149737003040059690390169⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g21_7 n) :=
    cheap (x:=buyer21 n) low (g21_7_ticket n)
      (by unfold buyer21 g21_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g21_7 ⟨18837169883357954136902,2153693963075557766310747⟩ ⟨169534528950221587231955,19383245667680019896796723⟩
    80 80 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g21_8 n) :=
    cheap (x:=buyer21 n) low (g21_8_ticket n)
      (by unfold buyer21 g21_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g21_8 ⟨169534528950221587231955,19383245667680019896796723⟩ ⟨169534528950221587231958,19383245667680019896796723⟩
    75 75 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g21_9 n) :=
    cheap (x:=buyer21 n) low (g21_9_ticket n)
      (by unfold buyer21 g21_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g21_9 ⟨169534528950221587231958,19383245667680019896796723⟩ ⟨169534528950221587232174,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g21_10 n) :=
    cheap (x:=buyer21 n) low (g21_10_ticket n)
      (by unfold buyer21 g21_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g21_10 ⟨2432635189195537184586849667601,278128389443693511257285776231761⟩ ⟨169534528950221587232174,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b21 ⟨2432635189195537184586849667601,278128389443693511257285776231761⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b21) ⟨810878396398512394862283222536,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b21 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.trans (edge8.trans (edge9.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer22 (n : ℕ) : ℕ := 465636194023488555892114+6535570744850851880239104*n
private def b22 : Form := ⟨465636194023488555892114,6535570744850851880239104⟩
private def g22_0 : Form := ⟨416174290213635941567493996071218,5841333965851681082096808370372608⟩
private theorem g22_0_ticket (n : ℕ) : Ticket (value g22_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_1 : Form := ⟨19774324980267128207317343012914,277548226488785437877530747994112⟩
private theorem g22_1_ticket (n : ℕ) : Ticket (value g22_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_2 : Form := ⟨158194599842137025658538974626866,2220385811910283503020245983952896⟩
private theorem g22_2_ticket (n : ℕ) : Ticket (value g22_2 n) := by
  let r := Row314JointInterior.b41472_31204[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_3 : Form := ⟨316389199684274051317077949846066,4440771623820567006040491967905792⟩
private theorem g22_3_ticket (n : ℕ) : Ticket (value g22_3 n) := by
  let r := Row314JointInterior.b41472_21682[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_3) (r:=r) .b41472_21682Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_4 : Form := ⟨43893382170969415712196703701298,616078191710919489127397757812736⟩
private theorem g22_4_ticket (n : ℕ) : Ticket (value g22_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 22. -/
theorem pay22 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer22 n)) (budget : L*(buyer22 n) ≤ old (buyer22 n)) : Q P (buyer22 n) := by
  have paid0 : Q P (value g22_0 n) :=
    cheap (x:=buyer22 n) low (g22_0_ticket n)
      (by unfold buyer22 g22_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g22_0 ⟨4142962149540668492345900,58149737003040059690390169⟩ ⟨244637771968226933804533465211,3433683820292512484657849089281⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g22_1 n) :=
    cheap (x:=buyer22 n) low (g22_1_ticket n)
      (by unfold buyer22 g22_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g22_1 ⟨4142962149540668492345900,58149737003040059690390169⟩ ⟨1380987383180222830781969,19383245667680019896796723⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g22_2 n) :=
    cheap (x:=buyer22 n) low (g22_2_ticket n)
      (by unfold buyer22 g22_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g22_2 ⟨1380987383180222830781969,19383245667680019896796723⟩ ⟨1006739802338382443640054860,14130386091738734504764811067⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g22_3 n) :=
    cheap (x:=buyer22 n) low (g22_3_ticket n)
      (by unfold buyer22 g22_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g22_3 ⟨4142962149540668492345909,58149737003040059690390169⟩ ⟨1006739802338382443640054860,14130386091738734504764811067⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g22_4 n) :=
    cheap (x:=buyer22 n) low (g22_4_ticket n)
      (by unfold buyer22 g22_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g22_4 ⟨6605219843142127212722403560696,92709463147897837085761925410587⟩ ⟨4142962149540668492345909,58149737003040059690390169⟩
    101 101 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b22 ⟨6605219843142127212722403560696,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b22) ⟨244637771968226933804533465211,3433683820292512484657849089281⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b22 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer23 (n : ℕ) : ℕ := 1282582537129845040922002+6535570744850851880239104*n
private def b23 : Form := ⟨1282582537129845040922002,6535570744850851880239104⟩
private def g23_0 : Form := ⟨214938944239705514405548886460466,1095250118597190202893151569444864⟩
private theorem g23_0_ticket (n : ℕ) : Ticket (value g23_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_1 : Form := ⟨1240845782793915921553884250411570,6322895534697643256647497352740864⟩
private theorem g23_1_ticket (n : ℕ) : Ticket (value g23_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_2 : Form := ⟨326807119748191847652051823399474,1665289358932712627265184487964672⟩
private theorem g23_2_ticket (n : ℕ) : Ticket (value g23_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_3 : Form := ⟨993797507435410444496464321032754,5064028027728422535017606217203712⟩
private theorem g23_3_ticket (n : ℕ) : Ticket (value g23_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_4 : Form := ⟨413615260931305307184628142680882,2107631844899214418882499117580288⟩
private theorem g23_4_ticket (n : ℕ) : Ticket (value g23_4 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_5 : Form := ⟨120903156134834351853121423427890,616078191710919489127397757812736⟩
private theorem g23_5_ticket (n : ℕ) : Ticket (value g23_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 23. -/
theorem pay23 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer23 n)) (budget : L*(buyer23 n) ≤ old (buyer23 n)) : Q P (buyer23 n) := by
  have paid0 : Q P (value g23_0 n) :=
    cheap (x:=buyer23 n) low (g23_0_ticket n)
      (by unfold buyer23 g23_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g23_0 ⟨1267964363880075105960518,6461081889226673298932241⟩ ⟨224616083168263664795588200457,1144561273430837494885949696427⟩
    105 105 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g23_1 n) :=
    cheap (x:=buyer23 n) low (g23_1_ticket n)
      (by unfold buyer23 g23_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g23_1 ⟨1267964363880075105960518,6461081889226673298932241⟩ ⟨34235037824762027860933979,174449211009120179071170507⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g23_2 n) :=
    cheap (x:=buyer23 n) low (g23_2_ticket n)
      (by unfold buyer23 g23_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g23_2 ⟨11411679274920675953644661,58149737003040059690390169⟩ ⟨34235037824762027860933979,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g23_3 n) :=
    cheap (x:=buyer23 n) low (g23_3_ticket n)
      (by unfold buyer23 g23_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g23_3 ⟨924346021268574752245217543,4710128697246244834921603689⟩ ⟨11411679274920675953644661,58149737003040059690390169⟩
    66 66 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g23_4 n) :=
    cheap (x:=buyer23 n) low (g23_4_ticket n)
      (by unfold buyer23 g23_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g23_4 ⟨1267964363880075105960520,6461081889226673298932241⟩ ⟨924346021268574752245217543,4710128697246244834921603689⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g23_5 n) :=
    cheap (x:=buyer23 n) low (g23_5_ticket n)
      (by unfold buyer23 g23_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g23_5 ⟨18193902736629356848442644237019,92709463147897837085761925410587⟩ ⟨1267964363880075105960520,6461081889226673298932241⟩
    101 101 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b23 ⟨18193902736629356848442644237019,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b23) ⟨224616083168263664795588200457,1144561273430837494885949696427⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b23 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths2
