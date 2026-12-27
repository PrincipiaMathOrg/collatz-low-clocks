import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths7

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


abbrev buyer56 (n : ℕ) : ℕ := 20276585014352633317866898+26142282979403407520956416*n
private def b56 : Form := ⟨20276585014352633317866898,26142282979403407520956416⟩
private def g56_0 : Form := ⟨18122717874201544221673444368763186,23365335863406724328387233481490432⟩
private theorem g56_0_ticket (n : ℕ) : Ticket (value g56_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_1 : Form := ⟨574061591016265324515721575911218,740128603970094501006748661317632⟩
private theorem g56_1_ticket (n : ℕ) : Ticket (value g56_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_2 : Form := ⟨574061591016265324515721458633010,740128603970094501006748661317632⟩
private theorem g56_2_ticket (n : ℕ) : Ticket (value g56_2 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_2) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_3 : Form := ⟨861092386524397986773582191129138,1110192905955141751510122991976448⟩
private theorem g56_3_ticket (n : ℕ) : Ticket (value g56_3 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_3) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_4 : Form := ⟨1722184773048795973547164382136370,2220385811910283503020245983952896⟩
private theorem g56_4_ticket (n : ℕ) : Ticket (value g56_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_5 : Form := ⟨4592492728130122596125757797091634,5921028831760756008053989290541056⟩
private theorem g56_5_ticket (n : ℕ) : Ticket (value g56_5 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_5) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_6 : Form := ⟨459767834308803319598100272493106,592771456377904055310702876819456⟩
private theorem g56_6_ticket (n : ℕ) : Ticket (value g56_6 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_6) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_7 : Form := ⟨430546193262198993386789831586610,555096452977570875755061495988224⟩
private theorem g56_7_ticket (n : ℕ) : Ticket (value g56_7 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_7) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g56_8 : Form := ⟨1911380400794694117129621157071154,2464312766843677956509591031250944⟩
private theorem g56_8_ticket (n : ℕ) : Ticket (value g56_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g56_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 56. -/
theorem pay56 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer56 n)) (budget : L*(buyer56 n) ≤ old (buyer56 n)) : Q P (buyer56 n) := by
  have paid0 : Q P (value g56_0 n) :=
    cheap (x:=buyer56 n) low (g56_0_ticket n)
      (by unfold buyer56 g56_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g56_0 ⟨45102338110001462357210275,58149737003040059690390169⟩ ⟨2663247963057476350730909629274,3433683820292512484657849089281⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g56_1 n) :=
    cheap (x:=buyer56 n) low (g56_1_ticket n)
      (by unfold buyer56 g56_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g56_1 ⟨5011370901111273595245586,6461081889226673298932241⟩ ⟨45102338110001462357210275,58149737003040059690390169⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g56_2 n) :=
    cheap (x:=buyer56 n) low (g56_2_ticket n)
      (by unfold buyer56 g56_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g56_2 ⟨5011370901111273595245586,6461081889226673298932241⟩ ⟨135307014330004387071630788,174449211009120179071170507⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g56_3 n) :=
    cheap (x:=buyer56 n) low (g56_3_ticket n)
      (by unfold buyer56 g56_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g56_3 ⟨1217763128970039483644677094,1570042899082081611640534563⟩ ⟨135307014330004387071630788,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g56_4 n) :=
    cheap (x:=buyer56 n) low (g56_4_ticket n)
      (by unfold buyer56 g56_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g56_4 ⟨1217763128970039483644677094,1570042899082081611640534563⟩ ⟨556818989012363732805065,717897987691852588770249⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g56_5 n) :=
    cheap (x:=buyer56 n) low (g56_5_ticket n)
      (by unfold buyer56 g56_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g56_5 ⟨15034112703333820785736711,19383245667680019896796723⟩ ⟨556818989012363732805065,717897987691852588770249⟩
    90 90 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g56_6 n) :=
    cheap (x:=buyer56 n) low (g56_6_ticket n)
      (by unfold buyer56 g56_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g56_6 ⟨135307014330004387071630391,174449211009120179071170507⟩ ⟨15034112703333820785736711,19383245667680019896796723⟩
    74 74 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g56_7 n) :=
    cheap (x:=buyer56 n) low (g56_7_ticket n)
      (by unfold buyer56 g56_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g56_7 ⟨45102338110001462357210278,58149737003040059690390169⟩ ⟨135307014330004387071630391,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g56_8 n) :=
    cheap (x:=buyer56 n) low (g56_8_ticket n)
      (by unfold buyer56 g56_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g56_8 ⟨647169255022966753227611039913460,834385168331080533771857328695283⟩ ⟨45102338110001462357210278,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b56 ⟨647169255022966753227611039913460,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b56) ⟨2663247963057476350730909629274,3433683820292512484657849089281⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b56 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer57 (n : ℕ) : ℕ := 23544370386778059257986450+26142282979403407520956416*n
private def b57 : Form := ⟨23544370386778059257986450,26142282979403407520956416⟩
private def g57_0 : Form := ⟨15782538642845538572041386616521778,17524001897555043246290425111117824⟩
private theorem g57_0_ticket (n : ℕ) : Ticket (value g57_0 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_0) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_1 : Form := ⟨15997863996300651291397564951990834,17763086495282268024161967871623168⟩
private theorem g57_1_ticket (n : ℕ) : Ticket (value g57_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_2 : Form := ⟨21330485328400868388530085915354418,23684115327043024032215957162164224⟩
private theorem g57_2_ticket (n : ℕ) : Ticket (value g57_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_3 : Form := ⟨8998798497919116351411129995268658,9991736153596275763591106927788032⟩
private theorem g57_3_ticket (n : ℕ) : Ticket (value g57_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_4 : Form := ⟨10665242664200434194265042912938034,11842057663521512016107978581082112⟩
private theorem g57_4_ticket (n : ℕ) : Ticket (value g57_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g57_5 : Form := ⟨2219419496650153861693320035977522,2464312766843677956509591031250944⟩
private theorem g57_5_ticket (n : ℕ) : Ticket (value g57_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g57_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 57. -/
theorem pay57 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer57 n)) (budget : L*(buyer57 n) ≤ old (buyer57 n)) : Q P (buyer57 n) := by
  have paid0 : Q P (value g57_0 n) :=
    cheap (x:=buyer57 n) low (g57_0_ticket n)
      (by unfold buyer57 g57_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g57_0 ⟨27832125965346363701818266888905,30903154382632612361920641803529⟩ ⟨157113165706144409455527140,174449211009120179071170507⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g57_1 n) :=
    cheap (x:=buyer57 n) low (g57_1_ticket n)
      (by unfold buyer57 g57_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g57_1 ⟨157113165706144409455527140,174449211009120179071170507⟩ ⟨1414018491355299685099744295,1570042899082081611640534563⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g57_2 n) :=
    cheap (x:=buyer57 n) low (g57_2_ticket n)
      (by unfold buyer57 g57_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g57_2 ⟨1414018491355299685099744295,1570042899082081611640534563⟩ ⟨12726166422197697165897697874,14130386091738734504764811067⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g57_3 n) :=
    cheap (x:=buyer57 n) low (g57_3_ticket n)
      (by unfold buyer57 g57_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g57_3 ⟨52371055235381469818509045,58149737003040059690390169⟩ ⟨12726166422197697165897697874,14130386091738734504764811067⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g57_4 n) :=
    cheap (x:=buyer57 n) low (g57_4_ticket n)
      (by unfold buyer57 g57_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g57_4 ⟨52371055235381469818509045,58149737003040059690390169⟩ ⟨17457018411793823272836350,19383245667680019896796723⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g57_5 n) :=
    cheap (x:=buyer57 n) low (g57_5_ticket n)
      (by unfold buyer57 g57_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g57_5 ⟨751467401064351819949093206000371,834385168331080533771857328695283⟩ ⟨17457018411793823272836350,19383245667680019896796723⟩
    103 103 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b57 ⟨751467401064351819949093206000371,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b57) ⟨27832125965346363701818266888905,30903154382632612361920641803529⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b57 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer58 (n : ℕ) : ℕ := 23748606972554648379243922+26142282979403407520956416*n
private def b58 : Form := ⟨23748606972554648379243922,26142282979403407520956416⟩
private def g58_0 : Form := ⟨21225926543560249796537373815523634,23365335863406724328387233481490432⟩
private theorem g58_0_ticket (n : ℕ) : Ticket (value g58_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_1 : Form := ⟨1008539881846565250646020632741938,1110192905955141751510122991976448⟩
private theorem g58_1_ticket (n : ℕ) : Ticket (value g58_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_2 : Form := ⟨6807644202464315441860638916979506,7493802115197206822693330195841024⟩
private theorem g58_2_ticket (n : ℕ) : Ticket (value g58_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_3 : Form := ⟨16356794535779433696550653782766130,18005432987478835680062599883390976⟩
private theorem g58_3_ticket (n : ℕ) : Ticket (value g58_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_4 : Form := ⟨3025619645539695751938061728854578,3330578717865425254530368975929344⟩
private theorem g58_4_ticket (n : ℕ) : Ticket (value g58_4 n) := by
  let r := Row314JointInterior.b41472_6834[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_5 : Form := ⟨21515517479393392013781754105451314,23684115327043024032215957162164224⟩
private theorem g58_5_ticket (n : ℕ) : Ticket (value g58_5 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_5) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_6 : Form := ⟨567303683538692953488386094305842,624483509599767235224444182986752⟩
private theorem g58_6_ticket (n : ℕ) : Ticket (value g58_6 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_6) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_7 : Form := ⟨1615485880076981105832161987899954,1778314369133712165932108630458368⟩
private theorem g58_7_ticket (n : ℕ) : Ticket (value g58_7 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_7) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_8 : Form := ⟨126067485230820656330752467415090,138774113244392718938765373997056⟩
private theorem g58_8_ticket (n : ℕ) : Ticket (value g58_8 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_8) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g58_9 : Form := ⟨2238671940141120095728551215909170,2464312766843677956509591031250944⟩
private theorem g58_9_ticket (n : ℕ) : Ticket (value g58_9 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g58_9) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 58. -/
theorem pay58 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer58 n)) (budget : L*(buyer58 n) ≤ old (buyer58 n)) : Q P (buyer58 n) := by
  have paid0 : Q P (value g58_0 n) :=
    cheap (x:=buyer58 n) low (g58_0_ticket n)
      (by unfold buyer58 g58_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g58_0 ⟨158476050167153160854520658,174449211009120179071170507⟩ ⟨9357852286320226995298590634331,10301051460877537453973547267843⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g58_1 n) :=
    cheap (x:=buyer58 n) low (g58_1_ticket n)
      (by unfold buyer58 g58_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g58_1 ⟨158476050167153160854520658,174449211009120179071170507⟩ ⟨1426284451504378447690685969,1570042899082081611640534563⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g58_2 n) :=
    cheap (x:=buyer58 n) low (g58_2_ticket n)
      (by unfold buyer58 g58_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g58_2 ⟨1426284451504378447690685969,1570042899082081611640534563⟩ ⟨115529040571854654262945552837,127173474825648610542883299603⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g58_3 n) :=
    cheap (x:=buyer58 n) low (g58_3_ticket n)
      (by unfold buyer58 g58_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g58_3 ⟨115529040571854654262945552837,127173474825648610542883299603⟩ ⟨475428150501459482563561946,523347633027360537213511521⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g58_4 n) :=
    cheap (x:=buyer58 n) low (g58_4_ticket n)
      (by unfold buyer58 g58_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g58_4 ⟨52825350055717720284840224,58149737003040059690390169⟩ ⟨475428150501459482563561946,523347633027360537213511521⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g58_5 n) :=
    cheap (x:=buyer58 n) low (g58_5_ticket n)
      (by unfold buyer58 g58_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g58_5 ⟨52825350055717720284840224,58149737003040059690390169⟩ ⟨1426284451504378447690684627,1570042899082081611640534563⟩
    92 92 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g58_6 n) :=
    cheap (x:=buyer58 n) low (g58_6_ticket n)
      (by unfold buyer58 g58_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g58_6 ⟨52825350055717720284840173,58149737003040059690390169⟩ ⟨1426284451504378447690684627,1570042899082081611640534563⟩
    82 82 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g58_7 n) :=
    cheap (x:=buyer58 n) low (g58_7_ticket n)
      (by unfold buyer58 g58_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g58_7 ⟨475428150501459482563561550,523347633027360537213511521⟩ ⟨52825350055717720284840173,58149737003040059690390169⟩
    74 74 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g58_8 n) :=
    cheap (x:=buyer58 n) low (g58_8_ticket n)
      (by unfold buyer58 g58_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g58_8 ⟨158476050167153160854520665,174449211009120179071170507⟩ ⟨475428150501459482563561550,523347633027360537213511521⟩
    83 83 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g58_9 n) :=
    cheap (x:=buyer58 n) low (g58_9_ticket n)
      (by unfold buyer58 g58_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g58_9 ⟨757986035191938386619185841380801,834385168331080533771857328695283⟩ ⟨158476050167153160854520665,174449211009120179071170507⟩
    103 103 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b58 ⟨757986035191938386619185841380801,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b58) ⟨9357852286320226995298590634331,10301051460877537453973547267843⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b58 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer59 (n : ℕ) : ℕ := 25995209416097128713076114+26142282979403407520956416*n
private def b59 : Form := ⟨25995209416097128713076114,26142282979403407520956416⟩
private def g59_0 : Form := ⟨23233885094321765168508151692839218,23365335863406724328387233481490432⟩
private theorem g59_0_ticket (n : ℕ) : Ticket (value g59_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_1 : Form := ⟨16766196348912919657168155708639538,16861054759193715351059992940642304⟩
private theorem g59_1_ticket (n : ℕ) : Ticket (value g59_1 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_1) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_2 : Form := ⟨7451642821739075403185846980684594,7493802115197206822693330195841024⟩
private theorem g59_2_ticket (n : ℕ) : Ticket (value g59_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_3 : Form := ⟨8831576677616681959331373293314354,8881543247641134012080983935811584⟩
private theorem g59_3_ticket (n : ℕ) : Ticket (value g59_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_4 : Form := ⟨23550871140311151891550293410314546,23684115327043024032215957162164224⟩
private theorem g59_4_ticket (n : ℕ) : Ticket (value g59_4 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_4) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_5 : Form := ⟨4415788338808340979665680003227442,4440771623820567006040491967905792⟩
private theorem g59_5_ticket (n : ℕ) : Ticket (value g59_5 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_5) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g59_6 : Form := ⟨2450448818541748670116094195157298,2464312766843677956509591031250944⟩
private theorem g59_6_ticket (n : ℕ) : Ticket (value g59_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g59_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 59. -/
theorem pay59 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer59 n)) (budget : L*(buyer59 n) ≤ old (buyer59 n)) : Q P (buyer59 n) := by
  have paid0 : Q P (value g59_0 n) :=
    cheap (x:=buyer59 n) low (g59_0_ticket n)
      (by unfold buyer59 g59_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g59_0 ⟨57822593079416475414483125,58149737003040059690390169⟩ ⟨30729296688718171110748327057985,30903154382632612361920641803529⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g59_1 n) :=
    cheap (x:=buyer59 n) low (g59_1_ticket n)
      (by unfold buyer59 g59_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g59_1 ⟨57822593079416475414483125,58149737003040059690390169⟩ ⟨4683630039432734508573132830,4710128697246244834921603689⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g59_2 n) :=
    cheap (x:=buyer59 n) low (g59_2_ticket n)
      (by unfold buyer59 g59_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g59_2 ⟨173467779238249426243449379,174449211009120179071170507⟩ ⟨4683630039432734508573132830,4710128697246244834921603689⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g59_3 n) :=
    cheap (x:=buyer59 n) low (g59_3_ticket n)
      (by unfold buyer59 g59_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g59_3 ⟨713859173819956486598557,717897987691852588770249⟩ ⟨173467779238249426243449379,174449211009120179071170507⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g59_4 n) :=
    cheap (x:=buyer59 n) low (g59_4_ticket n)
      (by unfold buyer59 g59_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g59_4 ⟨57822593079416475414483029,58149737003040059690390169⟩ ⟨713859173819956486598557,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g59_5 n) :=
    cheap (x:=buyer59 n) low (g59_5_ticket n)
      (by unfold buyer59 g59_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g59_5 ⟨57822593079416475414483127,58149737003040059690390169⟩ ⟨57822593079416475414483029,58149737003040059690390169⟩
    88 88 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g59_6 n) :=
    cheap (x:=buyer59 n) low (g59_6_ticket n)
      (by unfold buyer59 g59_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g59_6 ⟨92187890066154513332244981173951,92709463147897837085761925410587⟩ ⟨57822593079416475414483127,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b59 ⟨92187890066154513332244981173951,92709463147897837085761925410587⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b59) ⟨30729296688718171110748327057985,30903154382632612361920641803529⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b59 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer60 (n : ℕ) : ℕ := 14557960612608137922657682+52284565958806815041912832*n
private def b60 : Form := ⟨14557960612608137922657682,52284565958806815041912832⟩
private def g60_0 : Form := ⟨13011550654081323274838737044687154,46730671726813448656774466962980864⟩
private theorem g60_0_ticket (n : ℕ) : Ticket (value g60_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_1 : Form := ⟨6594535342364914438727925275691058,23684115327043024032215957162164224⟩
private theorem g60_1_ticket (n : ℕ) : Ticket (value g60_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g60_2 : Form := ⟨1372311983047639564143148118985010,4928625533687355913019182062501888⟩
private theorem g60_2_ticket (n : ℕ) : Ticket (value g60_2 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g60_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 60. -/
theorem pay60 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer60 n)) (budget : L*(buyer60 n) ≤ old (buyer60 n)) : Q P (buyer60 n) := by
  have paid0 : Q P (value g60_0 n) :=
    cheap (x:=buyer60 n) low (g60_0_ticket n)
      (by unfold buyer60 g60_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g60_0 ⟨16191041570293224649968713,58149737003040059690390169⟩ ⟨2868194441052733867068007711490,10301051460877537453973547267843⟩
    112 112 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g60_1 n) :=
    cheap (x:=buyer60 n) low (g60_1_ticket n)
      (by unfold buyer60 g60_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g60_1 ⟨16191041570293224649968713,58149737003040059690390169⟩ ⟨5397013856764408216656238,19383245667680019896796723⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g60_2 n) :=
    cheap (x:=buyer60 n) low (g60_2_ticket n)
      (by unfold buyer60 g60_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g60_2 ⟨77441249908423814410836208210229,278128389443693511257285776231761⟩ ⟨5397013856764408216656238,19383245667680019896796723⟩
    104 104 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b60 ⟨77441249908423814410836208210229,278128389443693511257285776231761⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b60) ⟨2868194441052733867068007711490,10301051460877537453973547267843⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b60 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer61 (n : ℕ) : ℕ := 17825745985033563862777234+52284565958806815041912832*n
private def b61 : Form := ⟨17825745985033563862777234,52284565958806815041912832⟩
private def g61_0 : Form := ⟨15932217637007163815887141229873458,46730671726813448656774466962980864⟩
private theorem g61_0_ticket (n : ℕ) : Ticket (value g61_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_1 : Form := ⟨504674534394068965046338888912690,1480257207940189002013497322635264⟩
private theorem g61_1_ticket (n : ℕ) : Ticket (value g61_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_2 : Form := ⟨11497116736664883609961907815821874,33722109518387430702119985881284608⟩
private theorem g61_2_ticket (n : ℕ) : Ticket (value g61_2 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_3 : Form := ⟨3028047206364413790278033295053362,8881543247641134012080983935811584⟩
private theorem g61_3_ticket (n : ℕ) : Ticket (value g61_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g61_4 : Form := ⟨1680351078903099308706846997891378,4928625533687355913019182062501888⟩
private theorem g61_4_ticket (n : ℕ) : Ticket (value g61_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g61_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 61. -/
theorem pay61 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer61 n)) (budget : L*(buyer61 n) ≤ old (buyer61 n)) : Q P (buyer61 n) := by
  have paid0 : Q P (value g61_0 n) :=
    cheap (x:=buyer61 n) low (g61_0_ticket n)
      (by unfold buyer61 g61_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g61_0 ⟨6608466710994409460206033,19383245667680019896796723⟩ ⟨31608091416218219621472189741572,92709463147897837085761925410587⟩
    112 112 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g61_1 n) :=
    cheap (x:=buyer61 n) low (g61_1_ticket n)
      (by unfold buyer61 g61_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g61_1 ⟨19825400132983228380618097,58149737003040059690390169⟩ ⟨6608466710994409460206033,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g61_2 n) :=
    cheap (x:=buyer61 n) low (g61_2_ticket n)
      (by unfold buyer61 g61_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g61_2 ⟨59476200398949685141854290,174449211009120179071170507⟩ ⟨19825400132983228380618097,58149737003040059690390169⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g61_3 n) :=
    cheap (x:=buyer61 n) low (g61_3_ticket n)
      (by unfold buyer61 g61_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g61_3 ⟨59476200398949685141854290,174449211009120179071170507⟩ ⟨19825400132983228380618100,58149737003040059690390169⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g61_4 n) :=
    cheap (x:=buyer61 n) low (g61_4_ticket n)
      (by unfold buyer61 g61_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g61_4 ⟨31608091416218219621472189741571,92709463147897837085761925410587⟩ ⟨19825400132983228380618100,58149737003040059690390169⟩
    104 104 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b61 ⟨31608091416218219621472189741571,92709463147897837085761925410587⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b61) ⟨31608091416218219621472189741572,92709463147897837085761925410587⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b61 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer62 (n : ℕ) : ℕ := 21706241114788757166669202+52284565958806815041912832*n
private def b62 : Form := ⟨21706241114788757166669202,52284565958806815041912832⟩
private def g62_0 : Form := ⟨3637595564855924898446647540975666,8762000948777521623145212555558912⟩
private theorem g62_0_ticket (n : ℕ) : Ticket (value g62_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g62_1 : Form := ⟨2046147505231457755376239416592690,4928625533687355913019182062501888⟩
private theorem g62_1_ticket (n : ℕ) : Ticket (value g62_1 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g62_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 62. -/
theorem pay62 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer62 n)) (budget : L*(buyer62 n) ≤ old (buyer62 n)) : Q P (buyer62 n) := by
  have paid0 : Q P (value g62_0 n) :=
    cheap (x:=buyer62 n) low (g62_0_ticket n)
      (by unfold buyer62 g62_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g62_0 ⟨8047066975392535936921415,19383245667680019896796723⟩ ⟨38488871884226262217681082643139,92709463147897837085761925410587⟩
    108 108 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g62_1 n) :=
    cheap (x:=buyer62 n) low (g62_1_ticket n)
      (by unfold buyer62 g62_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g62_1 ⟨12829623961408754072560360881046,30903154382632612361920641803529⟩ ⟨8047066975392535936921415,19383245667680019896796723⟩
    104 104 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b62 ⟨12829623961408754072560360881046,30903154382632612361920641803529⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b62) ⟨38488871884226262217681082643139,92709463147897837085761925410587⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b62 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer63 (n : ℕ) : ℕ := 40700243592011545443614098+52284565958806815041912832*n
private def b63 : Form := ⟨40700243592011545443614098,52284565958806815041912832⟩
private def g63_0 : Form := ⟨106572909719203264462576076181298,136906264824648775361643946180608⟩
private theorem g63_0_ticket (n : ℕ) : Ticket (value g63_0 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_0) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_1 : Form := ⟨1944484418589584040158474115048754,2497934038399068940897776731947008⟩
private theorem g63_1_ticket (n : ℕ) : Ticket (value g63_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_2 : Form := ⟨12458752217154551647929441788473906,16004829322203409493388977674125312⟩
private theorem g63_2_ticket (n : ℕ) : Ticket (value g63_2 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_3 : Form := ⟨5185291782905557440422597528103730,6661157435730850509060737951858688⟩
private theorem g63_3_ticket (n : ℕ) : Ticket (value g63_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_4 : Form := ⟨13827444754414819841126926757208370,17763086495282268024161967871623168⟩
private theorem g63_4_ticket (n : ℕ) : Ticket (value g63_4 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_4) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_5 : Form := ⟨432107648575463120035216472803378,555096452977570875755061495988224⟩
private theorem g63_5_ticket (n : ℕ) : Ticket (value g63_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g63_6 : Form := ⟨3836624749891317520652739150235954,4928625533687355913019182062501888⟩
private theorem g63_6_ticket (n : ℕ) : Ticket (value g63_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g63_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 63. -/
theorem pay63 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer63 n)) (budget : L*(buyer63 n) ≤ old (buyer63 n)) : Q P (buyer63 n) := by
  have paid0 : Q P (value g63_0 n) :=
    cheap (x:=buyer63 n) low (g63_0_ticket n)
      (by unfold buyer63 g63_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g63_0 ⟨24056160514474507782164344036235,30903154382632612361920641803529⟩ ⟨135797730215439763485491381,174449211009120179071170507⟩
    102 102 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g63_1 n) :=
    cheap (x:=buyer63 n) low (g63_1_ticket n)
      (by unfold buyer63 g63_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g63_1 ⟨15088636690604418165054598,19383245667680019896796723⟩ ⟨135797730215439763485491381,174449211009120179071170507⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g63_2 n) :=
    cheap (x:=buyer63 n) low (g63_2_ticket n)
      (by unfold buyer63 g63_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g63_2 ⟨1222179571938957871369422403,1570042899082081611640534563⟩ ⟨15088636690604418165054598,19383245667680019896796723⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g63_3 n) :=
    cheap (x:=buyer63 n) low (g63_3_ticket n)
      (by unfold buyer63 g63_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g63_3 ⟨135797730215439763485491395,174449211009120179071170507⟩ ⟨1222179571938957871369422403,1570042899082081611640534563⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g63_4 n) :=
    cheap (x:=buyer63 n) low (g63_4_ticket n)
      (by unfold buyer63 g63_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g63_4 ⟨15088636690604418165054599,19383245667680019896796723⟩ ⟨135797730215439763485491395,174449211009120179071170507⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g63_5 n) :=
    cheap (x:=buyer63 n) low (g63_5_ticket n)
      (by unfold buyer63 g63_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g63_5 ⟨15088636690604418165054599,19383245667680019896796723⟩ ⟨45265910071813254495163799,58149737003040059690390169⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g63_6 n) :=
    cheap (x:=buyer63 n) low (g63_6_ticket n)
      (by unfold buyer63 g63_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g63_6 ⟨72168481543423523346493032108703,92709463147897837085761925410587⟩ ⟨45265910071813254495163799,58149737003040059690390169⟩
    104 104 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b63 ⟨72168481543423523346493032108703,92709463147897837085761925410587⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b63) ⟨24056160514474507782164344036235,30903154382632612361920641803529⟩
    68 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b63 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths7
