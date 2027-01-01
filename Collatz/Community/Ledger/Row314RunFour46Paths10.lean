import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths10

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


abbrev buyer80 (n : ℕ) : ℕ := 9758400846858293573107090+13071141489701703760478208*n
private def b80 : Form := ⟨9758400846858293573107090,13071141489701703760478208⟩
private def g80_0 : Form := ⟨1635341441795436558782604828084274,2190500237194380405786303138889728⟩
private theorem g80_0_ticket (n : ℕ) : Ticket (value g80_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_1 : Form := ⟨276275473012672615126287426930994,370064301985047250503374330658816⟩
private theorem g80_1_ticket (n : ℕ) : Ticket (value g80_1 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_1) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_2 : Form := ⟨2240358179524654346547383356994098,3000905497913139280010433313898496⟩
private theorem g80_2_ticket (n : ℕ) : Ticket (value g80_2 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_3 : Form := ⟨932429721417770076051220061727538,1248967019199534470448888365973504⟩
private theorem g80_3_ticket (n : ℕ) : Ticket (value g80_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_4 : Form := ⟨1864859442835540152102440745544498,2497934038399068940897776731947008⟩
private theorem g80_4_ticket (n : ℕ) : Ticket (value g80_4 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_5 : Form := ⟨4480716359049308693094768210457138,6001810995826278560020866627796992⟩
private theorem g80_5_ticket (n : ℕ) : Ticket (value g80_5 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_5) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_6 : Form := ⟨103603302379752230672357814044722,138774113244392718938765373997056⟩
private theorem g80_6_ticket (n : ℕ) : Ticket (value g80_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g80_7 : Form := ⟨919879561009933064315215390591282,1232156383421838978254795515625472⟩
private theorem g80_7_ticket (n : ℕ) : Ticket (value g80_7 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g80_7) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 80. -/
theorem pay80 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer80 n)) (budget : L*(buyer80 n) ≤ old (buyer80 n)) : Q P (buyer80 n) := by
  have paid0 : Q P (value g80_0 n) :=
    cheap (x:=buyer80 n) low (g80_0_ticket n)
      (by unfold buyer80 g80_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g80_0 ⟨14470769908456375560769903,19383245667680019896796723⟩ ⟨7690360430919964684391118958549,10301051460877537453973547267843⟩
    106 106 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g80_1 n) :=
    cheap (x:=buyer80 n) low (g80_1_ticket n)
      (by unfold buyer80 g80_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g80_1 ⟨14470769908456375560769903,19383245667680019896796723⟩ ⟨130236929176107380046929057,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g80_2 n) :=
    cheap (x:=buyer80 n) low (g80_2_ticket n)
      (by unfold buyer80 g80_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g80_2 ⟨1172132362584966420422361505,1570042899082081611640534563⟩ ⟨130236929176107380046929057,174449211009120179071170507⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g80_3 n) :=
    cheap (x:=buyer80 n) low (g80_3_ticket n)
      (by unfold buyer80 g80_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g80_3 ⟨130236929176107380046929144,174449211009120179071170507⟩ ⟨1172132362584966420422361505,1570042899082081611640534563⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g80_4 n) :=
    cheap (x:=buyer80 n) low (g80_4_ticket n)
      (by unfold buyer80 g80_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g80_4 ⟨130236929176107380046929144,174449211009120179071170507⟩ ⟨10549191263264697783801257059,14130386091738734504764811067⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g80_5 n) :=
    cheap (x:=buyer80 n) low (g80_5_ticket n)
      (by unfold buyer80 g80_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g80_5 ⟨10549191263264697783801257059,14130386091738734504764811067⟩ ⟨14470769908456375560769900,19383245667680019896796723⟩
    71 71 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g80_6 n) :=
    cheap (x:=buyer80 n) low (g80_6_ticket n)
      (by unfold buyer80 g80_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g80_6 ⟨14470769908456375560769900,19383245667680019896796723⟩ ⟨4823589969485458520256635,6461081889226673298932241⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g80_7 n) :=
    cheap (x:=buyer80 n) low (g80_7_ticket n)
      (by unfold buyer80 g80_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g80_7 ⟨23071081292759894053173356875646,30903154382632612361920641803529⟩ ⟨4823589969485458520256635,6461081889226673298932241⟩
    102 102 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b80 ⟨23071081292759894053173356875646,30903154382632612361920641803529⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b80) ⟨7690360430919964684391118958549,10301051460877537453973547267843⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b80 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer81 (n : ℕ) : ℕ := 6082142302879689390472594+26142282979403407520956416*n
private def b81 : Form := ⟨6082142302879689390472594,26142282979403407520956416⟩
private def g81_0 : Form := ⟨1290005050888216916282371835782450,5544703725398275402146579820314624⟩
private theorem g81_0_ticket (n : ℕ) : Ticket (value g81_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_1 : Form := ⟨3099507985428805366599825513072946,13322314871461701018121475903717376⟩
private theorem g81_1_ticket (n : ℕ) : Ticket (value g81_1 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_1) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_2 : Form := ⟨344389776158756151844423463264050,1480257207940189002013497322635264⟩
private theorem g81_2_ticket (n : ℕ) : Ticket (value g81_2 n) := by
  let r := Row314JointInterior.b41472_15538[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_2) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_3 : Form := ⟨64573083029766778470829392468274,277548226488785437877530747994112⟩
private theorem g81_3_ticket (n : ℕ) : Ticket (value g81_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_4 : Form := ⟨129146166059533556941658784936754,555096452977570875755061495988224⟩
private theorem g81_4_ticket (n : ℕ) : Ticket (value g81_4 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g81_5 : Form := ⟨573335578172540851681054151821618,2464312766843677956509591031250944⟩
private theorem g81_5_ticket (n : ℕ) : Ticket (value g81_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g81_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 81. -/
theorem pay81 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer81 n)) (budget : L*(buyer81 n) ≤ old (buyer81 n)) : Q P (buyer81 n) := by
  have paid0 : Q P (value g81_0 n) :=
    cheap (x:=buyer81 n) low (g81_0_ticket n)
      (by unfold buyer81 g81_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g81_0 ⟨64708061051900123218724293657817,278128389443693511257285776231761⟩ ⟨40586544289896164841581219,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g81_1 n) :=
    cheap (x:=buyer81 n) low (g81_1_ticket n)
      (by unfold buyer81 g81_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g81_1 ⟨55674272002601049165406,239299329230617529590083⟩ ⟨40586544289896164841581219,174449211009120179071170507⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g81_2 n) :=
    cheap (x:=buyer81 n) low (g81_2_ticket n)
      (by unfold buyer81 g81_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g81_2 ⟨55674272002601049165406,239299329230617529590083⟩ ⟨121759632869688494524742354,523347633027360537213511521⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g81_3 n) :=
    cheap (x:=buyer81 n) low (g81_3_ticket n)
      (by unfold buyer81 g81_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g81_3 ⟨40586544289896164841580780,174449211009120179071170507⟩ ⟨121759632869688494524742354,523347633027360537213511521⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g81_4 n) :=
    cheap (x:=buyer81 n) low (g81_4_ticket n)
      (by unfold buyer81 g81_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g81_4 ⟨13528848096632054947193740,58149737003040059690390169⟩ ⟨40586544289896164841580780,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g81_5 n) :=
    cheap (x:=buyer81 n) low (g81_5_ticket n)
      (by unfold buyer81 g81_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g81_5 ⟨21569353683966707739574764552605,92709463147897837085761925410587⟩ ⟨13528848096632054947193740,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b81 ⟨21569353683966707739574764552605,92709463147897837085761925410587⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b81) ⟨64708061051900123218724293657817,278128389443693511257285776231761⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b81 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer82 (n : ℕ) : ℕ := 10166874018411471815622034+26142282979403407520956416*n
private def b82 : Form := ⟨10166874018411471815622034,26142282979403407520956416⟩
private def g82_0 : Form := ⟨2156365007981697447867774932706610,5544703725398275402146579820314624⟩
private theorem g82_0_ticket (n : ℕ) : Ticket (value g82_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g82_1 : Form := ⟨958384447991865532385677750454578,2464312766843677956509591031250944⟩
private theorem g82_1_ticket (n : ℕ) : Ticket (value g82_1 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g82_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 82. -/
theorem pay82 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer82 n)) (budget : L*(buyer82 n) ≤ old (buyer82 n)) : Q P (buyer82 n) := by
  have paid0 : Q P (value g82_0 n) :=
    cheap (x:=buyer82 n) low (g82_0_ticket n)
      (by unfold buyer82 g82_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g82_0 ⟨12018402433608581594741688466003,30903154382632612361920641803529⟩ ⟨67844233510071192821451611,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g82_1 n) :=
    cheap (x:=buyer82 n) low (g82_1_ticket n)
      (by unfold buyer82 g82_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g82_1 ⟨324496865707431703058025588582080,834385168331080533771857328695283⟩ ⟨67844233510071192821451611,174449211009120179071170507⟩
    103 103 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b82 ⟨324496865707431703058025588582080,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b82) ⟨12018402433608581594741688466003,30903154382632612361920641803529⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b82 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer83 (n : ℕ) : ℕ := 12617713047730541270711698+26142282979403407520956416*n
private def b83 : Form := ⟨12617713047730541270711698,26142282979403407520956416⟩
private def g83_0 : Form := ⟨8458053474726829090193435495859250,17524001897555043246290425111117824⟩
private theorem g83_0_ticket (n : ℕ) : Ticket (value g83_0 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_0) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_1 : Form := ⟨8573448937725640828173617443148338,17763086495282268024161967871623168⟩
private theorem g83_1_ticket (n : ℕ) : Ticket (value g83_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_2 : Form := ⟨6430086703294230621130194489002290,13322314871461701018121475903717376⟩
private theorem g83_2_ticket (n : ℕ) : Ticket (value g83_2 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_3 : Form := ⟨714454078143803402347797793922866,1480257207940189002013497322635264⟩
private theorem g83_3_ticket (n : ℕ) : Ticket (value g83_3 n) := by
  let r := Row314JointInterior.b41472_15538[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_3) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_4 : Form := ⟨133960139651963137940212079466802,277548226488785437877530747994112⟩
private theorem g83_4_ticket (n : ℕ) : Ticket (value g83_4 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_5 : Form := ⟨267920279303926275880424158933810,555096452977570875755061495988224⟩
private theorem g83_5_ticket (n : ℕ) : Ticket (value g83_5 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_5) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g83_6 : Form := ⟨1189413769883460340808451909634354,2464312766843677956509591031250944⟩
private theorem g83_6_ticket (n : ℕ) : Ticket (value g83_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g83_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 83. -/
theorem pay83 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer83 n)) (budget : L*(buyer83 n) ≤ old (buyer83 n)) : Q P (buyer83 n) := by
  have paid0 : Q P (value g83_0 n) :=
    cheap (x:=buyer83 n) low (g83_0_ticket n)
      (by unfold buyer83 g83_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g83_0 ⟨14915573156980389003671748635084,30903154382632612361920641803529⟩ ⟨28066282347392069869791281,58149737003040059690390169⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g83_1 n) :=
    cheap (x:=buyer83 n) low (g83_1_ticket n)
      (by unfold buyer83 g83_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g83_1 ⟨28066282347392069869791281,58149737003040059690390169⟩ ⟨757789623379585886484364613,1570042899082081611640534563⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g83_2 n) :=
    cheap (x:=buyer83 n) low (g83_2_ticket n)
      (by unfold buyer83 g83_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g83_2 ⟨1039491938792298884066342,2153693963075557766310747⟩ ⟨757789623379585886484364613,1570042899082081611640534563⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g83_3 n) :=
    cheap (x:=buyer83 n) low (g83_3_ticket n)
      (by unfold buyer83 g83_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g83_3 ⟨1039491938792298884066342,2153693963075557766310747⟩ ⟨28066282347392069869791137,58149737003040059690390169⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g83_4 n) :=
    cheap (x:=buyer83 n) low (g83_4_ticket n)
      (by unfold buyer83 g83_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g83_4 ⟨84198847042176209609373407,174449211009120179071170507⟩ ⟨28066282347392069869791137,58149737003040059690390169⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g83_5 n) :=
    cheap (x:=buyer83 n) low (g83_5_ticket n)
      (by unfold buyer83 g83_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g83_5 ⟨9355427449130689956597094,19383245667680019896796723⟩ ⟨84198847042176209609373407,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g83_6 n) :=
    cheap (x:=buyer83 n) low (g83_6_ticket n)
      (by unfold buyer83 g83_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g83_6 ⟨134240158412823501033045737715755,278128389443693511257285776231761⟩ ⟨9355427449130689956597094,19383245667680019896796723⟩
    103 103 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b83 ⟨134240158412823501033045737715755,278128389443693511257285776231761⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b83) ⟨14915573156980389003671748635084,30903154382632612361920641803529⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b83 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer84 (n : ℕ) : ℕ := 13434659390836897755741586+26142282979403407520956416*n
private def b84 : Form := ⟨13434659390836897755741586,26142282979403407520956416⟩
private def g84_0 : Form := ⟨12007571378700565588853348106029362,23365335863406724328387233481490432⟩
private theorem g84_0_ticket (n : ℕ) : Ticket (value g84_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_1 : Form := ⟨570534086918950731495542421063730,1110192905955141751510122991976448⟩
private theorem g84_1_ticket (n : ℕ) : Ticket (value g84_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_2 : Form := ⟨4564272695351605851964338042904882,8881543247641134012080983935811584⟩
private theorem g84_2_ticket (n : ℕ) : Ticket (value g84_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_3 : Form := ⟨1521424231783868617321446278318386,2960514415880378004026994645270528⟩
private theorem g84_3_ticket (n : ℕ) : Ticket (value g84_3 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_3) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_4 : Form := ⟨2282136347675802925982169409819186,4440771623820567006040491967905792⟩
private theorem g84_4_ticket (n : ℕ) : Ticket (value g84_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g84_5 : Form := ⟨1266423543847325276949376629360946,2464312766843677956509591031250944⟩
private theorem g84_5_ticket (n : ℕ) : Ticket (value g84_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g84_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 84. -/
theorem pay84 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer84 n)) (budget : L*(buyer84 n) ≤ old (buyer84 n)) : Q P (buyer84 n) := by
  have paid0 : Q P (value g84_0 n) :=
    cheap (x:=buyer84 n) low (g84_0_ticket n)
      (by unfold buyer84 g84_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g84_0 ⟨268951154658633645616043756,523347633027360537213511521⟩ ⟨142931670582938923259835918222998,278128389443693511257285776231761⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g84_1 n) :=
    cheap (x:=buyer84 n) low (g84_1_ticket n)
      (by unfold buyer84 g84_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g84_1 ⟨268951154658633645616043756,523347633027360537213511521⟩ ⟨89650384886211215205347924,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g84_2 n) :=
    cheap (x:=buyer84 n) low (g84_2_ticket n)
      (by unfold buyer84 g84_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g84_2 ⟨9961153876245690578371990,19383245667680019896796723⟩ ⟨89650384886211215205347924,174449211009120179071170507⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g84_3 n) :=
    cheap (x:=buyer84 n) low (g84_3_ticket n)
      (by unfold buyer84 g84_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g84_3 ⟨9961153876245690578371990,19383245667680019896796723⟩ ⟨268951154658633645616043723,523347633027360537213511521⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g84_4 n) :=
    cheap (x:=buyer84 n) low (g84_4_ticket n)
      (by unfold buyer84 g84_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g84_4 ⟨268951154658633645616043723,523347633027360537213511521⟩ ⟨268951154658633645616043774,523347633027360537213511521⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g84_5 n) :=
    cheap (x:=buyer84 n) low (g84_5_ticket n)
      (by unfold buyer84 g84_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g84_5 ⟨428795011748816769779507754668990,834385168331080533771857328695283⟩ ⟨268951154658633645616043774,523347633027360537213511521⟩
    103 103 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b84 ⟨428795011748816769779507754668990,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b84) ⟨142931670582938923259835918222998,278128389443693511257285776231761⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b84 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer85 (n : ℕ) : ℕ := 16293971591709145453346194+26142282979403407520956416*n
private def b85 : Form := ⟨16293971591709145453346194,26142282979403407520956416⟩
private def g85_0 : Form := ⟨10922366241570507046703026527110194,17524001897555043246290425111117824⟩
private theorem g85_0_ticket (n : ℕ) : Ticket (value g85_0 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_0) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_1 : Form := ⟨14012219079157835801480982403631410,22481406345591620468079990587523072⟩
private theorem g85_1_ticket (n : ℕ) : Ticket (value g85_1 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_1) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_2 : Form := ⟨5911404924019711978749789450646066,9484343302046464884971246029111296⟩
private theorem g85_2_ticket (n : ℕ) : Ticket (value g85_2 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_3 : Form := ⟨6227652924070149245102658845125426,9991736153596275763591106927788032⟩
private theorem g85_3_ticket (n : ℕ) : Ticket (value g85_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_4 : Form := ⟨5535691488062354884535695904486194,8881543247641134012080983935811584⟩
private theorem g85_4_ticket (n : ℕ) : Ticket (value g85_4 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_5 : Form := ⟨2767845744031177442267847952242994,4440771623820567006040491967905792⟩
private theorem g85_5_ticket (n : ℕ) : Ticket (value g85_5 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_5) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_6 : Form := ⟨8303537232093532326803543912387122,13322314871461701018121475903717376⟩
private theorem g85_6_ticket (n : ℕ) : Ticket (value g85_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_7 : Form := ⟨172990359001948590141740501043250,277548226488785437877530747994112⟩
private theorem g85_7_ticket (n : ℕ) : Ticket (value g85_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g85_8 : Form := ⟨1535957752720852553442613148404018,2464312766843677956509591031250944⟩
private theorem g85_8_ticket (n : ℕ) : Ticket (value g85_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g85_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 85. -/
theorem pay85 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer85 n)) (budget : L*(buyer85 n) ≤ old (buyer85 n)) : Q P (buyer85 n) := by
  have paid0 : Q P (value g85_0 n) :=
    cheap (x:=buyer85 n) low (g85_0_ticket n)
      (by unfold buyer85 g85_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g85_0 ⟨19261329242038100117066838888706,30903154382632612361920641803529⟩ ⟨108730767340333734791257196,174449211009120179071170507⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g85_1 n) :=
    cheap (x:=buyer85 n) low (g85_1_ticket n)
      (by unfold buyer85 g85_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g85_1 ⟨108730767340333734791257196,174449211009120179071170507⟩ ⟨2935730718189010839363944059,4710128697246244834921603689⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g85_2 n) :=
    cheap (x:=buyer85 n) low (g85_2_ticket n)
      (by unfold buyer85 g85_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g85_2 ⟨8807192154567032518091832175,14130386091738734504764811067⟩ ⟨2935730718189010839363944059,4710128697246244834921603689⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g85_3 n) :=
    cheap (x:=buyer85 n) low (g85_3_ticket n)
      (by unfold buyer85 g85_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g85_3 ⟨978576906063003613121314784,1570042899082081611640534563⟩ ⟨8807192154567032518091832175,14130386091738734504764811067⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g85_4 n) :=
    cheap (x:=buyer85 n) low (g85_4_ticket n)
      (by unfold buyer85 g85_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g85_4 ⟨978576906063003613121314784,1570042899082081611640534563⟩ ⟨108730767340333734791257171,174449211009120179071170507⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g85_5 n) :=
    cheap (x:=buyer85 n) low (g85_5_ticket n)
      (by unfold buyer85 g85_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g85_5 ⟨108730767340333734791257171,174449211009120179071170507⟩ ⟨108730767340333734791257172,174449211009120179071170507⟩
    88 88 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g85_6 n) :=
    cheap (x:=buyer85 n) low (g85_6_ticket n)
      (by unfold buyer85 g85_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g85_6 ⟨108730767340333734791257178,174449211009120179071170507⟩ ⟨108730767340333734791257172,174449211009120179071170507⟩
    88 88 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g85_7 n) :=
    cheap (x:=buyer85 n) low (g85_7_ticket n)
      (by unfold buyer85 g85_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g85_7 ⟨108730767340333734791257178,174449211009120179071170507⟩ ⟨36243589113444578263752401,58149737003040059690390169⟩
    84 84 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g85_8 n) :=
    cheap (x:=buyer85 n) low (g85_8_ticket n)
      (by unfold buyer85 g85_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g85_8 ⟨6420443080679366705688946296235,10301051460877537453973547267843⟩ ⟨36243589113444578263752401,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b85 ⟨6420443080679366705688946296235,10301051460877537453973547267843⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b85) ⟨19261329242038100117066838888706,30903154382632612361920641803529⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b85 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer86 (n : ℕ) : ℕ := 23238015508113175576100242+26142282979403407520956416*n
private def b86 : Form := ⟨23238015508113175576100242,26142282979403407520956416⟩
private def g86_0 : Form := ⟨3894294811402141352249729940064306,4381000474388760811572606277779456⟩
private theorem g86_0_ticket (n : ℕ) : Ticket (value g86_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_1 : Form := ⟨493428213326064444155919260750386,555096452977570875755061495988224⟩
private theorem g86_1_ticket (n : ℕ) : Ticket (value g86_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_2 : Form := ⟨7894851413217031106494708068214066,8881543247641134012080983935811584⟩
private theorem g86_2_ticket (n : ℕ) : Ticket (value g86_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_3 : Form := ⟨1315808568869505184415784677658418,1480257207940189002013497322635264⟩
private theorem g86_3_ticket (n : ℕ) : Ticket (value g86_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_4 : Form := ⟨20256487495971277385330139794879026,22788126124777901407579227977416704⟩
private theorem g86_4_ticket (n : ℕ) : Ticket (value g86_4 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_4) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_5 : Form := ⟨8430683613625804213820276645538610,9484343302046464884971246029111296⟩
private theorem g86_5_ticket (n : ℕ) : Ticket (value g86_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g86_6 : Form := ⟨2190540831413704510640473266080050,2464312766843677956509591031250944⟩
private theorem g86_6_ticket (n : ℕ) : Ticket (value g86_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g86_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 86. -/
theorem pay86 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer86 n)) (budget : L*(buyer86 n) ≤ old (buyer86 n)) : Q P (buyer86 n) := by
  have paid0 : Q P (value g86_0 n) :=
    cheap (x:=buyer86 n) low (g86_0_ticket n)
      (by unfold buyer86 g86_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g86_0 ⟨51689613004877094119012285,58149737003040059690390169⟩ ⟨82409938874774663327106028103303,92709463147897837085761925410587⟩
    107 107 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g86_1 n) :=
    cheap (x:=buyer86 n) low (g86_1_ticket n)
      (by unfold buyer86 g86_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g86_1 ⟨51689613004877094119012285,58149737003040059690390169⟩ ⟨465206517043893847071110564,523347633027360537213511521⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g86_2 n) :=
    cheap (x:=buyer86 n) low (g86_2_ticket n)
      (by unfold buyer86 g86_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g86_2 ⟨465206517043893847071110564,523347633027360537213511521⟩ ⟨4186858653395044623639995017,4710128697246244834921603689⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g86_3 n) :=
    cheap (x:=buyer86 n) low (g86_3_ticket n)
      (by unfold buyer86 g86_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g86_3 ⟨465206517043893847071110558,523347633027360537213511521⟩ ⟨4186858653395044623639995017,4710128697246244834921603689⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g86_4 n) :=
    cheap (x:=buyer86 n) low (g86_4_ticket n)
      (by unfold buyer86 g86_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g86_4 ⟨12560575960185133870919985068,14130386091738734504764811067⟩ ⟨465206517043893847071110558,523347633027360537213511521⟩
    65 65 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g86_5 n) :=
    cheap (x:=buyer86 n) low (g86_5_ticket n)
      (by unfold buyer86 g86_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g86_5 ⟨465206517043893847071110594,523347633027360537213511521⟩ ⟨12560575960185133870919985068,14130386091738734504764811067⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g86_6 n) :=
    cheap (x:=buyer86 n) low (g86_6_ticket n)
      (by unfold buyer86 g86_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g86_6 ⟨247229816624323989981318084309907,278128389443693511257285776231761⟩ ⟨465206517043893847071110594,523347633027360537213511521⟩
    103 103 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b86 ⟨247229816624323989981318084309907,278128389443693511257285776231761⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b86) ⟨82409938874774663327106028103303,92709463147897837085761925410587⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b86 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer87 (n : ℕ) : ℕ := 25688854537432245031189906+26142282979403407520956416*n
private def b87 : Form := ⟨25688854537432245031189906,26142282979403407520956416⟩
private def g87_0 : Form := ⟨22960072564672467617784863800478002,23365335863406724328387233481490432⟩
private theorem g87_0_ticket (n : ℕ) : Ticket (value g87_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_1 : Form := ⟨18639681596385320593572661768112434,18968686604092929769942492058222592⟩
private theorem g87_1_ticket (n : ℕ) : Ticket (value g87_1 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_1) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_2 : Form := ⟨19904777173483738348702837538402866,20256112110913690140070424868814848⟩
private theorem g87_2_ticket (n : ℕ) : Ticket (value g87_2 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_3 : Form := ⟨8284302931726809152698960784894770,8430527379596857675529996470321152⟩
private theorem g87_3_ticket (n : ℕ) : Ticket (value g87_3 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g87_4 : Form := ⟨2421570153305299319063247425259826,2464312766843677956509591031250944⟩
private theorem g87_4_ticket (n : ℕ) : Ticket (value g87_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g87_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 87. -/
theorem pay87 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer87 n)) (budget : L*(buyer87 n) ≤ old (buyer87 n)) : Q P (buyer87 n) := by
  have paid0 : Q P (value g87_0 n) :=
    cheap (x:=buyer87 n) low (g87_0_ticket n)
      (by unfold buyer87 g87_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g87_0 ⟨171423452546736299144959094,174449211009120179071170507⟩ ⟨91101451044890085553896208610546,92709463147897837085761925410587⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g87_1 n) :=
    cheap (x:=buyer87 n) low (g87_1_ticket n)
      (by unfold buyer87 g87_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g87_1 ⟨171423452546736299144959094,174449211009120179071170507⟩ ⟨4628433218761880076913895330,4710128697246244834921603689⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g87_2 n) :=
    cheap (x:=buyer87 n) low (g87_2_ticket n)
      (by unfold buyer87 g87_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g87_2 ⟨124967696906570762076675173900,127173474825648610542883299603⟩ ⟨4628433218761880076913895330,4710128697246244834921603689⟩
    68 68 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g87_3 n) :=
    cheap (x:=buyer87 n) low (g87_3_ticket n)
      (by unfold buyer87 g87_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g87_3 ⟨57141150848912099714986367,58149737003040059690390169⟩ ⟨124967696906570762076675173900,127173474825648610542883299603⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g87_4 n) :=
    cheap (x:=buyer87 n) low (g87_4_ticket n)
      (by unfold buyer87 g87_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g87_4 ⟨91101451044890085553896208610545,92709463147897837085761925410587⟩ ⟨57141150848912099714986367,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b87 ⟨91101451044890085553896208610545,92709463147897837085761925410587⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b87) ⟨91101451044890085553896208610546,92709463147897837085761925410587⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b87 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths10
