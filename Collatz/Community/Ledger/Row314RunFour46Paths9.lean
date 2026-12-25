import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths9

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


abbrev buyer72 (n : ℕ) : ℕ := 5265195959773332905442706+6535570744850851880239104*n
private def b72 : Form := ⟨5265195959773332905442706,6535570744850851880239104⟩
private def g72_0 : Form := ⟨1116733059469520809965291216397618,1386175931349568850536644955078656⟩
private theorem g72_0_ticket (n : ℕ) : Ticket (value g72_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_1 : Form := ⟨1192526953642500982126021011137842,1480257207940189002013497322635264⟩
private theorem g72_1_ticket (n : ℕ) : Ticket (value g72_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_2 : Form := ⟨62887163570991262729301291412274,78060438699970904403055522873344⟩
private theorem g72_2_ticket (n : ℕ) : Ticket (value g72_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_3 : Form := ⟨59693674795901862668828960207410,74096432047238006913837859602432⟩
private theorem g72_3_ticket (n : ℕ) : Ticket (value g72_3 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_4 : Form := ⟨5366371291391254419567043613466418,6661157435730850509060737951858688⟩
private theorem g72_4_ticket (n : ℕ) : Ticket (value g72_4 n) := by
  let r := Row314JointInterior.b124416_103090[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_4) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_5 : Form := ⟨1192526953642500982126006134163762,1480257207940189002013497322635264⟩
private theorem g72_5_ticket (n : ℕ) : Ticket (value g72_5 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_5) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_6 : Form := ⟨119387349591803725337657604944434,148192864094476013827675719204864⟩
private theorem g72_6_ticket (n : ℕ) : Ticket (value g72_6 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_6) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_7 : Form := ⟨111799401903984467074313113187122,138774113244392718938765373997056⟩
private theorem g72_7_ticket (n : ℕ) : Ticket (value g72_7 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_7) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g72_8 : Form := ⟨496325804208675915540129432095026,616078191710919489127397757812736⟩
private theorem g72_8_ticket (n : ℕ) : Ticket (value g72_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g72_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 72. -/
theorem pay72 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer72 n)) (budget : L*(buyer72 n) ≤ old (buyer72 n)) : Q P (buyer72 n) := by
  have paid0 : Q P (value g72_0 n) :=
    cheap (x:=buyer72 n) low (g72_0_ticket n)
      (by unfold buyer72 g72_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g72_0 ⟨8298747982486622369175424170455,10301051460877537453973547267843⟩ ⟨5205186140127579147497354,6461081889226673298932241⟩
    99 99 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g72_1 n) :=
    cheap (x:=buyer72 n) low (g72_1_ticket n)
      (by unfold buyer72 g72_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g72_1 ⟨5205186140127579147497354,6461081889226673298932241⟩ ⟨15615558420382737442492064,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g72_2 n) :=
    cheap (x:=buyer72 n) low (g72_2_ticket n)
      (by unfold buyer72 g72_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g72_2 ⟨15615558420382737442492064,19383245667680019896796723⟩ ⟨421620077350333910947281518,523347633027360537213511521⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g72_3 n) :=
    cheap (x:=buyer72 n) low (g72_3_ticket n)
      (by unfold buyer72 g72_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g72_3 ⟨421620077350333910947281518,523347633027360537213511521⟩ ⟨46846675261148212327475726,58149737003040059690390169⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g72_4 n) :=
    cheap (x:=buyer72 n) low (g72_4_ticket n)
      (by unfold buyer72 g72_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g72_4 ⟨192784671856577005462864,239299329230617529590083⟩ ⟨46846675261148212327475726,58149737003040059690390169⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g72_5 n) :=
    cheap (x:=buyer72 n) low (g72_5_ticket n)
      (by unfold buyer72 g72_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g72_5 ⟨5205186140127579147497291,6461081889226673298932241⟩ ⟨192784671856577005462864,239299329230617529590083⟩
    88 88 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g72_6 n) :=
    cheap (x:=buyer72 n) low (g72_6_ticket n)
      (by unfold buyer72 g72_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g72_6 ⟨140540025783444636982426805,174449211009120179071170507⟩ ⟨5205186140127579147497291,6461081889226673298932241⟩
    72 72 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g72_7 n) :=
    cheap (x:=buyer72 n) low (g72_7_ticket n)
      (by unfold buyer72 g72_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g72_7 ⟨46846675261148212327476188,58149737003040059690390169⟩ ⟨140540025783444636982426805,174449211009120179071170507⟩
    83 83 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g72_8 n) :=
    cheap (x:=buyer72 n) low (g72_8_ticket n)
      (by unfold buyer72 g72_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g72_8 ⟨672198586581416411903209357806854,834385168331080533771857328695283⟩ ⟨46846675261148212327476188,58149737003040059690390169⟩
    101 101 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b72 ⟨672198586581416411903209357806854,834385168331080533771857328695283⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b72) ⟨8298747982486622369175424170455,10301051460877537453973547267843⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b72 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer73 (n : ℕ) : ℕ := 6490615474432867632987538+6535570744850851880239104*n
private def b73 : Form := ⟨6490615474432867632987538,6535570744850851880239104⟩
private def g73_0 : Form := ⟨1376641046597564969440912145474866,1386175931349568850536644955078656⟩
private theorem g73_0_ticket (n : ℕ) : Ticket (value g73_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_1 : Form := ⟨2205112770196929630005328241083442,2220385811910283503020245983952896⟩
private theorem g73_1_ticket (n : ℕ) : Ticket (value g73_1 n) := by
  let r := Row314JointInterior.b41472_31204[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_2 : Form := ⟨697711462445122265743873388780338,702543948299738139627499705860096⟩
private theorem g73_2_ticket (n : ℕ) : Ticket (value g73_2 n) := by
  let r := Row314JointInterior.b41472_31204[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_3 : Form := ⟨2205112770196929630005328241078834,2220385811910283503020245983952896⟩
private theorem g73_3_ticket (n : ℕ) : Ticket (value g73_3 n) := by
  let r := Row314JointInterior.b41472_31204[18]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_3) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_4 : Form := ⟨1395422924890244531487746210638642,1405087896599476279254999411720192⟩
private theorem g73_4_ticket (n : ℕ) : Ticket (value g73_4 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_5 : Form := ⟨1324561604485661801373134098379314,1333735776850284124449081472843776⟩
private theorem g73_5_ticket (n : ℕ) : Ticket (value g73_5 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_6 : Form := ⟨3139701581003050195847428976036146,3161447767348821628323748676370432⟩
private theorem g73_6_ticket (n : ℕ) : Ticket (value g73_6 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_6) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_7 : Form := ⟨2940150360262572840007103760435250,2960514415880378004026994645270528⟩
private theorem g73_7_ticket (n : ℕ) : Ticket (value g73_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g73_8 : Form := ⟨611840465154473319751516511684914,616078191710919489127397757812736⟩
private theorem g73_8_ticket (n : ℕ) : Ticket (value g73_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g73_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 73. -/
theorem pay73 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer73 n)) (budget : L*(buyer73 n) ≤ old (buyer73 n)) : Q P (buyer73 n) := by
  have paid0 : Q P (value g73_0 n) :=
    cheap (x:=buyer73 n) low (g73_0_ticket n)
      (by unfold buyer73 g73_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g73_0 ⟨3410065043800386880598488094392,3433683820292512484657849089281⟩ ⟨57749750949218223519424343,58149737003040059690390169⟩
    99 99 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g73_1 n) :=
    cheap (x:=buyer73 n) low (g73_1_ticket n)
      (by unfold buyer73 g73_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g73_1 ⟨57749750949218223519424343,58149737003040059690390169⟩ ⟨42099568441980084945660345182,42391158275216203514294433201⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g73_2 n) :=
    cheap (x:=buyer73 n) low (g73_2_ticket n)
      (by unfold buyer73 g73_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g73_2 ⟨519747758542964011674819077,523347633027360537213511521⟩ ⟨42099568441980084945660345182,42391158275216203514294433201⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g73_3 n) :=
    cheap (x:=buyer73 n) low (g73_3_ticket n)
      (by unfold buyer73 g73_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g73_3 ⟨519747758542964011674819077,523347633027360537213511521⟩ ⟨19249916983072741173141448,19383245667680019896796723⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g73_4 n) :=
    cheap (x:=buyer73 n) low (g73_4_ticket n)
      (by unfold buyer73 g73_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g73_4 ⟨19249916983072741173141448,19383245667680019896796723⟩ ⟨42099568441980084945660328085,42391158275216203514294433201⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g73_5 n) :=
    cheap (x:=buyer73 n) low (g73_5_ticket n)
      (by unfold buyer73 g73_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g73_5 ⟨42099568441980084945660328085,42391158275216203514294433201⟩ ⟨1559243275628892035024456597,1570042899082081611640534563⟩
    72 72 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g73_6 n) :=
    cheap (x:=buyer73 n) low (g73_6_ticket n)
      (by unfold buyer73 g73_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g73_6 ⟨19249916983072741173141445,19383245667680019896796723⟩ ⟨1559243275628892035024456597,1570042899082081611640534563⟩
    78 78 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g73_7 n) :=
    cheap (x:=buyer73 n) low (g73_7_ticket n)
      (by unfold buyer73 g73_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g73_7 ⟨19249916983072741173141445,19383245667680019896796723⟩ ⟨19249916983072741173141449,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g73_8 n) :=
    cheap (x:=buyer73 n) low (g73_8_ticket n)
      (by unfold buyer73 g73_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g73_8 ⟨30690585394203481925386392849527,30903154382632612361920641803529⟩ ⟨19249916983072741173141449,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b73 ⟨30690585394203481925386392849527,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b73) ⟨3410065043800386880598488094392,3433683820292512484657849089281⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b73 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer74 (n : ℕ) : ℕ := 1588937415794728722808210+13071141489701703760478208*n
private def b74 : Form := ⟨1588937415794728722808210,13071141489701703760478208⟩
private def g74_0 : Form := ⟨266278793548948805166165366278194,2190500237194380405786303138889728⟩
private theorem g74_0_ticket (n : ℕ) : Ticket (value g74_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_1 : Form := ⟨539823411264217002740142196990258,4440771623820567006040491967905792⟩
private theorem g74_1_ticket (n : ℕ) : Ticket (value g74_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_2 : Form := ⟨809735116896325504110196842121522,6661157435730850509060737951858688⟩
private theorem g74_2_ticket (n : ℕ) : Ticket (value g74_2 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_2) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_3 : Form := ⟨64051312957619497883716742394418,526907961224803604720624779395072⟩
private theorem g74_3_ticket (n : ℕ) : Ticket (value g74_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_4 : Form := ⟨85401750610159330511622274585138,702543948299738139627499705860096⟩
private theorem g74_4_ticket (n : ℕ) : Ticket (value g74_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_5 : Form := ⟨1214602675344488256165270635323186,9991736153596275763591106927788032⟩
private theorem g74_5_ticket (n : ℕ) : Ticket (value g74_5 n) := by
  let r := Row314JointInterior.b124416_103090[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_5) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_6 : Form := ⟨13510823826997862834846225510962,111144648070857010370756789403648⟩
private theorem g74_6_ticket (n : ℕ) : Ticket (value g74_6 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_7 : Form := ⟨14233625101693221751936764324658,117090658049956356604583284310016⟩
private theorem g74_7_ticket (n : ℕ) : Ticket (value g74_7 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_7) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_8 : Form := ⟨359882274176144668493428767155506,2960514415880378004026994645270528⟩
private theorem g74_8_ticket (n : ℕ) : Ticket (value g74_8 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_8) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_9 : Form := ⟨719764548352289336986857776482354,5921028831760756008053989290541056⟩
private theorem g74_9_ticket (n : ℕ) : Ticket (value g74_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g74_10 : Form := ⟨149781821371283702905968193325362,1232156383421838978254795515625472⟩
private theorem g74_10_ticket (n : ℕ) : Ticket (value g74_10 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g74_10) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 74. -/
theorem pay74 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer74 n)) (budget : L*(buyer74 n) ≤ old (buyer74 n)) : Q P (buyer74 n) := by
  have paid0 : Q P (value g74_0 n) :=
    cheap (x:=buyer74 n) low (g74_0_ticket n)
      (by unfold buyer74 g74_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g74_0 ⟨785413788718787708423984,6461081889226673298932241⟩ ⟨417401089290501258552550638716,3433683820292512484657849089281⟩
    106 106 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g74_1 n) :=
    cheap (x:=buyer74 n) low (g74_1_ticket n)
      (by unfold buyer74 g74_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g74_1 ⟨785413788718787708423984,6461081889226673298932241⟩ ⟨63618516886221804382342730,523347633027360537213511521⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g74_2 n) :=
    cheap (x:=buyer74 n) low (g74_2_ticket n)
      (by unfold buyer74 g74_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g74_2 ⟨7068724098469089375815702,58149737003040059690390169⟩ ⟨63618516886221804382342730,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g74_3 n) :=
    cheap (x:=buyer74 n) low (g74_3_ticket n)
      (by unfold buyer74 g74_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g74_3 ⟨785413788718787708423966,6461081889226673298932241⟩ ⟨7068724098469089375815702,58149737003040059690390169⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g74_4 n) :=
    cheap (x:=buyer74 n) low (g74_4_ticket n)
      (by unfold buyer74 g74_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g74_4 ⟨29089399582177322534221,239299329230617529590083⟩ ⟨785413788718787708423966,6461081889226673298932241⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g74_5 n) :=
    cheap (x:=buyer74 n) low (g74_5_ticket n)
      (by unfold buyer74 g74_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g74_5 ⟨29089399582177322534221,239299329230617529590083⟩ ⟨21206172295407268127446651,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g74_6 n) :=
    cheap (x:=buyer74 n) low (g74_6_ticket n)
      (by unfold buyer74 g74_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g74_6 ⟨190855550658665413147019849,1570042899082081611640534563⟩ ⟨21206172295407268127446651,174449211009120179071170507⟩
    70 70 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g74_7 n) :=
    cheap (x:=buyer74 n) low (g74_7_ticket n)
      (by unfold buyer74 g74_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g74_7 ⟨87268198746531967602665,717897987691852588770249⟩ ⟨190855550658665413147019849,1570042899082081611640534563⟩
    78 78 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g74_8 n) :=
    cheap (x:=buyer74 n) low (g74_8_ticket n)
      (by unfold buyer74 g74_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g74_8 ⟨7068724098469089375815855,58149737003040059690390169⟩ ⟨87268198746531967602665,717897987691852588770249⟩
    89 89 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g74_9 n) :=
    cheap (x:=buyer74 n) low (g74_9_ticket n)
      (by unfold buyer74 g74_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g74_9 ⟨7068724098469089375815855,58149737003040059690390169⟩ ⟨2356241366156363125271954,19383245667680019896796723⟩
    90 90 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g74_10 n) :=
    cheap (x:=buyer74 n) low (g74_10_ticket n)
      (by unfold buyer74 g74_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g74_10 ⟨3756609803614511326972955748440,30903154382632612361920641803529⟩ ⟨2356241366156363125271954,19383245667680019896796723⟩
    102 102 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b74 ⟨3756609803614511326972955748440,30903154382632612361920641803529⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b74) ⟨417401089290501258552550638716,3433683820292512484657849089281⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b74 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer75 (n : ℕ) : ℕ := 2814356930454263450353042+13071141489701703760478208*n
private def b75 : Form := ⟨2814356930454263450353042,13071141489701703760478208⟩
private def g75_0 : Form := ⟨596917085213432491014049358243122,2772351862699137701073289910157312⟩
private theorem g75_0_ticket (n : ℕ) : Ticket (value g75_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g75_1 : Form := ⟨1434218626496092739334641025108274,6661157435730850509060737951858688⟩
private theorem g75_1_ticket (n : ℕ) : Ticket (value g75_1 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_1) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g75_2 : Form := ⟨159357625166232526592736297934642,740128603970094501006748661317632⟩
private theorem g75_2_ticket (n : ℕ) : Ticket (value g75_2 n) := by
  let r := Row314JointInterior.b41472_15538[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_2) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g75_3 : Form := ⟨29879554718668598736138048969010,138774113244392718938765373997056⟩
private theorem g75_3_ticket (n : ℕ) : Ticket (value g75_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g75_4 : Form := ⟨59759109437337197472276097938226,277548226488785437877530747994112⟩
private theorem g75_4_ticket (n : ℕ) : Ticket (value g75_4 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_4) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g75_5 : Form := ⟨265296482317081107117355272915250,1232156383421838978254795515625472⟩
private theorem g75_5_ticket (n : ℕ) : Ticket (value g75_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g75_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 75. -/
theorem pay75 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer75 n)) (budget : L*(buyer75 n) ≤ old (buyer75 n)) : Q P (buyer75 n) := by
  have paid0 : Q P (value g75_0 n) :=
    cheap (x:=buyer75 n) low (g75_0_ticket n)
      (by unfold buyer75 g75_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g75_0 ⟨2217926842328772911967671972507,10301051460877537453973547267843⟩ ⟨12520261942504094971789937,58149737003040059690390169⟩
    100 100 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g75_1 n) :=
    cheap (x:=buyer75 n) low (g75_1_ticket n)
      (by unfold buyer75 g75_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g75_1 ⟨154571135092643147799874,717897987691852588770249⟩ ⟨12520261942504094971789937,58149737003040059690390169⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g75_2 n) :=
    cheap (x:=buyer75 n) low (g75_2_ticket n)
      (by unfold buyer75 g75_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g75_2 ⟨154571135092643147799874,717897987691852588770249⟩ ⟨4173420647501364990596549,19383245667680019896796723⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g75_3 n) :=
    cheap (x:=buyer75 n) low (g75_3_ticket n)
      (by unfold buyer75 g75_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g75_3 ⟨4173420647501364990596548,19383245667680019896796723⟩ ⟨4173420647501364990596549,19383245667680019896796723⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g75_4 n) :=
    cheap (x:=buyer75 n) low (g75_4_ticket n)
      (by unfold buyer75 g75_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g75_4 ⟨37560785827512284915369813,174449211009120179071170507⟩ ⟨4173420647501364990596548,19383245667680019896796723⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g75_5 n) :=
    cheap (x:=buyer75 n) low (g75_5_ticket n)
      (by unfold buyer75 g75_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g75_5 ⟨59884024742876868623127143257688,278128389443693511257285776231761⟩ ⟨37560785827512284915369813,174449211009120179071170507⟩
    102 102 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b75 ⟨59884024742876868623127143257688,278128389443693511257285776231761⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b75) ⟨2217926842328772911967671972507,10301051460877537453973547267843⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b75 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer76 (n : ℕ) : ℕ := 3631303273560619935382930+13071141489701703760478208*n
private def b76 : Form := ⟨3631303273560619935382930,13071141489701703760478208⟩
private def g76_0 : Form := ⟨3245570429923043965708135550470450,11682667931703362164193616740745216⟩
private theorem g76_0_ticket (n : ℕ) : Ticket (value g76_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_1 : Form := ⟨154211747185772574679246299072562,555096452977570875755061495988224⟩
private theorem g76_1_ticket (n : ℕ) : Ticket (value g76_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_2 : Form := ⟨925270483114635448075477410622258,3330578717865425254530368975929344⟩
private theorem g76_2_ticket (n : ℕ) : Ticket (value g76_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_3 : Form := ⟨2223156606340987490779983137059378,8002414661101704746694488837062656⟩
private theorem g76_3_ticket (n : ℕ) : Ticket (value g76_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_4 : Form := ⟨411231325828726865811323286341938,1480257207940189002013497322635264⟩
private theorem g76_4_ticket (n : ℕ) : Ticket (value g76_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_5 : Form := ⟨616846988743090298716984921854514,2220385811910283503020245983952896⟩
private theorem g76_5_ticket (n : ℕ) : Ticket (value g76_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g76_6 : Form := ⟨342306256280946043258279992641842,1232156383421838978254795515625472⟩
private theorem g76_6_ticket (n : ℕ) : Ticket (value g76_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g76_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 76. -/
theorem pay76 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer76 n)) (budget : L*(buyer76 n) ≤ old (buyer76 n)) : Q P (buyer76 n) := by
  have paid0 : Q P (value g76_0 n) :=
    cheap (x:=buyer76 n) low (g76_0_ticket n)
      (by unfold buyer76 g76_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g76_0 ⟨145391584546746888321953870,523347633027360537213511521⟩ ⟨25755683027702571025569168090725,92709463147897837085761925410587⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g76_1 n) :=
    cheap (x:=buyer76 n) low (g76_1_ticket n)
      (by unfold buyer76 g76_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g76_1 ⟨145391584546746888321953870,523347633027360537213511521⟩ ⟨436174753640240664965861711,1570042899082081611640534563⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g76_2 n) :=
    cheap (x:=buyer76 n) low (g76_2_ticket n)
      (by unfold buyer76 g76_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g76_2 ⟨436174753640240664965861711,1570042899082081611640534563⟩ ⟨1308524260920721994897584250,4710128697246244834921603689⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g76_3 n) :=
    cheap (x:=buyer76 n) low (g76_3_ticket n)
      (by unfold buyer76 g76_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g76_3 ⟨1308524260920721994897584250,4710128697246244834921603689⟩ ⟨16154620505194098702439313,58149737003040059690390169⟩
    73 73 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g76_4 n) :=
    cheap (x:=buyer76 n) low (g76_4_ticket n)
      (by unfold buyer76 g76_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g76_4 ⟨16154620505194098702439313,58149737003040059690390169⟩ ⟨48463861515582296107317935,174449211009120179071170507⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g76_5 n) :=
    cheap (x:=buyer76 n) low (g76_5_ticket n)
      (by unfold buyer76 g76_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g76_5 ⟨48463861515582296107317935,174449211009120179071170507⟩ ⟨145391584546746888321953906,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g76_6 n) :=
    cheap (x:=buyer76 n) low (g76_6_ticket n)
      (by unfold buyer76 g76_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g76_6 ⟨25755683027702571025569168090724,92709463147897837085761925410587⟩ ⟨145391584546746888321953906,523347633027360537213511521⟩
    102 102 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b76 ⟨25755683027702571025569168090724,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b76) ⟨25755683027702571025569168090725,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b76 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer77 (n : ℕ) : ℕ := 6899088645986045875502482+13071141489701703760478208*n
private def b77 : Form := ⟨6899088645986045875502482,13071141489701703760478208⟩
private def g77_0 : Form := ⟨1463277042306913022599452455167282,2772351862699137701073289910157312⟩
private theorem g77_0_ticket (n : ℕ) : Ticket (value g77_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g77_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g77_1 : Form := ⟨650345352136405787821978871548210,1232156383421838978254795515625472⟩
private theorem g77_1_ticket (n : ℕ) : Ticket (value g77_1 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g77_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 77. -/
theorem pay77 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer77 n)) (budget : L*(buyer77 n) ≤ old (buyer77 n)) : Q P (buyer77 n) := by
  have paid0 : Q P (value g77_0 n) :=
    cheap (x:=buyer77 n) low (g77_0_ticket n)
      (by unfold buyer77 g77_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g77_0 ⟨146799146444031090891028948330115,278128389443693511257285776231761⟩ ⟨30692054755954113625036865,58149737003040059690390169⟩
    100 100 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g77_1 n) :=
    cheap (x:=buyer77 n) low (g77_1_ticket n)
      (by unfold buyer77 g77_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g77_1 ⟨440397439332093272673086844990338,834385168331080533771857328695283⟩ ⟨30692054755954113625036865,58149737003040059690390169⟩
    102 102 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b77 ⟨440397439332093272673086844990338,834385168331080533771857328695283⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b77) ⟨146799146444031090891028948330115,278128389443693511257285776231761⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b77 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer78 (n : ℕ) : ℕ := 8124508160645580603047314+13071141489701703760478208*n
private def b78 : Form := ⟨8124508160645580603047314,13071141489701703760478208⟩
private def g78_0 : Form := ⟨1361528912146139008059316935723058,2190500237194380405786303138889728⟩
private theorem g78_0_ticket (n : ℕ) : Ticket (value g78_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_1 : Form := ⟨2760209223174500505760388180943154,4440771623820567006040491967905792⟩
private theorem g78_1_ticket (n : ℕ) : Ticket (value g78_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_2 : Form := ⟨1552617688035656534490218654051122,2497934038399068940897776731947008⟩
private theorem g78_2_ticket (n : ℕ) : Ticket (value g78_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_3 : Form := ⟨3730489984571023873092159881982514,6001810995826278560020866627796992⟩
private theorem g78_3_ticket (n : ℕ) : Ticket (value g78_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_4 : Form := ⟨86256538224203140805012142295090,138774113244392718938765373997056⟩
private theorem g78_4_ticket (n : ℕ) : Ticket (value g78_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g78_5 : Form := ⟨765860013082203192033365951138098,1232156383421838978254795515625472⟩
private theorem g78_5_ticket (n : ℕ) : Ticket (value g78_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g78_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 78. -/
theorem pay78 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer78 n)) (budget : L*(buyer78 n) ≤ old (buyer78 n)) : Q P (buyer78 n) := by
  have paid0 : Q P (value g78_0 n) :=
    cheap (x:=buyer78 n) low (g78_0_ticket n)
      (by unfold buyer78 g78_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g78_0 ⟨1338651577777374785963368,2153693963075557766310747⟩ ⟨711414333145585833627158394452,1144561273430837494885949696427⟩
    106 106 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g78_1 n) :=
    cheap (x:=buyer78 n) low (g78_1_ticket n)
      (by unfold buyer78 g78_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g78_1 ⟨1338651577777374785963368,2153693963075557766310747⟩ ⟨108430777799967357663032830,174449211009120179071170507⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g78_2 n) :=
    cheap (x:=buyer78 n) low (g78_2_ticket n)
      (by unfold buyer78 g78_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g78_2 ⟨108430777799967357663032830,174449211009120179071170507⟩ ⟨975877000199706218967295075,1570042899082081611640534563⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g78_3 n) :=
    cheap (x:=buyer78 n) low (g78_3_ticket n)
      (by unfold buyer78 g78_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g78_3 ⟨975877000199706218967295075,1570042899082081611640534563⟩ ⟨36143592599989119221010929,58149737003040059690390169⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g78_4 n) :=
    cheap (x:=buyer78 n) low (g78_4_ticket n)
      (by unfold buyer78 g78_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g78_4 ⟨36143592599989119221010929,58149737003040059690390169⟩ ⟨4015954733332124357890105,6461081889226673298932241⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g78_5 n) :=
    cheap (x:=buyer78 n) low (g78_5_ticket n)
      (by unfold buyer78 g78_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g78_5 ⟨57624560984792452523799829950614,92709463147897837085761925410587⟩ ⟨4015954733332124357890105,6461081889226673298932241⟩
    102 102 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b78 ⟨57624560984792452523799829950614,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b78) ⟨711414333145585833627158394452,1144561273430837494885949696427⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b78 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer79 (n : ℕ) : ℕ := 9349927675305115330592146+13071141489701703760478208*n
private def b79 : Form := ⟨9349927675305115330592146,13071141489701703760478208⟩
private def g79_0 : Form := ⟨1566888309383112171101782854993970,2190500237194380405786303138889728⟩
private theorem g79_0_ticket (n : ℕ) : Ticket (value g79_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g79_1 : Form := ⟨2117687708605119108384456837784882,2960514415880378004026994645270528⟩
private theorem g79_1_ticket (n : ℕ) : Ticket (value g79_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g79_2 : Form := ⟨397066445363459832822085309993522,555096452977570875755061495988224⟩
private theorem g79_2_ticket (n : ℕ) : Ticket (value g79_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g79_3 : Form := ⟨1431053255143245829364704378466866,2000603665275426186673622209265664⟩
private theorem g79_3_ticket (n : ℕ) : Ticket (value g79_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g79_4 : Form := ⟨595599668045189749233127992830770,832644679466356313632592243982336⟩
private theorem g79_4_ticket (n : ℕ) : Ticket (value g79_4 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g79_5 : Form := ⟨881374674028000596244753030727986,1232156383421838978254795515625472⟩
private theorem g79_5_ticket (n : ℕ) : Ticket (value g79_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g79_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 79. -/
theorem pay79 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer79 n)) (budget : L*(buyer79 n) ≤ old (buyer79 n)) : Q P (buyer79 n) := by
  have paid0 : Q P (value g79_0 n) :=
    cheap (x:=buyer79 n) low (g79_0_ticket n)
      (by unfold buyer79 g79_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g79_0 ⟨4621681160447124979665002,6461081889226673298932241⟩ ⟨22105357718302624916863336819286,30903154382632612361920641803529⟩
    106 106 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g79_1 n) :=
    cheap (x:=buyer79 n) low (g79_1_ticket n)
      (by unfold buyer79 g79_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g79_1 ⟨4621681160447124979665002,6461081889226673298932241⟩ ⟨1540560386815708326555001,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g79_2 n) :=
    cheap (x:=buyer79 n) low (g79_2_ticket n)
      (by unfold buyer79 g79_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g79_2 ⟨13865043481341374938994993,19383245667680019896796723⟩ ⟨1540560386815708326555001,2153693963075557766310747⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g79_3 n) :=
    cheap (x:=buyer79 n) low (g79_3_ticket n)
      (by unfold buyer79 g79_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g79_3 ⟨374356173996217123352864803,523347633027360537213511521⟩ ⟨13865043481341374938994993,19383245667680019896796723⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g79_4 n) :=
    cheap (x:=buyer79 n) low (g79_4_ticket n)
      (by unfold buyer79 g79_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g79_4 ⟨41595130444024124816985022,58149737003040059690390169⟩ ⟨374356173996217123352864803,523347633027360537213511521⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g79_5 n) :=
    cheap (x:=buyer79 n) low (g79_5_ticket n)
      (by unfold buyer79 g79_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g79_5 ⟨66316073154907874750590010457856,92709463147897837085761925410587⟩ ⟨41595130444024124816985022,58149737003040059690390169⟩
    102 102 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b79 ⟨66316073154907874750590010457856,92709463147897837085761925410587⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b79) ⟨22105357718302624916863336819286,30903154382632612361920641803529⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b79 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths9
