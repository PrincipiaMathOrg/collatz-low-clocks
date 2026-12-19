import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths12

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


abbrev buyer96 (n : ℕ) : ℕ := 1384700830018139601550738+1633892686212712970059776*n
private def b96 : Form := ⟨1384700830018139601550738,1633892686212712970059776⟩
private def g96_0 : Form := ⟨1237611879161528593737357673154866,1460333491462920270524202092593152⟩
private theorem g96_0_ticket (n : ℕ) : Ticket (value g96_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_1 : Form := ⟨58804544330252580408845104449586,69387056622196359469382686998528⟩
private theorem g96_1_ticket (n : ℕ) : Ticket (value g96_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_2 : Form := ⟨396930674229204917759704101006130,468362632199825426418333137240064⟩
private theorem g96_2_ticket (n : ℕ) : Ticket (value g96_2 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_2) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_3 : Form := ⟨953709284772148485872101538771506,1125339561717427230003912492711936⟩
private theorem g96_3_ticket (n : ℕ) : Ticket (value g96_3 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_3) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_4 : Form := ⟨176413632990757741226535143977522,208161169866589078408148060995584⟩
private theorem g96_4_ticket (n : ℕ) : Ticket (value g96_4 n) := by
  let r := Row314JointInterior.b41472_6834[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_5 : Form := ⟨130529377880317468870737013393714,154019547927729872281849439453184⟩
private theorem g96_5_ticket (n : ℕ) : Ticket (value g96_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 96. -/
theorem pay96 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer96 n)) (budget : L*(buyer96 n) ≤ old (buyer96 n)) : Q P (buyer96 n) := by
  have paid0 : Q P (value g96_0 n) :=
    cheap (x:=buyer96 n) low (g96_0_ticket n)
      (by unfold buyer96 g96_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g96_0 ⟨49281075662372707545228068,58149737003040059690390169⟩ ⟨2909998236787446007838173973564,3433683820292512484657849089281⟩
    107 107 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g96_1 n) :=
    cheap (x:=buyer96 n) low (g96_1_ticket n)
      (by unfold buyer96 g96_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g96_1 ⟨49281075662372707545228068,58149737003040059690390169⟩ ⟨49281075662372707545228098,58149737003040059690390169⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g96_2 n) :=
    cheap (x:=buyer96 n) low (g96_2_ticket n)
      (by unfold buyer96 g96_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g96_2 ⟨49281075662372707545228098,58149737003040059690390169⟩ ⟨1330589042884063103721156569,1570042899082081611640534563⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g96_3 n) :=
    cheap (x:=buyer96 n) low (g96_3_ticket n)
      (by unfold buyer96 g96_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g96_3 ⟨1330589042884063103721156569,1570042899082081611640534563⟩ ⟨16427025220790902515076007,19383245667680019896796723⟩
    67 67 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g96_4 n) :=
    cheap (x:=buyer96 n) low (g96_4_ticket n)
      (by unfold buyer96 g96_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g96_4 ⟨5475675073596967505025344,6461081889226673298932241⟩ ⟨16427025220790902515076007,19383245667680019896796723⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g96_5 n) :=
    cheap (x:=buyer96 n) low (g96_5_ticket n)
      (by unfold buyer96 g96_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g96_5 ⟨26189984131087014070543565762078,30903154382632612361920641803529⟩ ⟨5475675073596967505025344,6461081889226673298932241⟩
    99 99 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b96 ⟨26189984131087014070543565762078,30903154382632612361920641803529⟩
    63 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b96) ⟨2909998236787446007838173973564,3433683820292512484657849089281⟩
    63 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b96 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer97 (n : ℕ) : ℕ := 567754486911783116520850+6535570744850851880239104*n
private def b97 : Form := ⟨567754486911783116520850,6535570744850851880239104⟩
private def g97_0 : Form := ⟨507445133430068458475256626858290,5841333965851681082096808370372608⟩
private theorem g97_0_ticket (n : ℕ) : Ticket (value g97_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_1 : Form := ⟨24111016019154400674153760950322,277548226488785437877530747994112⟩
private theorem g97_1_ticket (n : ℕ) : Ticket (value g97_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_2 : Form := ⟨192888128153235205393228761997618,2220385811910283503020245983952896⟩
private theorem g97_2_ticket (n : ℕ) : Ticket (value g97_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_3 : Form := ⟨102989828191192723192136028277042,1185542912755808110621405753638912⟩
private theorem g97_3_ticket (n : ℕ) : Ticket (value g97_3 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_3) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_4 : Form := ⟨109979860475653557432227287904818,1266007006932105633754401554300928⟩
private theorem g97_4_ticket (n : ℕ) : Ticket (value g97_4 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_4) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_5 : Form := ⟨45773256973863432529838233856818,526907961224803604720624779395072⟩
private theorem g97_5_ticket (n : ℕ) : Ticket (value g97_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_6 : Form := ⟨6781223255387175189605134347058,78060438699970904403055522873344⟩
private theorem g97_6_ticket (n : ℕ) : Ticket (value g97_6 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_7 : Form := ⟨6436864261949545199507998618162,74096432047238006913837859602432⟩
private theorem g97_7_ticket (n : ℕ) : Ticket (value g97_7 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_7) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_8 : Form := ⟨578664384459705616179638210567986,6661157435730850509060737951858688⟩
private theorem g97_8_ticket (n : ℕ) : Ticket (value g97_8 n) := by
  let r := Row314JointInterior.b124416_103090[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_8) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_9 : Form := ⟨502312833732383347378138532146,5782254718516363289115223916544⟩
private theorem g97_9_ticket (n : ℕ) : Ticket (value g97_9 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_9) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_10 : Form := ⟨11443314243465858132458217517618,131726990306200901180156194848768⟩
private theorem g97_10_ticket (n : ℕ) : Ticket (value g97_10 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_10) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_11 : Form := ⟨144666096114926404044903885654322,1665289358932712627265184487964672⟩
private theorem g97_11_ticket (n : ℕ) : Ticket (value g97_11 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_11) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_12 : Form := ⟨53519603916452532729812293667122,616078191710919489127397757812736⟩
private theorem g97_12_ticket (n : ℕ) : Ticket (value g97_12 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_12) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 97. -/
theorem pay97 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer97 n)) (budget : L*(buyer97 n) ≤ old (buyer97 n)) : Q P (buyer97 n) := by
  have paid0 : Q P (value g97_0 n) :=
    cheap (x:=buyer97 n) low (g97_0_ticket n)
      (by unfold buyer97 g97_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g97_0 ⟨5051551790213169425008246,58149737003040059690390169⟩ ⟨8053805204828030917187433645236,92709463147897837085761925410587⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g97_1 n) :=
    cheap (x:=buyer97 n) low (g97_1_ticket n)
      (by unfold buyer97 g97_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g97_1 ⟨5051551790213169425008246,58149737003040059690390169⟩ ⟨45463966111918524825074281,523347633027360537213511521⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g97_2 n) :=
    cheap (x:=buyer97 n) low (g97_2_ticket n)
      (by unfold buyer97 g97_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g97_2 ⟨62364836916211968209978,717897987691852588770249⟩ ⟨45463966111918524825074281,523347633027360537213511521⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g97_3 n) :=
    cheap (x:=buyer97 n) low (g97_3_ticket n)
      (by unfold buyer97 g97_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g97_3 ⟨62364836916211968209978,717897987691852588770249⟩ ⟨45463966111918524825073664,523347633027360537213511521⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g97_4 n) :=
    cheap (x:=buyer97 n) low (g97_4_ticket n)
      (by unfold buyer97 g97_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g97_4 ⟨136391898335755574475220990,1570042899082081611640534563⟩ ⟨45463966111918524825073664,523347633027360537213511521⟩
    64 64 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g97_5 n) :=
    cheap (x:=buyer97 n) low (g97_5_ticket n)
      (by unfold buyer97 g97_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g97_5 ⟨561283532245907713889806,6461081889226673298932241⟩ ⟨136391898335755574475220990,1570042899082081611640534563⟩
    77 77 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g97_6 n) :=
    cheap (x:=buyer97 n) low (g97_6_ticket n)
      (by unfold buyer97 g97_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g97_6 ⟨561283532245907713889806,6461081889226673298932241⟩ ⟨45463966111918524825070112,523347633027360537213511521⟩
    79 79 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g97_7 n) :=
    cheap (x:=buyer97 n) low (g97_7_ticket n)
      (by unfold buyer97 g97_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g97_7 ⟨45463966111918524825070112,523347633027360537213511521⟩ ⟨5051551790213169425007791,58149737003040059690390169⟩
    71 71 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g97_8 n) :=
    cheap (x:=buyer97 n) low (g97_8_ticket n)
      (by unfold buyer97 g97_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g97_8 ⟨20788278972070656069992,239299329230617529590083⟩ ⟨5051551790213169425007791,58149737003040059690390169⟩
    87 87 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g97_9 n) :=
    cheap (x:=buyer97 n) low (g97_9_ticket n)
      (by unfold buyer97 g97_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g97_9 ⟨20788278972070656069992,239299329230617529590083⟩ ⟨5051551790213169425007596,58149737003040059690390169⟩
    80 80 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g97_10 n) :=
    cheap (x:=buyer97 n) low (g97_10_ticket n)
      (by unfold buyer97 g97_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g97_10 ⟨5051551790213169425007596,58149737003040059690390169⟩ ⟨187094510748635904629912,2153693963075557766310747⟩
    75 75 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g97_11 n) :=
    cheap (x:=buyer97 n) low (g97_11_ticket n)
      (by unfold buyer97 g97_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g97_11 ⟨187094510748635904629912,2153693963075557766310747⟩ ⟨15154655370639508275024761,174449211009120179071170507⟩
    85 85 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g97_12 n) :=
    cheap (x:=buyer97 n) low (g97_12_ticket n)
      (by unfold buyer97 g97_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g97_12 ⟨24161415614484092751562300935706,278128389443693511257285776231761⟩ ⟨15154655370639508275024761,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid12
  have lo := Row314DyadicAnchor.contact inv b97 ⟨24161415614484092751562300935706,278128389443693511257285776231761⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b97) ⟨8053805204828030917187433645236,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b97 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7.trans (edge8.symm.trans (edge9.trans (edge10.trans (edge11.trans (edge12.symm))))))))))))).symm.trans hi.symm)


abbrev buyer98 (n : ℕ) : ℕ := 2201647173124496086580626+6535570744850851880239104*n
private def b98 : Form := ⟨2201647173124496086580626,6535570744850851880239104⟩
private def g98_0 : Form := ⟨1967778624892988728999458719451442,5841333965851681082096808370372608⟩
private theorem g98_0_ticket (n : ℕ) : Ticket (value g98_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_1 : Form := ⟨93498072641350760143536447948850,277548226488785437877530747994112⟩
private theorem g98_1_ticket (n : ℕ) : Ticket (value g98_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_2 : Form := ⟨1994625549682149549728777138431282,5921028831760756008053989290541056⟩
private theorem g98_2_ticket (n : ℕ) : Ticket (value g98_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_3 : Form := ⟨841482653772156841291827855004210,2497934038399068940897776731947008⟩
private theorem g98_3_ticket (n : ℕ) : Ticket (value g98_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_4 : Form := ⟨498656387420537387432194300170034,1480257207940189002013497322635264⟩
private theorem g98_4_ticket (n : ℕ) : Ticket (value g98_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_5 : Form := ⟨280494217924052280430609174475314,832644679466356313632592243982336⟩
private theorem g98_5_ticket (n : ℕ) : Ticket (value g98_5 n) := by
  let r := Row314JointInterior.b41472_6834[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_5) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_6 : Form := ⟨249328193710268693716097016678706,740128603970094501006748661317632⟩
private theorem g98_6_ticket (n : ℕ) : Ticket (value g98_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_7 : Form := ⟨373992290565403040574145517359666,1110192905955141751510122991976448⟩
private theorem g98_7_ticket (n : ℕ) : Ticket (value g98_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_8 : Form := ⟨207539151844182405011661733120306,616078191710919489127397757812736⟩
private theorem g98_8_ticket (n : ℕ) : Ticket (value g98_8 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_8) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 98. -/
theorem pay98 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer98 n)) (budget : L*(buyer98 n) ≤ old (buyer98 n)) : Q P (buyer98 n) := by
  have paid0 : Q P (value g98_0 n) :=
    cheap (x:=buyer98 n) low (g98_0_ticket n)
      (by unfold buyer98 g98_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g98_0 ⟨6529662013657728115868596,19383245667680019896796723⟩ ⟨10410390330600830062875971665961,30903154382632612361920641803529⟩
    109 109 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g98_1 n) :=
    cheap (x:=buyer98 n) low (g98_1_ticket n)
      (by unfold buyer98 g98_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g98_1 ⟨6529662013657728115868596,19383245667680019896796723⟩ ⟨58766958122919553042817387,174449211009120179071170507⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g98_2 n) :=
    cheap (x:=buyer98 n) low (g98_2_ticket n)
      (by unfold buyer98 g98_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g98_2 ⟨58766958122919553042817387,174449211009120179071170507⟩ ⟨1586707869318827932156068449,4710128697246244834921603689⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g98_3 n) :=
    cheap (x:=buyer98 n) low (g98_3_ticket n)
      (by unfold buyer98 g98_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g98_3 ⟨19588986040973184347605784,58149737003040059690390169⟩ ⟨1586707869318827932156068449,4710128697246244834921603689⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g98_4 n) :=
    cheap (x:=buyer98 n) low (g98_4_ticket n)
      (by unfold buyer98 g98_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g98_4 ⟨725518001517525346207622,2153693963075557766310747⟩ ⟨19588986040973184347605784,58149737003040059690390169⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g98_5 n) :=
    cheap (x:=buyer98 n) low (g98_5_ticket n)
      (by unfold buyer98 g98_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g98_5 ⟨725518001517525346207622,2153693963075557766310747⟩ ⟨2176554004552576038622864,6461081889226673298932241⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g98_6 n) :=
    cheap (x:=buyer98 n) low (g98_6_ticket n)
      (by unfold buyer98 g98_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g98_6 ⟨2176554004552576038622864,6461081889226673298932241⟩ ⟨58766958122919553042817321,174449211009120179071170507⟩
    87 87 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g98_7 n) :=
    cheap (x:=buyer98 n) low (g98_7_ticket n)
      (by unfold buyer98 g98_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g98_7 ⟨58766958122919553042817321,174449211009120179071170507⟩ ⟨19588986040973184347605796,58149737003040059690390169⟩
    86 86 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g98_8 n) :=
    cheap (x:=buyer98 n) low (g98_8_ticket n)
      (by unfold buyer98 g98_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g98_8 ⟨31231170991802490188627914997882,92709463147897837085761925410587⟩ ⟨19588986040973184347605796,58149737003040059690390169⟩
    101 101 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b98 ⟨31231170991802490188627914997882,92709463147897837085761925410587⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b98) ⟨10410390330600830062875971665961,30903154382632612361920641803529⟩
    65 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b98 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer99 (n : ℕ) : ℕ := 10371110604188060936879506+13071141489701703760478208*n
private def b99 : Form := ⟨10371110604188060936879506,13071141489701703760478208⟩
private def g99_0 : Form := ⟨9269446082207590081620469182417202,11682667931703362164193616740745216⟩
private theorem g99_0_ticket (n : ℕ) : Ticket (value g99_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_1 : Form := ⟨440433355752332557490449882941490,555096452977570875755061495988224⟩
private theorem g99_1_ticket (n : ℕ) : Ticket (value g99_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_2 : Form := ⟨9395911589383094559796263751607602,11842057663521512016107978581082112⟩
private theorem g99_2_ticket (n : ℕ) : Ticket (value g99_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_3 : Form := ⟨3963900201770993017414048769937970,4995868076798137881795553463894016⟩
private theorem g99_3_ticket (n : ℕ) : Ticket (value g99_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_4 : Form := ⟨2348977897345773639949065953464114,2960514415880378004026994645270528⟩
private theorem g99_4_ticket (n : ℕ) : Ticket (value g99_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_5 : Form := ⟨123871881305343531794188418657074,156120877399941808806111045746688⟩
private theorem g99_5_ticket (n : ℕ) : Ticket (value g99_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_6 : Form := ⟨117581512332806555570264788021810,148192864094476013827675719204864⟩
private theorem g99_6_ticket (n : ℕ) : Ticket (value g99_6 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_7 : Form := ⟨10570400538055981379770745138356018,13322314871461701018121475903717376⟩
private theorem g99_7_ticket (n : ℕ) : Ticket (value g99_7 n) := by
  let r := Row314JointInterior.b124416_103090[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_7) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_8 : Form := ⟨5285200269027990689885346066505522,6661157435730850509060737951858688⟩
private theorem g99_8_ticket (n : ℕ) : Ticket (value g99_8 n) := by
  let r := Row314JointInterior.b124416_103090[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_8) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_9 : Form := ⟨58790756166403277785132098761266,74096432047238006913837859602432⟩
private theorem g99_9_ticket (n : ℕ) : Ticket (value g99_9 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_9) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_10 : Form := ⟨61935940652671765897093898283826,78060438699970904403055522873344⟩
private theorem g99_10_ticket (n : ℕ) : Ticket (value g99_10 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_10) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_11 : Form := ⟨165162508407124709058899802671410,208161169866589078408148060995584⟩
private theorem g99_11_ticket (n : ℕ) : Ticket (value g99_11 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_11) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_12 : Form := ⟨143370232992295754391356852530,180695459953636352784850747392⟩
private theorem g99_12_ticket (n : ℕ) : Ticket (value g99_12 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_12) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_13 : Form := ⟨3266153120355737654728097378866,4116468447068778161879881089024⟩
private theorem g99_13_ticket (n : ℕ) : Ticket (value g99_13 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_13) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_14 : Form := ⟨41290627101781177264710761924914,52040292466647269602037015248896⟩
private theorem g99_14_ticket (n : ℕ) : Ticket (value g99_14 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_14) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_15 : Form := ⟨587244474336443409987265660490290,740128603970094501006748661317632⟩
private theorem g99_15_ticket (n : ℕ) : Ticket (value g99_15 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_15) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_16 : Form := ⟨9395911589383094559796225262614834,11842057663521512016107978581082112⟩
private theorem g99_16_ticket (n : ℕ) : Ticket (value g99_16 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_16) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_17 : Form := ⟨7927800403541986034828065014902578,9991736153596275763591106927788032⟩
private theorem g99_17_ticket (n : ℕ) : Ticket (value g99_17 n) := by
  let r := Row314JointInterior.b13824_8882[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_17) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_18 : Form := ⟨1761733423009330229961792225533746,2220385811910283503020245983952896⟩
private theorem g99_18_ticket (n : ℕ) : Ticket (value g99_18 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_18) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_19 : Form := ⟨977636891482831766420908930386226,1232156383421838978254795515625472⟩
private theorem g99_19_ticket (n : ℕ) : Ticket (value g99_19 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_19) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 99. -/
theorem pay99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer99 n)) (budget : L*(buyer99 n) ≤ old (buyer99 n)) : Q P (buyer99 n) := by
  have paid0 : Q P (value g99_0 n) :=
    cheap (x:=buyer99 n) low (g99_0_ticket n)
      (by unfold buyer99 g99_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g99_0 ⟨415242707826479665322670749,523347633027360537213511521⟩ ⟨24519666654445797757638386960186,30903154382632612361920641803529⟩
    110 110 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g99_1 n) :=
    cheap (x:=buyer99 n) low (g99_1_ticket n)
      (by unfold buyer99 g99_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g99_1 ⟨415242707826479665322670749,523347633027360537213511521⟩ ⟨1245728123479438995968012344,1570042899082081611640534563⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g99_2 n) :=
    cheap (x:=buyer99 n) low (g99_2_ticket n)
      (by unfold buyer99 g99_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g99_2 ⟨1245728123479438995968012344,1570042899082081611640534563⟩ ⟨1245728123479438995968012177,1570042899082081611640534563⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g99_3 n) :=
    cheap (x:=buyer99 n) low (g99_3_ticket n)
      (by unfold buyer99 g99_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g99_3 ⟨138414235942159888440890243,174449211009120179071170507⟩ ⟨1245728123479438995968012177,1570042899082081611640534563⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g99_4 n) :=
    cheap (x:=buyer99 n) low (g99_4_ticket n)
      (by unfold buyer99 g99_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g99_4 ⟨46138078647386629480296755,58149737003040059690390169⟩ ⟨138414235942159888440890243,174449211009120179071170507⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g99_5 n) :=
    cheap (x:=buyer99 n) low (g99_5_ticket n)
      (by unfold buyer99 g99_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g99_5 ⟨46138078647386629480296755,58149737003040059690390169⟩ ⟨3737184370438316987904018272,4710128697246244834921603689⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g99_6 n) :=
    cheap (x:=buyer99 n) low (g99_6_ticket n)
      (by unfold buyer99 g99_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g99_6 ⟨3737184370438316987904018272,4710128697246244834921603689⟩ ⟨138414235942159888440889567,174449211009120179071170507⟩
    72 72 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g99_7 n) :=
    cheap (x:=buyer99 n) low (g99_7_ticket n)
      (by unfold buyer99 g99_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g99_7 ⟨63289545469666158409186,79766443076872509863361⟩ ⟨138414235942159888440889567,174449211009120179071170507⟩
    88 88 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g99_8 n) :=
    cheap (x:=buyer99 n) low (g99_8_ticket n)
      (by unfold buyer99 g99_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g99_8 ⟨63289545469666158409186,79766443076872509863361⟩ ⟨15379359549128876493432097,19383245667680019896796723⟩
    87 87 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g99_9 n) :=
    cheap (x:=buyer99 n) low (g99_9_ticket n)
      (by unfold buyer99 g99_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g99_9 ⟨3737184370438316987903999510,4710128697246244834921603689⟩ ⟨15379359549128876493432097,19383245667680019896796723⟩
    71 71 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g99_10 n) :=
    cheap (x:=buyer99 n) low (g99_10_ticket n)
      (by unfold buyer99 g99_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g99_10 ⟨569605909226995425682676,717897987691852588770249⟩ ⟨3737184370438316987903999510,4710128697246244834921603689⟩
    79 79 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g99_11 n) :=
    cheap (x:=buyer99 n) low (g99_11_ticket n)
      (by unfold buyer99 g99_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g99_11 ⟨21096515156555386136393,26588814358957503287787⟩ ⟨569605909226995425682676,717897987691852588770249⟩
    82 82 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g99_12 n) :=
    cheap (x:=buyer99 n) low (g99_12_ticket n)
      (by unfold buyer99 g99_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g99_12 ⟨21096515156555386136393,26588814358957503287787⟩ ⟨1708817727680986277047247,2153693963075557766310747⟩
    75 75 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g99_13 n) :=
    cheap (x:=buyer99 n) low (g99_13_ticket n)
      (by unfold buyer99 g99_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g99_13 ⟨1708817727680986277047247,2153693963075557766310747⟩ ⟨21096515156555386136386,26588814358957503287787⟩
    70 70 0 0 n (by decide +kernel) paid13
  have paid14 : Q P (value g99_14 n) :=
    cheap (x:=buyer99 n) low (g99_14_ticket n)
      (by unfold buyer99 g99_14 value; norm_num <;> omega) budget
  have edge14 := Row314DyadicAnchor.align inv g99_14 ⟨21096515156555386136386,26588814358957503287787⟩ ⟨189868636408998475227559,239299329230617529590083⟩
    80 80 0 0 n (by decide +kernel) paid14
  have paid15 : Q P (value g99_15 n) :=
    cheap (x:=buyer99 n) low (g99_15_ticket n)
      (by unfold buyer99 g99_15 value; norm_num <;> omega) budget
  have edge15 := Row314DyadicAnchor.align inv g99_15 ⟨189868636408998475227559,239299329230617529590083⟩ ⟨5126453183042958831144076,6461081889226673298932241⟩
    87 87 0 0 n (by decide +kernel) paid15
  have paid16 : Q P (value g99_16 n) :=
    cheap (x:=buyer99 n) low (g99_16_ticket n)
      (by unfold buyer99 g99_16 value; norm_num <;> omega) budget
  have edge16 := Row314DyadicAnchor.align inv g99_16 ⟨138414235942159888440889676,174449211009120179071170507⟩ ⟨5126453183042958831144076,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid16
  have paid17 : Q P (value g99_17 n) :=
    cheap (x:=buyer99 n) low (g99_17_ticket n)
      (by unfold buyer99 g99_17 value; norm_num <;> omega) budget
  have edge17 := Row314DyadicAnchor.align inv g99_17 ⟨138414235942159888440889676,174449211009120179071170507⟩ ⟨1245728123479438995968007092,1570042899082081611640534563⟩
    86 86 0 0 n (by decide +kernel) paid17
  have paid18 : Q P (value g99_18 n) :=
    cheap (x:=buyer99 n) low (g99_18_ticket n)
      (by unfold buyer99 g99_18 value; norm_num <;> omega) budget
  have edge18 := Row314DyadicAnchor.align inv g99_18 ⟨138414235942159888440890261,174449211009120179071170507⟩ ⟨1245728123479438995968007092,1570042899082081611640534563⟩
    87 87 0 0 n (by decide +kernel) paid18
  have paid19 : Q P (value g99_19 n) :=
    cheap (x:=buyer99 n) low (g99_19_ticket n)
      (by unfold buyer99 g99_19 value; norm_num <;> omega) budget
  have edge19 := Row314DyadicAnchor.align inv g99_19 ⟨1986092999010109618368709343775065,2503155504993241601315571986085849⟩ ⟨138414235942159888440890261,174449211009120179071170507⟩
    102 102 0 0 n (by decide +kernel) paid19
  have lo := Row314DyadicAnchor.contact inv b99 ⟨1986092999010109618368709343775065,2503155504993241601315571986085849⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b99) ⟨24519666654445797757638386960186,30903154382632612361920641803529⟩
    66 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b99 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm.trans (edge11.symm.trans (edge12.trans (edge13.trans (edge14.trans (edge15.trans (edge16.symm.trans (edge17.trans (edge18.symm.trans (edge19.symm)))))))))))))))))))).symm.trans hi.symm)


abbrev buyer100 (n : ℕ) : ℕ := 3835539859337209056640402+26142282979403407520956416*n
private def b100 : Form := ⟨3835539859337209056640402,26142282979403407520956416⟩
private def g100_0 : Form := ⟨642771021816732937410686218274866,4381000474388760811572606277779456⟩
private theorem g100_0_ticket (n : ℕ) : Ticket (value g100_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_1 : Form := ⟨108590086175698079741946050629426,740128603970094501006748661317632⟩
private theorem g100_1_ticket (n : ℕ) : Ticket (value g100_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_2 : Form := ⟨868720689405584637935568630828850,5921028831760756008053989290541056⟩
private theorem g100_2_ticket (n : ℕ) : Ticket (value g100_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_3 : Form := ⟨1761145751565526220585313925706290,12003621991652557120041733255593984⟩
private theorem g100_3_ticket (n : ℕ) : Ticket (value g100_3 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_3) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_4 : Form := ⟨1855363425517591409340906851773234,12645791069395286513294994705481728⟩
private theorem g100_4_ticket (n : ℕ) : Ticket (value g100_4 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_5 : Form := ⟨361558699771912277293511172573490,2464312766843677956509591031250944⟩
private theorem g100_5_ticket (n : ℕ) : Ticket (value g100_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 100. -/
theorem pay100 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer100 n)) (budget : L*(buyer100 n) ≤ old (buyer100 n)) : Q P (buyer100 n) := by
  have paid0 : Q P (value g100_0 n) :=
    cheap (x:=buyer100 n) low (g100_0_ticket n)
      (by unfold buyer100 g100_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g100_0 ⟨8531605072933299817550831,58149737003040059690390169⟩ ⟨40806402584082712095051297262898,278128389443693511257285776231761⟩
    107 107 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g100_1 n) :=
    cheap (x:=buyer100 n) low (g100_1_ticket n)
      (by unfold buyer100 g100_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g100_1 ⟨8531605072933299817550831,58149737003040059690390169⟩ ⟨2843868357644433272516945,19383245667680019896796723⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g100_2 n) :=
    cheap (x:=buyer100 n) low (g100_2_ticket n)
      (by unfold buyer100 g100_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g100_2 ⟨2843868357644433272516945,19383245667680019896796723⟩ ⟨230353336969199095073872454,1570042899082081611640534563⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g100_3 n) :=
    cheap (x:=buyer100 n) low (g100_3_ticket n)
      (by unfold buyer100 g100_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g100_3 ⟨167927582650546140308853018875,1144561273430837494885949696427⟩ ⟨230353336969199095073872454,1570042899082081611640534563⟩
    72 72 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g100_4 n) :=
    cheap (x:=buyer100 n) low (g100_4_ticket n)
      (by unfold buyer100 g100_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g100_4 ⟨25594815218799899452652504,174449211009120179071170507⟩ ⟨167927582650546140308853018875,1144561273430837494885949696427⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g100_5 n) :=
    cheap (x:=buyer100 n) low (g100_5_ticket n)
      (by unfold buyer100 g100_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g100_5 ⟨122419207752248136285153891788690,834385168331080533771857328695283⟩ ⟨25594815218799899452652504,174449211009120179071170507⟩
    103 103 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b100 ⟨122419207752248136285153891788690,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b100) ⟨40806402584082712095051297262898,278128389443693511257285776231761⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b100 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer101 (n : ℕ) : ℕ := 5469432545549922026700178+26142282979403407520956416*n
private def b101 : Form := ⟨5469432545549922026700178,26142282979403407520956416⟩
private def g101_0 : Form := ⟨4888445607818829270047862904637746,23365335863406724328387233481490432⟩
private theorem g101_0_ticket (n : ℕ) : Ticket (value g101_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_1 : Form := ⟨4955139965562527553755772346995250,23684115327043024032215957162164224⟩
private theorem g101_1_ticket (n : ℕ) : Ticket (value g101_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_2 : Form := ⟨515578247699642149575360612026674,2464312766843677956509591031250944⟩
private theorem g101_2_ticket (n : ℕ) : Ticket (value g101_2 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 101. -/
theorem pay101 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer101 n)) (budget : L*(buyer101 n) ≤ old (buyer101 n)) : Q P (buyer101 n) := by
  have paid0 : Q P (value g101_0 n) :=
    cheap (x:=buyer101 n) low (g101_0_ticket n)
      (by unfold buyer101 g101_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g101_0 ⟨36497890906869910644600655,174449211009120179071170507⟩ ⟨19396475641437852182877219425795,92709463147897837085761925410587⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g101_1 n) :=
    cheap (x:=buyer101 n) low (g101_1_ticket n)
      (by unfold buyer101 g101_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g101_1 ⟨36497890906869910644600655,174449211009120179071170507⟩ ⟨4055321211874434516066740,19383245667680019896796723⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g101_2 n) :=
    cheap (x:=buyer101 n) low (g101_2_ticket n)
      (by unfold buyer101 g101_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g101_2 ⟨523704842318822008937684924496437,2503155504993241601315571986085849⟩ ⟨4055321211874434516066740,19383245667680019896796723⟩
    103 103 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b101 ⟨523704842318822008937684924496437,2503155504993241601315571986085849⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b101) ⟨19396475641437852182877219425795,92709463147897837085761925410587⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b101 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer102 (n : ℕ) : ℕ := 18540574035251625787178386+26142282979403407520956416*n
private def b102 : Form := ⟨18540574035251625787178386,26142282979403407520956416⟩
private def g102_0 : Form := ⟨16571113539522191434241479645382962,23365335863406724328387233481490432⟩
private theorem g102_0_ticket (n : ℕ) : Ticket (value g102_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_1 : Form := ⟨787368638863314354837363317934130,1110192905955141751510122991976448⟩
private theorem g102_1_ticket (n : ℕ) : Ticket (value g102_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_2 : Form := ⟨6298949110906514838698905217868082,8881543247641134012080983935811584⟩
private theorem g102_2_ticket (n : ℕ) : Ticket (value g102_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_3 : Form := ⟨4484310451026220036534669600246066,6322895534697643256647497352740864⟩
private theorem g102_3_ticket (n : ℕ) : Ticket (value g102_3 n) := by
  let r := Row314JointInterior.b124416_103090[20]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_3) (r:=r) .b124416_103090Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_4 : Form := ⟨1891818471526686577913063736717874,2667471553700568248898162945687552⟩
private theorem g102_4_ticket (n : ℕ) : Ticket (value g102_4 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_5 : Form := ⟨1993026867122764460682075376954162,2810175793198952558509998823440384⟩
private theorem g102_5_ticket (n : ℕ) : Ticket (value g102_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_6 : Form := ⟨1747734631121481127830156127652146,2464312766843677956509591031250944⟩
private theorem g102_6_ticket (n : ℕ) : Ticket (value g102_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 102. -/
theorem pay102 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer102 n)) (budget : L*(buyer102 n) ≤ old (buyer102 n)) : Q P (buyer102 n) := by
  have paid0 : Q P (value g102_0 n) :=
    cheap (x:=buyer102 n) low (g102_0_ticket n)
      (by unfold buyer102 g102_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g102_0 ⟨371167489234290000540557726,523347633027360537213511521⟩ ⟨21917069071795590241919394043696,30903154382632612361920641803529⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g102_1 n) :=
    cheap (x:=buyer102 n) low (g102_1_ticket n)
      (by unfold buyer102 g102_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g102_1 ⟨371167489234290000540557726,523347633027360537213511521⟩ ⟨371167489234290000540557741,523347633027360537213511521⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g102_2 n) :=
    cheap (x:=buyer102 n) low (g102_2_ticket n)
      (by unfold buyer102 g102_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g102_2 ⟨13746944045714444464465100,19383245667680019896796723⟩ ⟨371167489234290000540557741,523347633027360537213511521⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g102_3 n) :=
    cheap (x:=buyer102 n) low (g102_3_ticket n)
      (by unfold buyer102 g102_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g102_3 ⟨13746944045714444464465100,19383245667680019896796723⟩ ⟨1113502467702870001621672876,1570042899082081611640534563⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g102_4 n) :=
    cheap (x:=buyer102 n) low (g102_4_ticket n)
      (by unfold buyer102 g102_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g102_4 ⟨30064566627977490043785167635,42391158275216203514294433201⟩ ⟨1113502467702870001621672876,1570042899082081611640534563⟩
    73 73 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g102_5 n) :=
    cheap (x:=buyer102 n) low (g102_5_ticket n)
      (by unfold buyer102 g102_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g102_5 ⟨41240832137143333393395305,58149737003040059690390169⟩ ⟨30064566627977490043785167635,42391158275216203514294433201⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g102_6 n) :=
    cheap (x:=buyer102 n) low (g102_6_ticket n)
      (by unfold buyer102 g102_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g102_6 ⟨591760864938480936531823639179787,834385168331080533771857328695283⟩ ⟨41240832137143333393395305,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b102 ⟨591760864938480936531823639179787,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b102) ⟨21917069071795590241919394043696,30903154382632612361920641803529⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b102 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer103 (n : ℕ) : ℕ := 25076144780102477667417490+26142282979403407520956416*n
private def b103 : Form := ⟨25076144780102477667417490,26142282979403407520956416⟩
private def g103_0 : Form := ⟨22412447505373872516338288015755570,23365335863406724328387233481490432⟩
private theorem g103_0_ticket (n : ℕ) : Ticket (value g103_0 n) := by
  let r := Row314JointInterior.b124416_23730[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_0) (r:=r) .b124416_23730Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_1 : Form := ⟨5679556615211198894479434770375986,5921028831760756008053989290541056⟩
private theorem g103_1_ticket (n : ℕ) : Ticket (value g103_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_2 : Form := ⟨66557304084506237044680841889842,69387056622196359469382686998528⟩
private theorem g103_2_ticket (n : ℕ) : Ticket (value g103_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_3 : Form := ⟨22185768028168745681560228219186,23129018874065453156460895666176⟩
private theorem g103_3_ticket (n : ℕ) : Ticket (value g103_3 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_3) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_4 : Form := ⟨505419527891719237558043948200498,526907961224803604720624779395072⟩
private theorem g103_4_ticket (n : ℕ) : Ticket (value g103_4 n) := by
  let r := Row314JointInterior.b13824_12978[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_4) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_5 : Form := ⟨6389501192112598756289345715521842,6661157435730850509060737951858688⟩
private theorem g103_5_ticket (n : ℕ) : Ticket (value g103_5 n) := by
  let r := Row314JointInterior.b13824_12978[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_5) (r:=r) .b13824_12978Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_6 : Form := ⟨2363812822832400616957553885464882,2464312766843677956509591031250944⟩
private theorem g103_6_ticket (n : ℕ) : Ticket (value g103_6 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_6) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 103. -/
theorem pay103 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer103 n)) (budget : L*(buyer103 n) ≤ old (buyer103 n)) : Q P (buyer103 n) := by
  have paid0 : Q P (value g103_0 n) :=
    cheap (x:=buyer103 n) low (g103_0_ticket n)
      (by unfold buyer103 g103_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g103_0 ⟨55778266387903348315992845,58149737003040059690390169⟩ ⟨9880952555817914444133184831526,10301051460877537453973547267843⟩
    111 111 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g103_1 n) :=
    cheap (x:=buyer103 n) low (g103_1_ticket n)
      (by unfold buyer103 g103_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g103_1 ⟨55778266387903348315992845,58149737003040059690390169⟩ ⟨18592755462634449438664283,19383245667680019896796723⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g103_2 n) :=
    cheap (x:=buyer103 n) low (g103_2_ticket n)
      (by unfold buyer103 g103_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g103_2 ⟨2065861718070494382073808,2153693963075557766310747⟩ ⟨18592755462634449438664283,19383245667680019896796723⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g103_3 n) :=
    cheap (x:=buyer103 n) low (g103_3_ticket n)
      (by unfold buyer103 g103_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g103_3 ⟨2065861718070494382073808,2153693963075557766310747⟩ ⟨55778266387903348315992683,58149737003040059690390169⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g103_4 n) :=
    cheap (x:=buyer103 n) low (g103_4_ticket n)
      (by unfold buyer103 g103_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g103_4 ⟨55778266387903348315992683,58149737003040059690390169⟩ ⟨6197585154211483146221410,6461081889226673298932241⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g103_5 n) :=
    cheap (x:=buyer103 n) low (g103_5_ticket n)
      (by unfold buyer103 g103_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g103_5 ⟨6197585154211483146221410,6461081889226673298932241⟩ ⟨55778266387903348315992847,58149737003040059690390169⟩
    87 87 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g103_6 n) :=
    cheap (x:=buyer103 n) low (g103_6_ticket n)
      (by unfold buyer103 g103_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g103_6 ⟨800357157021251069974787971353608,834385168331080533771857328695283⟩ ⟨55778266387903348315992847,58149737003040059690390169⟩
    103 103 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b103 ⟨800357157021251069974787971353608,834385168331080533771857328695283⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b103) ⟨9880952555817914444133184831526,10301051460877537453973547267843⟩
    67 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b103 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths12
