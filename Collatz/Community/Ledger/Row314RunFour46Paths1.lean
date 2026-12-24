import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46Paths1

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


abbrev buyer8 (n : ℕ) : ℕ := 50071474353067635555730+51059146444147280314368*n
private def b8 : Form := ⟨50071474353067635555730,51059146444147280314368⟩
private def g8_0 : Form := ⟨37760060542582738346310375358258,38504886981932468070462359863296⟩
private theorem g8_0_ticket (n : ℕ) : Ticket (value g8_0 n) := by
  let donor := Row314JointCheap.book729_131[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[1]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g8_0) (g:=donor) (e:=origin)
    .of729_131 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨1953710933453027694294,1992248359960631574528⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g8_1 : Form := ⟨5310008513800697579949920498482,5414749731834253322408769355776⟩
private theorem g8_1_ticket (n : ℕ) : Ticket (value g8_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g8_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 8. -/
theorem pay8 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer8 n)) (budget : L*(buyer8 n) ≤ old (buyer8 n)) : Q P (buyer8 n) := by
  have paid0 : Q P (value g8_0 n) :=
    cheap (x:=buyer8 n) low (g8_0_ticket n)
      (by unfold buyer8 g8_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g8_0 ⟨13857052341550474733257936046,14130386091738734504764811067⟩ ⟨704011194510515405845547,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g8_1 n) :=
    cheap (x:=buyer8 n) low (g8_1_ticket n)
      (by unfold buyer8 g8_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g8_1 ⟨124713471073954272599321424416,127173474825648610542883299603⟩ ⟨704011194510515405845547,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b8 ⟨124713471073954272599321424416,127173474825648610542883299603⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b8) ⟨13857052341550474733257936046,14130386091738734504764811067⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b8 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer9 (n : ℕ) : ℕ := 44398235859273493298578+51059146444147280314368*n
private def b9 : Form := ⟨44398235859273493298578,51059146444147280314368⟩
private def g9_0 : Form := ⟨33481739766812464116259002040114,38504886981932468070462359863296⟩
private theorem g9_0_ticket (n : ℕ) : Ticket (value g9_0 n) := by
  let donor := Row314JointCheap.book729_131[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[1]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g9_0) (g:=donor) (e:=origin)
    .of729_131 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨1732350004568513074902,1992248359960631574528⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g9_1 : Form := ⟨4708369654708002766348946125618,5414749731834253322408769355776⟩
private theorem g9_1_ticket (n : ℕ) : Ticket (value g9_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g9_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 9. -/
theorem pay9 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer9 n)) (budget : L*(buyer9 n) ≤ old (buyer9 n)) : Q P (buyer9 n) := by
  have paid0 : Q P (value g9_0 n) :=
    cheap (x:=buyer9 n) low (g9_0_ticket n)
      (by unfold buyer9 g9_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g9_0 ⟨12287009442468393121617401483,14130386091738734504764811067⟩ ⟨624244751433642895982186,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g9_1 n) :=
    cheap (x:=buyer9 n) low (g9_1_ticket n)
      (by unfold buyer9 g9_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g9_1 ⟨110583084982215538094556613349,127173474825648610542883299603⟩ ⟨624244751433642895982186,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b9 ⟨110583084982215538094556613349,127173474825648610542883299603⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b9) ⟨12287009442468393121617401483,14130386091738734504764811067⟩
    58 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b9 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer10 (n : ℕ) : ℕ := 120986955525494413770130+204236585776589121257472*n
private def b10 : Form := ⟨120986955525494413770130,204236585776589121257472⟩
private def g10_0 : Form := ⟨12830494252459382749962100159282,21658998927337013289635077423104⟩
private theorem g10_0_ticket (n : ℕ) : Ticket (value g10_0 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_0) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_1 : Form := ⟨13701313930726889684651909914930,23129018874065453156460895666176⟩
private theorem g10_1_ticket (n : ℕ) : Ticket (value g10_1 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g10_2 : Form := ⟨11404883779963895777744087566642,19252443490966234035231179931648⟩
private theorem g10_2_ticket (n : ℕ) : Ticket (value g10_2 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g10_2) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 10. -/
theorem pay10 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer10 n)) (budget : L*(buyer10 n) ≤ old (buyer10 n)) : Q P (buyer10 n) := by
  have paid0 : Q P (value g10_0 n) :=
    cheap (x:=buyer10 n) low (g10_0_ticket n)
      (by unfold buyer10 g10_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g10_0 ⟨226007472915516340431661172066,381520424476945831628649898809⟩ ⟨11482369197557097009178529,19383245667680019896796723⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g10_1 n) :=
    cheap (x:=buyer10 n) low (g10_1_ticket n)
      (by unfold buyer10 g10_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g10_1 ⟨11482369197557097009178529,19383245667680019896796723⟩ ⟨3827456399185699003059509,6461081889226673298932241⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g10_2 n) :=
    cheap (x:=buyer10 n) low (g10_2_ticket n)
      (by unfold buyer10 g10_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g10_2 ⟨678022418746549021294983516196,1144561273430837494885949696427⟩ ⟨3827456399185699003059509,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b10 ⟨678022418746549021294983516196,1144561273430837494885949696427⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b10) ⟨226007472915516340431661172066,381520424476945831628649898809⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b10 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer11 (n : ℕ) : ℕ := 69927809081347133455762+204236585776589121257472*n
private def b11 : Form := ⟨69927809081347133455762,204236585776589121257472⟩
private def g11_0 : Form := ⟨9887659360833505903404328493362,28878665236449351052846769897472⟩
private theorem g11_0_ticket (n : ℕ) : Ticket (value g11_0 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_0) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_1 : Form := ⟨37542206635664717726988309549874,109648682069643629778777579454464⟩
private theorem g11_1_ticket (n : ℕ) : Ticket (value g11_1 n) := by
  let donor := Row314JointCheap.book729_87[0]'(by decide +kernel)
  let origin := Row314FootRank.b243_130[7]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g11_1) (g:=donor) (e:=origin)
    .of729_87 (List.getElem_mem (by decide +kernel))
    .of243_130 (List.getElem_mem (by decide +kernel))
    ⟨124316105033506015032490,363087263602825104457728⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g11_2 : Form := ⟨1979764803052631598884109668146,5782254718516363289115223916544⟩
private theorem g11_2_ticket (n : ℕ) : Ticket (value g11_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_3 : Form := ⟨2471914840208376475850843787058,7219666309112337763211692474368⟩
private theorem g11_3_ticket (n : ℕ) : Ticket (value g11_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g11_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨21827793476390630897334,63751947518740210384896⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g11_4 : Form := ⟨66741700685626164847979448633394,194930990346033119606715696807936⟩
private theorem g11_4_ticket (n : ℕ) : Ticket (value g11_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_5 : Form := ⟨66741700685626164847979573030962,194930990346033119606715696807936⟩
private theorem g11_5_ticket (n : ℕ) : Ticket (value g11_5 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g11_6 : Form := ⟨15624943187489984637478523499058,45635421608216258453881315393536⟩
private theorem g11_6_ticket (n : ℕ) : Ticket (value g11_6 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g11_6) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 11. -/
theorem pay11 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer11 n)) (budget : L*(buyer11 n) ≤ old (buyer11 n)) : Q P (buyer11 n) := by
  have paid0 : Q P (value g11_0 n) :=
    cheap (x:=buyer11 n) low (g11_0_ticket n)
      (by unfold buyer11 g11_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g11_0 ⟨6636557780637092034979270,19383245667680019896796723⟩ ⟨43542455598759960841499565788,127173474825648610542883299603⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g11_1 n) :=
    cheap (x:=buyer11 n) low (g11_1_ticket n)
      (by unfold buyer11 g11_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g11_1 ⟨6636557780637092034979270,19383245667680019896796723⟩ ⟨245798436319892297591825,717897987691852588770249⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g11_2 n) :=
    cheap (x:=buyer11 n) low (g11_2_ticket n)
      (by unfold buyer11 g11_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g11_2 ⟨81932812106630765863940,239299329230617529590083⟩ ⟨245798436319892297591825,717897987691852588770249⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g11_3 n) :=
    cheap (x:=buyer11 n) low (g11_3_ticket n)
      (by unfold buyer11 g11_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g11_3 ⟨19909673341911276104938073,58149737003040059690390169⟩ ⟨81932812106630765863940,239299329230617529590083⟩
    93 93 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g11_4 n) :=
    cheap (x:=buyer11 n) low (g11_4_ticket n)
      (by unfold buyer11 g11_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g11_4 ⟨245798436319892297591827,717897987691852588770249⟩ ⟨19909673341911276104938073,58149737003040059690390169⟩
    93 93 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g11_5 n) :=
    cheap (x:=buyer11 n) low (g11_5_ticket n)
      (by unfold buyer11 g11_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g11_5 ⟨245798436319892297591827,717897987691852588770249⟩ ⟨2212185926879030678326435,6461081889226673298932241⟩
    93 93 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g11_6 n) :=
    cheap (x:=buyer11 n) low (g11_6_ticket n)
      (by unfold buyer11 g11_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g11_6 ⟨130627366796279882524498697363,381520424476945831628649898809⟩ ⟨2212185926879030678326435,6461081889226673298932241⟩
    102 102 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b11 ⟨130627366796279882524498697363,381520424476945831628649898809⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b11) ⟨43542455598759960841499565788,127173474825648610542883299603⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b11 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer12 (n : ℕ) : ℕ := 172046101969641694084498+204236585776589121257472*n
private def b12 : Form := ⟨172046101969641694084498,204236585776589121257472⟩
private def g12_0 : Form := ⟨115327961974794341593257525478450,136906264824648775361643946180608⟩
private theorem g12_0_ticket (n : ℕ) : Ticket (value g12_0 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_0) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_1 : Form := ⟨72980975937174544289483277617458,86635995709348053158540309692416⟩
private theorem g12_1_ticket (n : ℕ) : Ticket (value g12_1 n) := by
  let r := Row314JointInterior.b41472_18610[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_1) (r:=r) .b41472_18610Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_2 : Form := ⟨109471463905761816434225019226162,129953993564022079737810464538624⟩
private theorem g12_2_ticket (n : ℕ) : Ticket (value g12_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_3 : Form := ⟨164207195858642724651337297037362,194930990346033119606715696807936⟩
private theorem g12_3_ticket (n : ℕ) : Ticket (value g12_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_4 : Form := ⟨164207195858642724651337421434930,194930990346033119606715696807936⟩
private theorem g12_4_ticket (n : ℕ) : Ticket (value g12_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g12_5 : Form := ⟨38442653991598113864419181195826,45635421608216258453881315393536⟩
private theorem g12_5_ticket (n : ℕ) : Ticket (value g12_5 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g12_5) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 12. -/
theorem pay12 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer12 n)) (budget : L*(buyer12 n) ≤ old (buyer12 n)) : Q P (buyer12 n) := by
  have paid0 : Q P (value g12_0 n) :=
    cheap (x:=buyer12 n) low (g12_0_ticket n)
      (by unfold buyer12 g12_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g12_0 ⟨35709731003861422037647071863,42391158275216203514294433201⟩ ⟨1814242290497455775930852,2153693963075557766310747⟩
    102 102 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g12_1 n) :=
    cheap (x:=buyer12 n) low (g12_1_ticket n)
      (by unfold buyer12 g12_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g12_1 ⟨1814242290497455775930852,2153693963075557766310747⟩ ⟨604747430165818591976951,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g12_2 n) :=
    cheap (x:=buyer12 n) low (g12_2_ticket n)
      (by unfold buyer12 g12_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g12_2 ⟨604747430165818591976951,717897987691852588770249⟩ ⟨146953625530293917850399473,174449211009120179071170507⟩
    94 94 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g12_3 n) :=
    cheap (x:=buyer12 n) low (g12_3_ticket n)
      (by unfold buyer12 g12_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g12_3 ⟨1814242290497455775930855,2153693963075557766310747⟩ ⟨146953625530293917850399473,174449211009120179071170507⟩
    93 93 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g12_4 n) :=
    cheap (x:=buyer12 n) low (g12_4_ticket n)
      (by unfold buyer12 g12_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g12_4 ⟨1814242290497455775930855,2153693963075557766310747⟩ ⟨16328180614477101983377667,19383245667680019896796723⟩
    93 93 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g12_5 n) :=
    cheap (x:=buyer12 n) low (g12_5_ticket n)
      (by unfold buyer12 g12_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g12_5 ⟨964162737104258395016470940303,1144561273430837494885949696427⟩ ⟨16328180614477101983377667,19383245667680019896796723⟩
    102 102 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b12 ⟨964162737104258395016470940303,1144561273430837494885949696427⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b12) ⟨35709731003861422037647071863,42391158275216203514294433201⟩
    60 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b12 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer13 (n : ℕ) : ℕ := 18868662637199853141394+408473171553178242514944*n
private def b13 : Form := ⟨18868662637199853141394,408473171553178242514944⟩
private def g13_0 : Form := ⟨2000994788790876105144561447730,43317997854674026579270154846208⟩
private theorem g13_0_ticket (n : ℕ) : Ticket (value g13_0 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_0) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_1 : Form := ⟨2136804493694163106421462081842,46258037748130906312921791332352⟩
private theorem g13_1_ticket (n : ℕ) : Ticket (value g13_1 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_2 : Form := ⟨7597527088690357711720753733938,164473023104465444668166369181696⟩
private theorem g13_2_ticket (n : ℕ) : Ticket (value g13_2 n) := by
  let r := Row314JointInterior.b4608_1202[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_3 : Form := ⟨15632771787428719571441699122,338421858239640832650548084736⟩
private theorem g13_3_ticket (n : ℕ) : Ticket (value g13_3 n) := by
  let r := Row314JointInterior.b41472_18610[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_3) (r:=r) .b41472_18610Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_4 : Form := ⟨17094435949553304851371515840562,370064301985047250503374330658816⟩
private theorem g13_4_ticket (n : ℕ) : Ticket (value g13_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g13_5 : Form := ⟨1778662034480778760128497600818,38504886981932468070462359863296⟩
private theorem g13_5_ticket (n : ℕ) : Ticket (value g13_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g13_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 13. -/
theorem pay13 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer13 n)) (budget : L*(buyer13 n) ≤ old (buyer13 n)) : Q P (buyer13 n) := by
  have paid0 : Q P (value g13_0 n) :=
    cheap (x:=buyer13 n) low (g13_0_ticket n)
      (by unfold buyer13 g13_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g13_0 ⟨17623630338521712308668111331,381520424476945831628649898809⟩ ⟨895373181858543530390084,19383245667680019896796723⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g13_1 n) :=
    cheap (x:=buyer13 n) low (g13_1_ticket n)
      (by unfold buyer13 g13_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g13_1 ⟨895373181858543530390084,19383245667680019896796723⟩ ⟨895373181858543530390083,19383245667680019896796723⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g13_2 n) :=
    cheap (x:=buyer13 n) low (g13_2_ticket n)
      (by unfold buyer13 g13_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g13_2 ⟨5874543446173904102889370445,127173474825648610542883299603⟩ ⟨895373181858543530390083,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g13_3 n) :=
    cheap (x:=buyer13 n) low (g13_3_ticket n)
      (by unfold buyer13 g13_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g13_3 ⟨5874543446173904102889370445,127173474825648610542883299603⟩ ⟨99485909095393725598897,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g13_4 n) :=
    cheap (x:=buyer13 n) low (g13_4_ticket n)
      (by unfold buyer13 g13_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g13_4 ⟨99485909095393725598897,2153693963075557766310747⟩ ⟨99485909095393725598898,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g13_5 n) :=
    cheap (x:=buyer13 n) low (g13_5_ticket n)
      (by unfold buyer13 g13_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g13_5 ⟨158612673046695410778013001974,3433683820292512484657849089281⟩ ⟨99485909095393725598898,2153693963075557766310747⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b13 ⟨158612673046695410778013001974,3433683820292512484657849089281⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b13) ⟨17623630338521712308668111331,381520424476945831628649898809⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b13 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer14 (n : ℕ) : ℕ := 223105248413788974398866+408473171553178242514944*n
private def b14 : Form := ⟨223105248413788974398866,408473171553178242514944⟩
private def g14_0 : Form := ⟨23659993716127889394779638870834,43317997854674026579270154846208⟩
private theorem g14_0_ticket (n : ℕ) : Ticket (value g14_0 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_0) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g14_1 : Form := ⟨21031105525447012795359677532466,38504886981932468070462359863296⟩
private theorem g14_1_ticket (n : ℕ) : Ticket (value g14_1 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g14_1) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 14. -/
theorem pay14 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer14 n)) (budget : L*(buyer14 n) ≤ old (buyer14 n)) : Q P (buyer14 n) := by
  have paid0 : Q P (value g14_0 n) :=
    cheap (x:=buyer14 n) low (g14_0_ticket n)
      (by unfold buyer14 g14_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g14_0 ⟨69461280858998209374331020245,127173474825648610542883299603⟩ ⟨3528998671899517826262815,6461081889226673298932241⟩
    94 94 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g14_1 n) :=
    cheap (x:=buyer14 n) low (g14_1_ticket n)
      (by unfold buyer14 g14_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g14_1 ⟨5626363749578854959320812639844,10301051460877537453973547267843⟩ ⟨3528998671899517826262815,6461081889226673298932241⟩
    97 97 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b14 ⟨5626363749578854959320812639844,10301051460877537453973547267843⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b14) ⟨69461280858998209374331020245,127173474825648610542883299603⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b14 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer15 (n : ℕ) : ℕ := 11777114519957175319954+102118292888294560628736*n
private def b15 : Form := ⟨11777114519957175319954,102118292888294560628736⟩
private def g15_0 : Form := ⟨15419089073148241828899861298,133697524242821069689105416192⟩
private theorem g15_0_ticket (n : ℕ) : Ticket (value g15_0 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_0) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_1 : Form := ⟨10669708484535123418981821184306,92516075496261812625843582664704⟩
private theorem g15_1_ticket (n : ℕ) : Ticket (value g15_1 n) := by
  let r := Row314JointInterior.b41472_15538[16]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_1) (r:=r) .b41472_15538Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_2 : Form := ⟨9002566533826510384765861195570,78060438699970904403055522873344⟩
private theorem g15_2_ticket (n : ℕ) : Ticket (value g15_2 n) := by
  let r := Row314JointInterior.b13824_8882[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_2) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_3 : Form := ⟨2000570340850335641059080265522,17346764155549089867345671749632⟩
private theorem g15_3_ticket (n : ℕ) : Ticket (value g15_3 n) := by
  let r := Row314JointInterior.b13824_8882[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_3) (r:=r) .b13824_8882Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g15_4 : Form := ⟨1110174413266673411682970519858,9626221745483117017615589965824⟩
private theorem g15_4_ticket (n : ℕ) : Ticket (value g15_4 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g15_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 15. -/
theorem pay15 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer15 n)) (budget : L*(buyer15 n) ≤ old (buyer15 n)) : Q P (buyer15 n) := by
  have paid0 : Q P (value g15_0 n) :=
    cheap (x:=buyer15 n) low (g15_0_ticket n)
      (by unfold buyer15 g15_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g15_0 ⟨44000047432076722038238424570,381520424476945831628649898809⟩ ⟨3066438958178258597548,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g15_1 n) :=
    cheap (x:=buyer15 n) low (g15_1_ticket n)
      (by unfold buyer15 g15_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g15_1 ⟨248381555612438946400868,2153693963075557766310747⟩ ⟨3066438958178258597548,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g15_2 n) :=
    cheap (x:=buyer15 n) low (g15_2_ticket n)
      (by unfold buyer15 g15_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g15_2 ⟨248381555612438946400868,2153693963075557766310747⟩ ⟨2235434000511950517607834,19383245667680019896796723⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g15_3 n) :=
    cheap (x:=buyer15 n) low (g15_3_ticket n)
      (by unfold buyer15 g15_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g15_3 ⟨82793851870812982133930,717897987691852588770249⟩ ⟨2235434000511950517607834,19383245667680019896796723⟩
    80 80 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g15_4 n) :=
    cheap (x:=buyer15 n) low (g15_4_ticket n)
      (by unfold buyer15 g15_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g15_4 ⟨396000426888690498344145821138,3433683820292512484657849089281⟩ ⟨82793851870812982133930,717897987691852588770249⟩
    95 95 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b15 ⟨396000426888690498344145821138,3433683820292512484657849089281⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b15) ⟨44000047432076722038238424570,381520424476945831628649898809⟩
    59 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b15 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFour46Paths1
