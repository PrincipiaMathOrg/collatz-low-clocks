import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths11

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


abbrev buyer88 (n : ℕ) : ℕ := 108081450756018928018+1196698744784701882368*n
private def b88 : Form := ⟨108081450756018928018,1196698744784701882368⟩
private def g88_0 : Form := ⟨20376682416519540021352488754,225614572159760555100365389824⟩
private theorem g88_0_ticket (n : ℕ) : Ticket (value g88_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_1 : Form := ⟨61130047249558620064057459762,676843716479281665301096169472⟩
private theorem g88_1_ticket (n : ℕ) : Ticket (value g88_1 n) := by
  let r := Row314JointInterior.b41472_3762[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_1) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_2 : Form := ⟨45847535437168965047995144498,507632787359461248975822127104⟩
private theorem g88_2_ticket (n : ℕ) : Ticket (value g88_2 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_3 : Form := ⟨36225213184923626704590655282,401092572728463209067316248576⟩
private theorem g88_3_ticket (n : ℕ) : Ticket (value g88_3 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_3) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_4 : Form := ⟨12075071061641208901530215986,133697524242821069689105416192⟩
private theorem g88_4_ticket (n : ℕ) : Ticket (value g88_4 n) := by
  let r := Row314JointInterior.b41472_6834[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_5 : Form := ⟨81506729666078160085328951602,902458288639042220401461559296⟩
private theorem g88_5_ticket (n : ℕ) : Ticket (value g88_5 n) := by
  let r := Row314JointInterior.b41472_6834[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_5) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g88_6 : Form := ⟨108675639554770880113772422450,1203277718185389627201948745728⟩
private theorem g88_6_ticket (n : ℕ) : Ticket (value g88_6 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g88_6) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:739:13. -/
theorem pay88 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer88 n)) : Q P (buyer88 n) := by
  apply transfer inv low (by constructor <;> unfold buyer88 <;> omega) (by unfold buyer88; omega)
  intro budget
  have paid0 : Q P (value g88_0 n) :=
    cheap (x:=buyer88 n) low (g88_0_ticket n)
      (by unfold buyer88 g88_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g88_0 ⟨800468132942851940051,8862938119652501095929⟩ ⟨194513756305113021430991,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g88_1 n) :=
    cheap (x:=buyer88 n) low (g88_1_ticket n)
      (by unfold buyer88 g88_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g88_1 ⟨194513756305113021430991,2153693963075557766310747⟩ ⟨7204213196485667460407,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g88_2 n) :=
    cheap (x:=buyer88 n) low (g88_2_ticket n)
      (by unfold buyer88 g88_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g88_2 ⟨21612639589457002381199,239299329230617529590083⟩ ⟨7204213196485667460407,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g88_3 n) :=
    cheap (x:=buyer88 n) low (g88_3_ticket n)
      (by unfold buyer88 g88_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g88_3 ⟨21612639589457002381199,239299329230617529590083⟩ ⟨2401404398828555820134,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g88_4 n) :=
    cheap (x:=buyer88 n) low (g88_4_ticket n)
      (by unfold buyer88 g88_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g88_4 ⟨2401404398828555820134,26588814358957503287787⟩ ⟨5251871420238051578631350,58149737003040059690390169⟩
    92 92 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g88_5 n) :=
    cheap (x:=buyer88 n) low (g88_5_ticket n)
      (by unfold buyer88 g88_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g88_5 ⟨64837918768371007143596,717897987691852588770249⟩ ⟨5251871420238051578631350,58149737003040059690390169⟩
    90 90 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g88_6 n) :=
    cheap (x:=buyer88 n) low (g88_6_ticket n)
      (by unfold buyer88 g88_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g88_6 ⟨2401404398828555820148,26588814358957503287787⟩ ⟨64837918768371007143596,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b88 ⟨2401404398828555820148,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b88) ⟨800468132942851940051,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b88 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer89 (n : ℕ) : ℕ := 138758542602306451858+1196698744784701882368*n
private def b89 : Form := ⟨138758542602306451858,1196698744784701882368⟩
private def g89_0 : Form := ⟨136251349455310687015047730,1175075896665419557814403072⟩
private theorem g89_0_ticket (n : ℕ) : Ticket (value g89_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_1 : Form := ⟨37247712657345559062889353010,321236373250909071617512439808⟩
private theorem g89_1_ticket (n : ℕ) : Ticket (value g89_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g89_2 : Form := ⟨82679337387992973928280396338,713053462628379038341895553024⟩
private theorem g89_2_ticket (n : ℕ) : Ticket (value g89_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g89_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:949:13. -/
theorem pay89 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer89 n)) : Q P (buyer89 n) := by
  apply transfer inv low (by constructor <;> unfold buyer89 <;> omega) (by unfold buyer89; omega)
  intro budget
  have paid0 : Q P (value g89_0 n) :=
    cheap (x:=buyer89 n) low (g89_0_ticket n)
      (by unfold buyer89 g89_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g89_0 ⟨1027667474389022012075,8862938119652501095929⟩ ⟨3083002423167066036272,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g89_1 n) :=
    cheap (x:=buyer89 n) low (g89_1_ticket n)
      (by unfold buyer89 g89_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g89_1 ⟨249723196276532348931970,2153693963075557766310747⟩ ⟨1027667474389022012075,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g89_2 n) :=
    cheap (x:=buyer89 n) low (g89_2_ticket n)
      (by unfold buyer89 g89_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g89_2 ⟨9249007269501198108797,79766443076872509863361⟩ ⟨249723196276532348931970,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b89 ⟨9249007269501198108797,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b89) ⟨3083002423167066036272,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b89 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer90 (n : ℕ) : ℕ := 210922749135954246034+1196698744784701882368*n
private def b90 : Form := ⟨210922749135954246034,1196698744784701882368⟩
private def g90_0 : Form := ⟨59648152067248444088003370802,338421858239640832650548084736⟩
private theorem g90_0_ticket (n : ℕ) : Ticket (value g90_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_1 : Form := ⟨62839205470023052207945508146,356526731314189519170947776512⟩
private theorem g90_1_ticket (n : ℕ) : Ticket (value g90_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_2 : Form := ⟨663505597793947078525563442,3764488749034090683017723904⟩
private theorem g90_2_ticket (n : ℕ) : Ticket (value g90_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_3 : Form := ⟨131062834132137694523568178,743602715858585813929426944⟩
private theorem g90_3_ticket (n : ℕ) : Ticket (value g90_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_4 : Form := ⟨56619144345083484035918057266,321236373250909071617512439808⟩
private theorem g90_4_ticket (n : ℕ) : Ticket (value g90_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g90_5 : Form := ⟨125678410940046104414229664306,713053462628379038341895553024⟩
private theorem g90_5_ticket (n : ℕ) : Ticket (value g90_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g90_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1443:13. -/
theorem pay90 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer90 n)) : Q P (buyer90 n) := by
  apply transfer inv low (by constructor <;> unfold buyer90 <;> omega) (by unfold buyer90; omega)
  intro budget
  have paid0 : Q P (value g90_0 n) :=
    cheap (x:=buyer90 n) low (g90_0_ticket n)
      (by unfold buyer90 g90_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g90_0 ⟨173569653066720972554,984770902183611232881⟩ ⟨4686380632801466258944,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g90_1 n) :=
    cheap (x:=buyer90 n) low (g90_1_ticket n)
      (by unfold buyer90 g90_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g90_1 ⟨4686380632801466258948,26588814358957503287787⟩ ⟨173569653066720972554,984770902183611232881⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g90_2 n) :=
    cheap (x:=buyer90 n) low (g90_2_ticket n)
      (by unfold buyer90 g90_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g90_2 ⟨126532277085639588985712,717897987691852588770249⟩ ⟨4686380632801466258948,26588814358957503287787⟩
    71 71 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g90_3 n) :=
    cheap (x:=buyer90 n) low (g90_3_ticket n)
      (by unfold buyer90 g90_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g90_3 ⟨57856551022240324184,328256967394537077627⟩ ⟨126532277085639588985712,717897987691852588770249⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g90_4 n) :=
    cheap (x:=buyer90 n) low (g90_4_ticket n)
      (by unfold buyer90 g90_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g90_4 ⟨1138790493770756300906327,6461081889226673298932241⟩ ⟨57856551022240324184,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g90_5 n) :=
    cheap (x:=buyer90 n) low (g90_5_ticket n)
      (by unfold buyer90 g90_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g90_5 ⟨42177425695213196330480,239299329230617529590083⟩ ⟨1138790493770756300906327,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b90 ⟨42177425695213196330480,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b90) ⟨4686380632801466258944,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b90 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer91 (n : ℕ) : ℕ := 220271958079584729490+1196698744784701882368*n
private def b91 : Form := ⟨220271958079584729490,1196698744784701882368⟩
private def g91_0 : Form := ⟨216291919565089021153284658,1175075896665419557814403072⟩
private theorem g91_0_ticket (n : ℕ) : Ticket (value g91_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g91_1 : Form := ⟨55370731408662789415292241970,300819429546347406800487186432⟩
private theorem g91_1_ticket (n : ℕ) : Ticket (value g91_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g91_2 : Form := ⟨70078581939088842854453420338,380724590519595936731866595328⟩
private theorem g91_2_ticket (n : ℕ) : Ticket (value g91_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g91_3 : Form := ⟨98436855837622736739294655282,534790096971284278756421664768⟩
private theorem g91_3_ticket (n : ℕ) : Ticket (value g91_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g91_4 : Form := ⟨3076151744925710523106986034,16712190530352633711138177024⟩
private theorem g91_4_ticket (n : ℕ) : Ticket (value g91_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g91_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1507:13. -/
theorem pay91 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer91 n)) : Q P (buyer91 n) := by
  apply transfer inv low (by constructor <;> unfold buyer91 <;> omega) (by unfold buyer91; omega)
  intro budget
  have paid0 : Q P (value g91_0 n) :=
    cheap (x:=buyer91 n) low (g91_0_ticket n)
      (by unfold buyer91 g91_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g91_0 ⟨4894105744980821753342,26588814358957503287787⟩ ⟨1631368581660273917794,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g91_1 n) :=
    cheap (x:=buyer91 n) low (g91_1_ticket n)
      (by unfold buyer91 g91_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g91_1 ⟨4894105744980821753342,26588814358957503287787⟩ ⟨20140352860003381702,109418989131512359209⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g91_2 n) :=
    cheap (x:=buyer91 n) low (g91_2_ticket n)
      (by unfold buyer91 g91_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g91_2 ⟨181263175740030435310,984770902183611232881⟩ ⟨20140352860003381702,109418989131512359209⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g91_3 n) :=
    cheap (x:=buyer91 n) low (g91_3_ticket n)
      (by unfold buyer91 g91_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g91_3 ⟨181263175740030435310,984770902183611232881⟩ ⟨543789527220091305929,2954312706550833698643⟩
    94 94 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g91_4 n) :=
    cheap (x:=buyer91 n) low (g91_4_ticket n)
      (by unfold buyer91 g91_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g91_4 ⟨543789527220091305929,2954312706550833698643⟩ ⟨14682317234942465260136,79766443076872509863361⟩
    89 89 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b91 ⟨14682317234942465260136,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b91) ⟨1631368581660273917794,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b91 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer92 (n : ℕ) : ℕ := 253870677720756779410+1196698744784701882368*n
private def b92 : Form := ⟨253870677720756779410,1196698744784701882368⟩
private def g92_0 : Form := ⟨249283552406037080027468338,1175075896665419557814403072⟩
private theorem g92_0_ticket (n : ℕ) : Ticket (value g92_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_1 : Form := ⟨63816589415945492487083264050,300819429546347406800487186432⟩
private theorem g92_1_ticket (n : ℕ) : Ticket (value g92_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_2 : Form := ⟨15954147353986373121773653810,75204857386586851700121796608⟩
private theorem g92_2_ticket (n : ℕ) : Ticket (value g92_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_3 : Form := ⟨143587326185877358096021230130,676843716479281665301096169472⟩
private theorem g92_3_ticket (n : ℕ) : Ticket (value g92_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_4 : Form := ⟨68147891139000386752659836722,321236373250909071617512439808⟩
private theorem g92_4_ticket (n : ℕ) : Ticket (value g92_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g92_5 : Form := ⟨151268952689648574784409997874,713053462628379038341895553024⟩
private theorem g92_5_ticket (n : ℕ) : Ticket (value g92_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g92_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:1737:13. -/
theorem pay92 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer92 n)) : Q P (buyer92 n) := by
  apply transfer inv low (by constructor <;> unfold buyer92 <;> omega) (by unfold buyer92; omega)
  intro budget
  have paid0 : Q P (value g92_0 n) :=
    cheap (x:=buyer92 n) low (g92_0_ticket n)
      (by unfold buyer92 g92_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g92_0 ⟨626735318541708951278,2954312706550833698643⟩ ⟨23212419205248479677,109418989131512359209⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g92_1 n) :=
    cheap (x:=buyer92 n) low (g92_1_ticket n)
      (by unfold buyer92 g92_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g92_1 ⟨626735318541708951278,2954312706550833698643⟩ ⟨859719229824017767,4052555153018976267⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g92_2 n) :=
    cheap (x:=buyer92 n) low (g92_2_ticket n)
      (by unfold buyer92 g92_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g92_2 ⟨626735318541708951272,2954312706550833698643⟩ ⟨859719229824017767,4052555153018976267⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g92_3 n) :=
    cheap (x:=buyer92 n) low (g92_3_ticket n)
      (by unfold buyer92 g92_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g92_3 ⟨1880205955625126853815,8862938119652501095929⟩ ⟨626735318541708951272,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g92_4 n) :=
    cheap (x:=buyer92 n) low (g92_4_ticket n)
      (by unfold buyer92 g92_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g92_4 ⟨1370670141650717476429525,6461081889226673298932241⟩ ⟨1880205955625126853815,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g92_5 n) :=
    cheap (x:=buyer92 n) low (g92_5_ticket n)
      (by unfold buyer92 g92_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g92_5 ⟨50765560801878425053562,239299329230617529590083⟩ ⟨1370670141650717476429525,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b92 ⟨50765560801878425053562,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b92) ⟨23212419205248479677,109418989131512359209⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b92 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer93 (n : ℕ) : ℕ := 366061185044322580882+1196698744784701882368*n
private def b93 : Form := ⟨366061185044322580882,1196698744784701882368⟩
private def g93_0 : Form := ⟨359446917718420163572568626,1175075896665419557814403072⟩
private theorem g93_0_ticket (n : ℕ) : Ticket (value g93_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_1 : Form := ⟨92018410935915561874628937778,300819429546347406800487186432⟩
private theorem g93_1_ticket (n : ℕ) : Ticket (value g93_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_2 : Form := ⟨23004602733978890468660072242,75204857386586851700121796608⟩
private theorem g93_2_ticket (n : ℕ) : Ticket (value g93_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_3 : Form := ⟨1819700020949502078089072434,5948821726868686511435415552⟩
private theorem g93_3_ticket (n : ℕ) : Ticket (value g93_3 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g93_3) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨16068529384661622206,52529986053649465344⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g93_4 : Form := ⟨276055232807746685624342994226,902458288639042220401461559296⟩
private theorem g93_4_ticket (n : ℕ) : Ticket (value g93_4 n) := by
  let r := Row314JointInterior.b41472_31204[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_4) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_5 : Form := ⟨55273388136341125621989394738,180695459953636352784850747392⟩
private theorem g93_5_ticket (n : ℕ) : Ticket (value g93_5 n) := by
  let r := Row314JointInterior.b41472_31204[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_5) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_6 : Form := ⟨98263801131273112216801627954,321236373250909071617512439808⟩
private theorem g93_6_ticket (n : ℕ) : Ticket (value g93_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g93_7 : Form := ⟨218117714811059109628962705970,713053462628379038341895553024⟩
private theorem g93_7_ticket (n : ℕ) : Ticket (value g93_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g93_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:2505:13. -/
theorem pay93 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer93 n)) : Q P (buyer93 n) := by
  apply transfer inv low (by constructor <;> unfold buyer93 <;> omega) (by unfold buyer93; omega)
  intro budget
  have paid0 : Q P (value g93_0 n) :=
    cheap (x:=buyer93 n) low (g93_0_ticket n)
      (by unfold buyer93 g93_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g93_0 ⟨301234044926949870176,984770902183611232881⟩ ⟨2711106404342548831583,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g93_1 n) :=
    cheap (x:=buyer93 n) low (g93_1_ticket n)
      (by unfold buyer93 g93_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g93_1 ⟨301234044926949870176,984770902183611232881⟩ ⟨1239646275419546792,4052555153018976267⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g93_2 n) :=
    cheap (x:=buyer93 n) low (g93_2_ticket n)
      (by unfold buyer93 g93_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g93_2 ⟨903702134780849610521,2954312706550833698643⟩ ⟨1239646275419546792,4052555153018976267⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g93_3 n) :=
    cheap (x:=buyer93 n) low (g93_3_ticket n)
      (by unfold buyer93 g93_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g93_3 ⟨903702134780849610521,2954312706550833698643⟩ ⟨100411348308983290058,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g93_4 n) :=
    cheap (x:=buyer93 n) low (g93_4_ticket n)
      (by unfold buyer93 g93_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g93_4 ⟨100411348308983290058,328256967394537077627⟩ ⟨24399957639082939484023,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g93_5 n) :=
    cheap (x:=buyer93 n) low (g93_5_ticket n)
      (by unfold buyer93 g93_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g93_5 ⟨2711106404342548831559,8862938119652501095929⟩ ⟨24399957639082939484023,79766443076872509863361⟩
    75 75 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g93_6 n) :=
    cheap (x:=buyer93 n) low (g93_6_ticket n)
      (by unfold buyer93 g93_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g93_6 ⟨17787569118891462883839806,58149737003040059690390169⟩ ⟨2711106404342548831559,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g93_7 n) :=
    cheap (x:=buyer93 n) low (g93_7_ticket n)
      (by unfold buyer93 g93_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g93_7 ⟨219599618751746455357894,717897987691852588770249⟩ ⟨17787569118891462883839806,58149737003040059690390169⟩
    96 96 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b93 ⟨219599618751746455357894,717897987691852588770249⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b93) ⟨2711106404342548831583,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b93 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer94 (n : ℕ) : ℕ := 444652972726716332434+1196698744784701882368*n
private def b94 : Form := ⟨444652972726716332434,1196698744784701882368⟩
private def g94_0 : Form := ⟨436618650189855188243485234,1175075896665419557814403072⟩
private theorem g94_0_ticket (n : ℕ) : Ticket (value g94_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_1 : Form := ⟨111774374448602928190383589426,300819429546347406800487186432⟩
private theorem g94_1_ticket (n : ℕ) : Ticket (value g94_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_2 : Form := ⟨29840155873912915521604231474,80309093312727267904378109952⟩
private theorem g94_2_ticket (n : ℕ) : Ticket (value g94_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_3 : Form := ⟨23577407110252180165218158386,63454098419932656121977765888⟩
private theorem g94_3_ticket (n : ℕ) : Ticket (value g94_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g94_4 : Form := ⟨6209687469366829343936235826,16712190530352633711138177024⟩
private theorem g94_4_ticket (n : ℕ) : Ticket (value g94_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g94_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3043:13. -/
theorem pay94 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer94 n)) : Q P (buyer94 n) := by
  apply transfer inv low (by constructor <;> unfold buyer94 <;> omega) (by unfold buyer94; omega)
  intro budget
  have paid0 : Q P (value g94_0 n) :=
    cheap (x:=buyer94 n) low (g94_0_ticket n)
      (by unfold buyer94 g94_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g94_0 ⟨121969239966485847158,328256967394537077627⟩ ⟨365907719899457541476,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g94_1 n) :=
    cheap (x:=buyer94 n) low (g94_1_ticket n)
      (by unfold buyer94 g94_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g94_1 ⟨121969239966485847158,328256967394537077627⟩ ⟨13552137774053983018,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g94_2 n) :=
    cheap (x:=buyer94 n) low (g94_2_ticket n)
      (by unfold buyer94 g94_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g94_2 ⟨266746727806704547734239,717897987691852588770249⟩ ⟨13552137774053983018,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g94_3 n) :=
    cheap (x:=buyer94 n) low (g94_3_ticket n)
      (by unfold buyer94 g94_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g94_3 ⟨3293169479095117873268,8862938119652501095929⟩ ⟨266746727806704547734239,717897987691852588770249⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g94_4 n) :=
    cheap (x:=buyer94 n) low (g94_4_ticket n)
      (by unfold buyer94 g94_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g94_4 ⟨29638525311856060859515,79766443076872509863361⟩ ⟨3293169479095117873268,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b94 ⟨29638525311856060859515,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b94) ⟨365907719899457541476,984770902183611232881⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b94 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer95 (n : ℕ) : ℕ := 472700599557607782802+1196698744784701882368*n
private def b95 : Form := ⟨472700599557607782802,1196698744784701882368⟩
private def g95_0 : Form := ⟨464159491517950959129760306,1175075896665419557814403072⟩
private theorem g95_0_ticket (n : ℕ) : Ticket (value g95_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g95_1 : Form := ⟨50129225083938703586131611442,126908196839865312243955531776⟩
private theorem g95_1_ticket (n : ℕ) : Ticket (value g95_1 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g95_1) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨442656985776854476099,1120639702477855260672⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g95_2 : Form := ⟨2349807425809626730597355314,5948821726868686511435415552⟩
private theorem g95_2_ticket (n : ℕ) : Ticket (value g95_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g95_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨20749546208290053566,52529986053649465344⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g95_3 : Form := ⟨126889600993719843452248903474,321236373250909071617512439808⟩
private theorem g95_3_ticket (n : ℕ) : Ticket (value g95_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g95_4 : Form := ⟨281658855890004019051519316530,713053462628379038341895553024⟩
private theorem g95_4_ticket (n : ℕ) : Ticket (value g95_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g95_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3235:13. -/
theorem pay95 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer95 n)) : Q P (buyer95 n) := by
  apply transfer inv low (by constructor <;> unfold buyer95 <;> omega) (by unfold buyer95; omega)
  intro budget
  have paid0 : Q P (value g95_0 n) :=
    cheap (x:=buyer95 n) low (g95_0_ticket n)
      (by unfold buyer95 g95_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g95_0 ⟨388988287919385929747,984770902183611232881⟩ ⟨3500894591274473367716,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g95_1 n) :=
    cheap (x:=buyer95 n) low (g95_1_ticket n)
      (by unfold buyer95 g95_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g95_1 ⟨3500894591274473367698,8862938119652501095929⟩ ⟨388988287919385929747,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g95_2 n) :=
    cheap (x:=buyer95 n) low (g95_2_ticket n)
      (by unfold buyer95 g95_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g95_2 ⟨1166964863758157789234,2954312706550833698643⟩ ⟨3500894591274473367698,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g95_3 n) :=
    cheap (x:=buyer95 n) low (g95_3_ticket n)
      (by unfold buyer95 g95_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g95_3 ⟨94524153964410780927695,239299329230617529590083⟩ ⟨1166964863758157789234,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g95_4 n) :=
    cheap (x:=buyer95 n) low (g95_4_ticket n)
      (by unfold buyer95 g95_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g95_4 ⟨31508051321470260309437,79766443076872509863361⟩ ⟨94524153964410780927695,239299329230617529590083⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b95 ⟨31508051321470260309437,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b95) ⟨3500894591274473367716,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b95 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths11
