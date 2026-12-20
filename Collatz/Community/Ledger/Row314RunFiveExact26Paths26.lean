import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths26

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


abbrev buyer208 (n : ℕ) : ℕ := 24359929450533493012882+38294359833110460235776*n
private def b208 : Form := ⟨24359929450533493012882,38294359833110460235776⟩
private def g208_0 : Form := ⟨2041154220596296461989881406770,3208740581827705672538529988608⟩
private theorem g208_0_ticket (n : ℕ) : Ticket (value g208_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_1 : Form := ⟨7356452366454511095217282180402,11564509437032726578230447833088⟩
private theorem g208_1_ticket (n : ℕ) : Ticket (value g208_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_2 : Form := ⟨10333343241768750838823640439090,16244249195502759967226308067328⟩
private theorem g208_2_ticket (n : ℕ) : Ticket (value g208_2 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_3 : Form := ⟨8164616882385185847959421505330,12834962327310822690154119954432⟩
private theorem g208_3_ticket (n : ℕ) : Ticket (value g208_3 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_3) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_4 : Form := ⟨340192370099382743664972400690,534790096971284278756421664768⟩
private theorem g208_4_ticket (n : ℕ) : Ticket (value g208_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:166755:18. -/
theorem pay208 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer208 n)) : Q P (buyer208 n) := by
  apply transfer inv low (by constructor <;> unfold buyer208 <;> omega) (by unfold buyer208; omega)
  intro budget
  have paid0 : Q P (value g208_0 n) :=
    cheap (x:=buyer208 n) low (g208_0_ticket n)
      (by unfold buyer208 g208_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g208_0 ⟨1879306754833599681899,2954312706550833698643⟩ ⟨152223847141521574233764,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g208_1 n) :=
    cheap (x:=buyer208 n) low (g208_1_ticket n)
      (by unfold buyer208 g208_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g208_1 ⟨5637920264500799045695,8862938119652501095929⟩ ⟨1879306754833599681899,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g208_2 n) :=
    cheap (x:=buyer208 n) low (g208_2_ticket n)
      (by unfold buyer208 g208_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g208_2 ⟨1370014624273694168103814,2153693963075557766310747⟩ ⟨5637920264500799045695,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g208_3 n) :=
    cheap (x:=buyer208 n) low (g208_3_ticket n)
      (by unfold buyer208 g208_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g208_3 ⟨1370014624273694168103814,2153693963075557766310747⟩ ⟨152223847141521574233758,239299329230617529590083⟩
    97 97 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g208_4 n) :=
    cheap (x:=buyer208 n) low (g208_4_ticket n)
      (by unfold buyer208 g208_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g208_4 ⟨152223847141521574233758,239299329230617529590083⟩ ⟨1370014624273694168103851,2153693963075557766310747⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b208 ⟨1370014624273694168103851,2153693963075557766310747⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b208) ⟨152223847141521574233764,239299329230617529590083⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b208 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer209 (n : ℕ) : ℕ := 25706215538416282630546+38294359833110460235776*n
private def b209 : Form := ⟨25706215538416282630546,38294359833110460235776⟩
private def g209_0 : Form := ⟨25241736406361446166481900082,37602428693293425850060898304⟩
private theorem g209_0_ticket (n : ℕ) : Ticket (value g209_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g209_1 : Form := ⟨47919858958951807956685147954,71385860722424238137224986624⟩
private theorem g209_1_ticket (n : ℕ) : Ticket (value g209_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g209_2 : Form := ⟨8615846026704706958160152284978,12834962327310822690154119954432⟩
private theorem g209_2_ticket (n : ℕ) : Ticket (value g209_2 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_2) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g209_3 : Form := ⟨358993584446029456590002849842,534790096971284278756421664768⟩
private theorem g209_3_ticket (n : ℕ) : Ticket (value g209_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:175971:18. -/
theorem pay209 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer209 n)) : Q P (buyer209 n) := by
  apply transfer inv low (by constructor <;> unfold buyer209 <;> omega) (by unfold buyer209; omega)
  intro budget
  have paid0 : Q P (value g209_0 n) :=
    cheap (x:=buyer209 n) low (g209_0_ticket n)
      (by unfold buyer209 g209_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g209_0 ⟨17848523798309496862048,26588814358957503287787⟩ ⟨1445730427663069245825725,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g209_1 n) :=
    cheap (x:=buyer209 n) low (g209_1_ticket n)
      (by unfold buyer209 g209_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g209_1 ⟨17848523798309496862046,26588814358957503287787⟩ ⟨17848523798309496862048,26588814358957503287787⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g209_2 n) :=
    cheap (x:=buyer209 n) low (g209_2_ticket n)
      (by unfold buyer209 g209_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g209_2 ⟨160636714184785471758409,239299329230617529590083⟩ ⟨17848523798309496862046,26588814358957503287787⟩
    97 97 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g209_3 n) :=
    cheap (x:=buyer209 n) low (g209_3_ticket n)
      (by unfold buyer209 g209_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g209_3 ⟨160636714184785471758409,239299329230617529590083⟩ ⟨4337191282989207737477141,6461081889226673298932241⟩
    94 94 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b209 ⟨4337191282989207737477141,6461081889226673298932241⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b209) ⟨1445730427663069245825725,2153693963075557766310747⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b209 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer210 (n : ℕ) : ℕ := 27412446170628845861266+38294359833110460235776*n
private def b210 : Form := ⟨27412446170628845861266,38294359833110460235776⟩
private def g210_0 : Form := ⟨26917137587153938895396966962,37602428693293425850060898304⟩
private theorem g210_0_ticket (n : ℕ) : Ticket (value g210_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g210_1 : Form := ⟨6890787222311408357221674911794,9626221745483117017615589965824⟩
private theorem g210_1_ticket (n : ℕ) : Ticket (value g210_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g210_2 : Form := ⟨17442305156475752404218129715762,24366373793254139950839462100992⟩
private theorem g210_2_ticket (n : ℕ) : Ticket (value g210_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g210_3 : Form := ⟨7358472487888208045529296523058,10279563944029090291760398073856⟩
private theorem g210_3_ticket (n : ℕ) : Ticket (value g210_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g210_4 : Form := ⟨16333717860293708698599738348082,22817710804108129226940657696768⟩
private theorem g210_4_ticket (n : ℕ) : Ticket (value g210_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:187651:18. -/
theorem pay210 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer210 n)) : Q P (buyer210 n) := by
  apply transfer inv low (by constructor <;> unfold buyer210 <;> omega) (by unfold buyer210; omega)
  intro budget
  have paid0 : Q P (value g210_0 n) :=
    cheap (x:=buyer210 n) low (g210_0_ticket n)
      (by unfold buyer210 g210_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g210_0 ⟨19033206078707383666252,26588814358957503287787⟩ ⟨6344402026235794555418,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g210_1 n) :=
    cheap (x:=buyer210 n) low (g210_1_ticket n)
      (by unfold buyer210 g210_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g210_1 ⟨19033206078707383666252,26588814358957503287787⟩ ⟨6344402026235794555420,8862938119652501095929⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g210_2 n) :=
    cheap (x:=buyer210 n) low (g210_2_ticket n)
      (by unfold buyer210 g210_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g210_2 ⟨6344402026235794555420,8862938119652501095929⟩ ⟨57099618236122150998746,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g210_3 n) :=
    cheap (x:=buyer210 n) low (g210_3_ticket n)
      (by unfold buyer210 g210_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g210_3 ⟨41625621694133048078084543,58149737003040059690390169⟩ ⟨57099618236122150998746,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g210_4 n) :=
    cheap (x:=buyer210 n) low (g210_4_ticket n)
      (by unfold buyer210 g210_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g210_4 ⟨13875207231377682692696405,19383245667680019896796723⟩ ⟨41625621694133048078084543,58149737003040059690390169⟩
    101 101 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b210 ⟨13875207231377682692696405,19383245667680019896796723⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b210) ⟨6344402026235794555418,8862938119652501095929⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b210 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer211 (n : ℕ) : ℕ := 29745073802064651483538+38294359833110460235776*n
private def b211 : Form := ⟨29745073802064651483538,38294359833110460235776⟩
private def g211_0 : Form := ⟨1401965642765147384357064502066,1804916577278084440802923118592⟩
private theorem g211_0_ticket (n : ℕ) : Ticket (value g211_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_1 : Form := ⟨16823587713181768612284973486642,21658998927337013289635077423104⟩
private theorem g211_1_ticket (n : ℕ) : Ticket (value g211_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_2 : Form := ⟨7984632449810878462471244599090,10279563944029090291760398073856⟩
private theorem g211_2_ticket (n : ℕ) : Ticket (value g211_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_3 : Form := ⟨17723615039401369402242730070578,22817710804108129226940657696768⟩
private theorem g211_3_ticket (n : ℕ) : Ticket (value g211_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:203619:18. -/
theorem pay211 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer211 n)) : Q P (buyer211 n) := by
  apply transfer inv low (by constructor <;> unfold buyer211 <;> omega) (by unfold buyer211; omega)
  intro budget
  have paid0 : Q P (value g211_0 n) :=
    cheap (x:=buyer211 n) low (g211_0_ticket n)
      (by unfold buyer211 g211_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g211_0 ⟨61958438438192388110783,79766443076872509863361⟩ ⟨557625945943731492997109,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g211_1 n) :=
    cheap (x:=buyer211 n) low (g211_1_ticket n)
      (by unfold buyer211 g211_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g211_1 ⟨61958438438192388110785,79766443076872509863361⟩ ⟨61958438438192388110783,79766443076872509863361⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g211_2 n) :=
    cheap (x:=buyer211 n) low (g211_2_ticket n)
      (by unfold buyer211 g211_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g211_2 ⟨135503104864326752798281226,174449211009120179071170507⟩ ⟨61958438438192388110785,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g211_3 n) :=
    cheap (x:=buyer211 n) low (g211_3_ticket n)
      (by unfold buyer211 g211_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g211_3 ⟨45167701621442250932765090,58149737003040059690390169⟩ ⟨135503104864326752798281226,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b211 ⟨45167701621442250932765090,58149737003040059690390169⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b211) ⟨557625945943731492997109,717897987691852588770249⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b211 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer212 (n : ℕ) : ℕ := 31091359889947441101202+38294359833110460235776*n
private def b212 : Form := ⟨31091359889947441101202,38294359833110460235776⟩
private def g212_0 : Form := ⟨30529577941355834176646713906,37602428693293425850060898304⟩
private theorem g212_0_ticket (n : ℕ) : Ticket (value g212_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_1 : Form := ⟨7815571952987093549221610129458,9626221745483117017615589965824⟩
private theorem g212_1_ticket (n : ℕ) : Ticket (value g212_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_2 : Form := ⟨2086505842429537792010287391026,2569890986007272572940099518464⟩
private theorem g212_2_ticket (n : ℕ) : Ticket (value g212_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_3 : Form := ⟨1648597208833215045538992506674,2030531149437844995903288508416⟩
private theorem g212_3_ticket (n : ℕ) : Ticket (value g212_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_4 : Form := ⟨13894350138643721865283416920626,17113283103081096920205493272576⟩
private theorem g212_4_ticket (n : ℕ) : Ticket (value g212_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_5 : Form := ⟨8346023369718151168040946093874,10279563944029090291760398073856⟩
private theorem g212_5_ticket (n : ℕ) : Ticket (value g212_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_6 : Form := ⟨18525800184858295820377362567730,22817710804108129226940657696768⟩
private theorem g212_6_ticket (n : ℕ) : Ticket (value g212_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:212835:18. -/
theorem pay212 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer212 n)) : Q P (buyer212 n) := by
  apply transfer inv low (by constructor <;> unfold buyer212 <;> omega) (by unfold buyer212; omega)
  intro budget
  have paid0 : Q P (value g212_0 n) :=
    cheap (x:=buyer212 n) low (g212_0_ticket n)
      (by unfold buyer212 g212_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g212_0 ⟨2398619535281988417988,2954312706550833698643⟩ ⟨21587575817537895761891,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g212_1 n) :=
    cheap (x:=buyer212 n) low (g212_1_ticket n)
      (by unfold buyer212 g212_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g212_1 ⟨2398619535281988417988,2954312706550833698643⟩ ⟨266513281697998713110,328256967394537077627⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g212_2 n) :=
    cheap (x:=buyer212 n) low (g212_2_ticket n)
      (by unfold buyer212 g212_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g212_2 ⟨15737342770985126010417283,19383245667680019896796723⟩ ⟨266513281697998713110,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g212_3 n) :=
    cheap (x:=buyer212 n) low (g212_3_ticket n)
      (by unfold buyer212 g212_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g212_3 ⟨2398619535281988417989,2954312706550833698643⟩ ⟨15737342770985126010417283,19383245667680019896796723⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g212_4 n) :=
    cheap (x:=buyer212 n) low (g212_4_ticket n)
      (by unfold buyer212 g212_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g212_4 ⟨2398619535281988417989,2954312706550833698643⟩ ⟨64762727452613687285669,79766443076872509863361⟩
    99 99 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g212_5 n) :=
    cheap (x:=buyer212 n) low (g212_5_ticket n)
      (by unfold buyer212 g212_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g212_5 ⟨47212028312955378031250689,58149737003040059690390169⟩ ⟨64762727452613687285669,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g212_6 n) :=
    cheap (x:=buyer212 n) low (g212_6_ticket n)
      (by unfold buyer212 g212_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g212_6 ⟨194288182357841061857018,239299329230617529590083⟩ ⟨47212028312955378031250689,58149737003040059690390169⟩
    101 101 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b212 ⟨194288182357841061857018,239299329230617529590083⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b212) ⟨21587575817537895761891,26588814358957503287787⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b212 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer213 (n : ℕ) : ℕ := 32437645977830230718866+38294359833110460235776*n
private def b213 : Form := ⟨32437645977830230718866,38294359833110460235776⟩
private def g213_0 : Form := ⟨102040011206547936018854425138,120463639969090901856567164928⟩
private theorem g213_0_ticket (n : ℕ) : Ticket (value g213_0 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_0) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g213_1 : Form := ⟨20156051596355147855576182834,23795286907474746045741662208⟩
private theorem g213_1_ticket (n : ℕ) : Ticket (value g213_1 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_1) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g213_2 : Form := ⟨2717997937075578127290332910130,3208740581827705672538529988608⟩
private theorem g213_2_ticket (n : ℕ) : Ticket (value g213_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g213_3 : Form := ⟨8707414289625423873610647588658,10279563944029090291760398073856⟩
private theorem g213_3_ticket (n : ℕ) : Ticket (value g213_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g213_4 : Form := ⟨19327985330315222238511995064882,22817710804108129226940657696768⟩
private theorem g213_4_ticket (n : ℕ) : Ticket (value g213_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:222051:18. -/
theorem pay213 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer213 n)) : Q P (buyer213 n) := by
  apply transfer inv low (by constructor <;> unfold buyer213 <;> omega) (by unfold buyer213; omega)
  intro budget
  have paid0 : Q P (value g213_0 n) :=
    cheap (x:=buyer213 n) low (g213_0_ticket n)
      (by unfold buyer213 g213_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g213_0 ⟨202701049401104959381610,239299329230617529590083⟩ ⟨22522338822344995486853,26588814358957503287787⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g213_1 n) :=
    cheap (x:=buyer213 n) low (g213_1_ticket n)
      (by unfold buyer213 g213_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g213_1 ⟨834160697123888721737,984770902183611232881⟩ ⟨202701049401104959381610,239299329230617529590083⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g213_2 n) :=
    cheap (x:=buyer213 n) low (g213_2_ticket n)
      (by unfold buyer213 g213_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g213_2 ⟨7507446274114998495617,8862938119652501095929⟩ ⟨834160697123888721737,984770902183611232881⟩
    95 95 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g213_3 n) :=
    cheap (x:=buyer213 n) low (g213_3_ticket n)
      (by unfold buyer213 g213_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g213_3 ⟨5472928333829833903304552,6461081889226673298932241⟩ ⟨7507446274114998495617,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g213_4 n) :=
    cheap (x:=buyer213 n) low (g213_4_ticket n)
      (by unfold buyer213 g213_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g213_4 ⟨1824309444609944634435025,2153693963075557766310747⟩ ⟨5472928333829833903304552,6461081889226673298932241⟩
    101 101 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b213 ⟨1824309444609944634435025,2153693963075557766310747⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b213) ⟨22522338822344995486853,26588814358957503287787⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b213 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer214 (n : ℕ) : ℕ := 32736820664026406189458+38294359833110460235776*n
private def b214 : Form := ⟨32736820664026406189458,38294359833110460235776⟩
private def g214_0 : Form := ⟨2743066222871107077857684841778,3208740581827705672538529988608⟩
private theorem g214_0_ticket (n : ℕ) : Ticket (value g214_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_1 : Form := ⟨9886188805805420034205192643890,11564509437032726578230447833088⟩
private theorem g214_1_ticket (n : ℕ) : Ticket (value g214_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_2 : Form := ⟨13886772753284979581654395328818,16244249195502759967226308067328⟩
private theorem g214_2_ticket (n : ℕ) : Ticket (value g214_2 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_2) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_3 : Form := ⟨10972264891484428311430635245362,12834962327310822690154119954432⟩
private theorem g214_3_ticket (n : ℕ) : Ticket (value g214_3 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_3) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_4 : Form := ⟨457177703811851179642939639858,534790096971284278756421664768⟩
private theorem g214_4_ticket (n : ℕ) : Ticket (value g214_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:224099:18. -/
theorem pay214 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer214 n)) : Q P (buyer214 n) := by
  apply transfer inv low (by constructor <;> unfold buyer214 <;> omega) (by unfold buyer214; omega)
  intro budget
  have paid0 : Q P (value g214_0 n) :=
    cheap (x:=buyer214 n) low (g214_0_ticket n)
      (by unfold buyer214 g214_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g214_0 ⟨2525562659391594553477,2954312706550833698643⟩ ⟨68190191803573052943865,79766443076872509863361⟩
    95 95 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g214_1 n) :=
    cheap (x:=buyer214 n) low (g214_1_ticket n)
      (by unfold buyer214 g214_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g214_1 ⟨22730063934524350981288,26588814358957503287787⟩ ⟨2525562659391594553477,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g214_2 n) :=
    cheap (x:=buyer214 n) low (g214_2_ticket n)
      (by unfold buyer214 g214_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g214_2 ⟨1841135178696472429484291,2153693963075557766310747⟩ ⟨22730063934524350981288,26588814358957503287787⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g214_3 n) :=
    cheap (x:=buyer214 n) low (g214_3_ticket n)
      (by unfold buyer214 g214_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g214_3 ⟨1841135178696472429484291,2153693963075557766310747⟩ ⟨68190191803573052943863,79766443076872509863361⟩
    97 97 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g214_4 n) :=
    cheap (x:=buyer214 n) low (g214_4_ticket n)
      (by unfold buyer214 g214_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g214_4 ⟨68190191803573052943863,79766443076872509863361⟩ ⟨16570216608268251865358942,19383245667680019896796723⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b214 ⟨16570216608268251865358942,19383245667680019896796723⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b214) ⟨68190191803573052943865,79766443076872509863361⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b214 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer215 (n : ℕ) : ℕ := 36986036128906460920210+38294359833110460235776*n
private def b215 : Form := ⟨36986036128906460920210,38294359833110460235776⟩
private def g215_0 : Form := ⟨11019072780660370502668282062130,11408855402054064613470328848384⟩
private theorem g215_0_ticket (n : ℕ) : Ticket (value g215_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_1 : Form := ⟨24792913756485833631003531463474,25669924654621645380308239908864⟩
private theorem g215_1_ticket (n : ℕ) : Ticket (value g215_1 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_2 : Form := ⟨183858582849916307749433413426,190362295259797968365933297664⟩
private theorem g215_2_ticket (n : ℕ) : Ticket (value g215_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g215_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨1623529706618664951230,1680959553716782891008⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g215_3 : Form := ⟨9928363473895480618469396041522,10279563944029090291760398073856⟩
private theorem g215_3_ticket (n : ℕ) : Ticket (value g215_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_4 : Form := ⟨22038145561320741005334902772274,22817710804108129226940657696768⟩
private theorem g215_4_ticket (n : ℕ) : Ticket (value g215_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:253187:18. -/
theorem pay215 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer215 n)) : Q P (buyer215 n) := by
  apply transfer inv low (by constructor <;> unfold buyer215 <;> omega) (by unfold buyer215; omega)
  intro budget
  have paid0 : Q P (value g215_0 n) :=
    cheap (x:=buyer215 n) low (g215_0_ticket n)
      (by unfold buyer215 g215_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g215_0 ⟨25680409668446759488199,26588814358957503287787⟩ ⟨951126284016546647711,984770902183611232881⟩
    100 100 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g215_1 n) :=
    cheap (x:=buyer215 n) low (g215_1_ticket n)
      (by unfold buyer215 g215_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g215_1 ⟨25680409668446759488199,26588814358957503287787⟩ ⟨77041229005340278464590,79766443076872509863361⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g215_2 n) :=
    cheap (x:=buyer215 n) low (g215_2_ticket n)
      (by unfold buyer215 g215_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g215_2 ⟨77041229005340278464586,79766443076872509863361⟩ ⟨77041229005340278464590,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g215_3 n) :=
    cheap (x:=buyer215 n) low (g215_3_ticket n)
      (by unfold buyer215 g215_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g215_3 ⟨168489167834679189002046256,174449211009120179071170507⟩ ⟨77041229005340278464586,79766443076872509863361⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g215_4 n) :=
    cheap (x:=buyer215 n) low (g215_4_ticket n)
      (by unfold buyer215 g215_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g215_4 ⟨56163055944893063000686757,58149737003040059690390169⟩ ⟨168489167834679189002046256,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b215 ⟨56163055944893063000686757,58149737003040059690390169⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b215) ⟨951126284016546647711,984770902183611232881⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b215 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths26
