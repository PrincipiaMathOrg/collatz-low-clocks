import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths31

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


abbrev buyer248 (n : ℕ) : ℕ := 443802839497571502782866+1225419514659534727544832*n
private def b248 : Form := ⟨443802839497571502782866,1225419514659534727544832⟩
private def g248_0 : Form := ⟨7844109800469163275201113002546,21658998927337013289635077423104⟩
private theorem g248_0_ticket (n : ℕ) : Ticket (value g248_0 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_0) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_1 : Form := ⟨141193976408444938953621045606706,389861980692066239213431393615872⟩
private theorem g248_1_ticket (n : ℕ) : Ticket (value g248_1 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_1) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_2 : Form := ⟨3486271022430739233422741867314,9626221745483117017615589965824⟩
private theorem g248_2_ticket (n : ℕ) : Ticket (value g248_2 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_3 : Form := ⟨6972542044861478466846119781682,19252443490966234035231179931648⟩
private theorem g248_3_ticket (n : ℕ) : Ticket (value g248_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_4 : Form := ⟨94129317605629959302424143743282,259907987128044159475620929077248⟩
private theorem g248_4_ticket (n : ℕ) : Ticket (value g248_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_5 : Form := ⟨119132417594625417242130548772658,328946046208930889336332738363392⟩
private theorem g248_5_ticket (n : ℕ) : Ticket (value g248_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g248_6 : Form := ⟨264440113108820516668538591416882,730166745731460135262101046296576⟩
private theorem g248_6_ticket (n : ℕ) : Ticket (value g248_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g248_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3038051:23. -/
theorem pay248 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer248 n)) : Q P (buyer248 n) := by
  apply transfer inv low (by constructor <;> unfold buyer248 <;> omega) (by unfold buyer248; omega)
  intro budget
  have paid0 : Q P (value g248_0 n) :=
    cheap (x:=buyer248 n) low (g248_0_ticket n)
      (by unfold buyer248 g248_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g248_0 ⟨2339971295023655890052471,6461081889226673298932241⟩ ⟨118882858051295833463,328256967394537077627⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g248_1 n) :=
    cheap (x:=buyer248 n) low (g248_1_ticket n)
      (by unfold buyer248 g248_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g248_1 ⟨779990431674551963350736,2153693963075557766310747⟩ ⟨118882858051295833463,328256967394537077627⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g248_2 n) :=
    cheap (x:=buyer248 n) low (g248_2_ticket n)
      (by unfold buyer248 g248_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g248_2 ⟨3209837167384987503503,8862938119652501095929⟩ ⟨779990431674551963350736,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g248_3 n) :=
    cheap (x:=buyer248 n) low (g248_3_ticket n)
      (by unfold buyer248 g248_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g248_3 ⟨86665603519394662594535,239299329230617529590083⟩ ⟨3209837167384987503503,8862938119652501095929⟩
    96 96 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g248_4 n) :=
    cheap (x:=buyer248 n) low (g248_4_ticket n)
      (by unfold buyer248 g248_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g248_4 ⟨7019913885070967670157355,19383245667680019896796723⟩ ⟨86665603519394662594535,239299329230617529590083⟩
    95 95 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g248_5 n) :=
    cheap (x:=buyer248 n) low (g248_5_ticket n)
      (by unfold buyer248 g248_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g248_5 ⟨21059741655212903010472004,58149737003040059690390169⟩ ⟨7019913885070967670157355,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g248_6 n) :=
    cheap (x:=buyer248 n) low (g248_6_ticket n)
      (by unfold buyer248 g248_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g248_6 ⟨21059741655212903010472150,58149737003040059690390169⟩ ⟨21059741655212903010472004,58149737003040059690390169⟩
    106 106 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b248 ⟨21059741655212903010472150,58149737003040059690390169⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b248) ⟨2339971295023655890052471,6461081889226673298932241⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b248 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer249 (n : ℕ) : ℕ := 520391559163792423254418+1225419514659534727544832*n
private def b249 : Form := ⟨520391559163792423254418,1225419514659534727544832⟩
private def g249_0 : Form := ⟨510988735190429255878010769970,1203277718185389627201948745728⟩
private theorem g249_0_ticket (n : ℕ) : Ticket (value g249_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g249_1 : Form := ⟨196219674313124834257156191326770,462058643783189616845548318359552⟩
private theorem g249_1_ticket (n : ℕ) : Ticket (value g249_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g249_2 : Form := ⟨110373566801132719269650451810610,259907987128044159475620929077248⟩
private theorem g249_2_ticket (n : ℕ) : Ticket (value g249_2 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_2) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g249_3 : Form := ⟨139691545482683597825651344920370,328946046208930889336332738363392⟩
private theorem g249_3_ticket (n : ℕ) : Ticket (value g249_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g249_4 : Form := ⟨310075534717036775122419906810418,730166745731460135262101046296576⟩
private theorem g249_4_ticket (n : ℕ) : Ticket (value g249_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g249_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3562339:23. -/
theorem pay249 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer249 n)) : Q P (buyer249 n) := by
  apply transfer inv low (by constructor <;> unfold buyer249 <;> omega) (by unfold buyer249; omega)
  intro budget
  have paid0 : Q P (value g249_0 n) :=
    cheap (x:=buyer249 n) low (g249_0_ticket n)
      (by unfold buyer249 g249_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g249_0 ⟨914596304366774323745270,2153693963075557766310747⟩ ⟨33873937198769419397972,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g249_1 n) :=
    cheap (x:=buyer249 n) low (g249_1_ticket n)
      (by unfold buyer249 g249_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g249_1 ⟨914596304366774323745237,2153693963075557766310747⟩ ⟨914596304366774323745270,2153693963075557766310747⟩
    99 99 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g249_2 n) :=
    cheap (x:=buyer249 n) low (g249_2_ticket n)
      (by unfold buyer249 g249_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g249_2 ⟨914596304366774323745239,2153693963075557766310747⟩ ⟨914596304366774323745237,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g249_3 n) :=
    cheap (x:=buyer249 n) low (g249_3_ticket n)
      (by unfold buyer249 g249_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g249_3 ⟨222246901961126160670092503,523347633027360537213511521⟩ ⟨914596304366774323745239,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g249_4 n) :=
    cheap (x:=buyer249 n) low (g249_4_ticket n)
      (by unfold buyer249 g249_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g249_4 ⟨24694100217902906741121536,58149737003040059690390169⟩ ⟨222246901961126160670092503,523347633027360537213511521⟩
    106 106 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b249 ⟨24694100217902906741121536,58149737003040059690390169⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b249) ⟨33873937198769419397972,79766443076872509863361⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b249 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer250 (n : ℕ) : ℕ := 750157718162455184669074+1225419514659534727544832*n
private def b250 : Form := ⟨750157718162455184669074,1225419514659534727544832⟩
private def g250_0 : Form := ⟨141427835011236443707848803770162,231029321891594808422774159179776⟩
private theorem g250_0_ticket (n : ℕ) : Ticket (value g250_0 n) := by
  let r := Row314JointInterior.b41472_3762[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_0) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_1 : Form := ⟨424283505033709331123546411303986,693087965674784425268322477539328⟩
private theorem g250_1_ticket (n : ℕ) : Ticket (value g250_1 n) := by
  let r := Row314JointInterior.b41472_3762[7]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_1) (r:=r) .b41472_3762Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g250_2 : Form := ⟨10476135926758255089470276765746,17113283103081096920205493272576⟩
private theorem g250_2_ticket (n : ℕ) : Ticket (value g250_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g250_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5135203:23. -/
theorem pay250 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer250 n)) : Q P (buyer250 n) := by
  apply transfer inv low (by constructor <;> unfold buyer250 <;> omega) (by unfold buyer250; omega)
  intro budget
  have paid0 : Q P (value g250_0 n) :=
    cheap (x:=buyer250 n) low (g250_0_ticket n)
      (by unfold buyer250 g250_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g250_0 ⟨439471307481147134976170,717897987691852588770249⟩ ⟨106791527717918753799208999,174449211009120179071170507⟩
    98 98 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g250_1 n) :=
    cheap (x:=buyer250 n) low (g250_1_ticket n)
      (by unfold buyer250 g250_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g250_1 ⟨106791527717918753799208999,174449211009120179071170507⟩ ⟨11865725301990972644356556,19383245667680019896796723⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g250_2 n) :=
    cheap (x:=buyer250 n) low (g250_2_ticket n)
      (by unfold buyer250 g250_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g250_2 ⟨11865725301990972644356556,19383245667680019896796723⟩ ⟨106791527717918753799209077,174449211009120179071170507⟩
    99 99 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b250 ⟨106791527717918753799209077,174449211009120179071170507⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b250) ⟨439471307481147134976170,717897987691852588770249⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b250 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer251 (n : ℕ) : ℕ := 903335157494897025612178+1225419514659534727544832*n
private def b251 : Form := ⟨903335157494897025612178,1225419514659534727544832⟩
private def g251_0 : Form := ⟨887013022123363514378619753010,1203277718185389627201948745728⟩
private theorem g251_0_ticket (n : ℕ) : Ticket (value g251_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g251_1 : Form := ⟨95797406389323259552890989875762,129953993564022079737810464538624⟩
private theorem g251_1_ticket (n : ℕ) : Ticket (value g251_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g251_2 : Form := ⟨19181115213633725156448907184434,26020146233323634801018507624448⟩
private theorem g251_2_ticket (n : ℕ) : Ticket (value g251_2 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_2) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g251_3 : Form := ⟨538252642758118067391826483778098,730166745731460135262101046296576⟩
private theorem g251_3_ticket (n : ℕ) : Ticket (value g251_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g251_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:6183779:23. -/
theorem pay251 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer251 n)) : Q P (buyer251 n) := by
  apply transfer inv low (by constructor <;> unfold buyer251 <;> omega) (by unfold buyer251; omega)
  intro budget
  have paid0 : Q P (value g251_0 n) :=
    cheap (x:=buyer251 n) low (g251_0_ticket n)
      (by unfold buyer251 g251_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g251_0 ⟨176402851980876236190820,239299329230617529590083⟩ ⟨176402851980876236190817,239299329230617529590083⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g251_1 n) :=
    cheap (x:=buyer251 n) low (g251_1_ticket n)
      (by unfold buyer251 g251_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g251_1 ⟨725937662472741712720,984770902183611232881⟩ ⟨176402851980876236190820,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g251_2 n) :=
    cheap (x:=buyer251 n) low (g251_2_ticket n)
      (by unfold buyer251 g251_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g251_2 ⟨725937662472741712720,984770902183611232881⟩ ⟨42865893031352925394368317,58149737003040059690390169⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g251_3 n) :=
    cheap (x:=buyer251 n) low (g251_3_ticket n)
      (by unfold buyer251 g251_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g251_3 ⟨385793037282176328549316171,523347633027360537213511521⟩ ⟨42865893031352925394368317,58149737003040059690390169⟩
    106 106 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b251 ⟨385793037282176328549316171,523347633027360537213511521⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b251) ⟨176402851980876236190817,239299329230617529590083⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b251 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer252 (n : ℕ) : ℕ := 1133101316493559787026834+1225419514659534727544832*n
private def b252 : Form := ⟨1133101316493559787026834,1225419514659534727544832⟩
private def g252_0 : Form := ⟨320436747153539732009948660932402,346543982837392212634161238769664⟩
private theorem g252_0_ticket (n : ℕ) : Ticket (value g252_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_1 : Form := ⟨94944221378826587262207007483186,102679698618486581521232959635456⟩
private theorem g252_1_ticket (n : ℕ) : Ticket (value g252_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_2 : Form := ⟨342185139660542672805545717097778,370064301985047250503374330658816⟩
private theorem g252_2_ticket (n : ℕ) : Ticket (value g252_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_3 : Form := ⟨480655120730309598014922841200946,519815974256088318951241858154496⟩
private theorem g252_3_ticket (n : ℕ) : Ticket (value g252_3 n) := by
  let r := Row314JointInterior.b4608_1202[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_4 : Form := ⟨379776885515306349048827925810994,410718794473946326084931838541824⟩
private theorem g252_4_ticket (n : ℕ) : Ticket (value g252_4 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g252_5 : Form := ⟨15824036896471097877034493413426,17113283103081096920205493272576⟩
private theorem g252_5_ticket (n : ℕ) : Ticket (value g252_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g252_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7756643:23. -/
theorem pay252 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer252 n)) : Q P (buyer252 n) := by
  apply transfer inv low (by constructor <;> unfold buyer252 <;> omega) (by unfold buyer252; omega)
  intro budget
  have paid0 : Q P (value g252_0 n) :=
    cheap (x:=buyer252 n) low (g252_0_ticket n)
      (by unfold buyer252 g252_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g252_0 ⟨1991443285904553206900617,2153693963075557766310747⟩ ⟨221271476211617022988958,239299329230617529590083⟩
    97 97 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g252_1 n) :=
    cheap (x:=buyer252 n) low (g252_1_ticket n)
      (by unfold buyer252 g252_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g252_1 ⟨663814428634851068966881,717897987691852588770249⟩ ⟨1991443285904553206900617,2153693963075557766310747⟩
    100 100 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g252_2 n) :=
    cheap (x:=buyer252 n) low (g252_2_ticket n)
      (by unfold buyer252 g252_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g252_2 ⟨663814428634851068966872,717897987691852588770249⟩ ⟨663814428634851068966881,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g252_3 n) :=
    cheap (x:=buyer252 n) low (g252_3_ticket n)
      (by unfold buyer252 g252_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g252_3 ⟨53768968719422936586316589,58149737003040059690390169⟩ ⟨663814428634851068966872,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g252_4 n) :=
    cheap (x:=buyer252 n) low (g252_4_ticket n)
      (by unfold buyer252 g252_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g252_4 ⟨53768968719422936586316589,58149737003040059690390169⟩ ⟨1991443285904553206900615,2153693963075557766310747⟩
    102 102 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g252_5 n) :=
    cheap (x:=buyer252 n) low (g252_5_ticket n)
      (by unfold buyer252 g252_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g252_5 ⟨1991443285904553206900615,2153693963075557766310747⟩ ⟨17922989573140978862105540,19383245667680019896796723⟩
    99 99 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b252 ⟨17922989573140978862105540,19383245667680019896796723⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b252) ⟨221271476211617022988958,239299329230617529590083⟩
    61 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b252 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer253 (n : ℕ) : ℕ := 137447960832687820896658+2450839029319069455089664*n
private def b253 : Form := ⟨137447960832687820896658,2450839029319069455089664⟩
private def g253_0 : Form := ⟨134964448257494997377401786930,2406555436370779254403897491456⟩
private theorem g253_0_ticket (n : ℕ) : Ticket (value g253_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_1 : Form := ⟨34550898753918719328614908823602,616078191710919489127397757812736⟩
private theorem g253_1_ticket (n : ℕ) : Ticket (value g253_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_2 : Form := ⟨9223976510598173727011891913010,164473023104465444668166369181696⟩
private theorem g253_2_ticket (n : ℕ) : Ticket (value g253_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_3 : Form := ⟨7288080205904729858379766449970,129953993564022079737810464538624⟩
private theorem g253_3_ticket (n : ℕ) : Ticket (value g253_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_4 : Form := ⟨11516966251306239776205084806962,205359397236973163042465919270912⟩
private theorem g253_4_ticket (n : ℕ) : Ticket (value g253_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_5 : Form := ⟨29152320823618919433518911473970,519815974256088318951241858154496⟩
private theorem g253_5_ticket (n : ℕ) : Ticket (value g253_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_6 : Form := ⟨36895906042392694908047364181810,657892092417861778672665476726784⟩
private theorem g253_6_ticket (n : ℕ) : Ticket (value g253_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g253_7 : Form := ⟨81898426675955482853013329842738,1460333491462920270524202092593152⟩
private theorem g253_7_ticket (n : ℕ) : Ticket (value g253_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g253_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:940899:24. -/
theorem pay253 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer253 n)) : Q P (buyer253 n) := by
  apply transfer inv low (by constructor <;> unfold buyer253 <;> omega) (by unfold buyer253; omega)
  intro budget
  have paid0 : Q P (value g253_0 n) :=
    cheap (x:=buyer253 n) low (g253_0_ticket n)
      (by unfold buyer253 g253_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g253_0 ⟨13420385605870140098510,239299329230617529590083⟩ ⟨362350411358493782659706,6461081889226673298932241⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g253_1 n) :=
    cheap (x:=buyer253 n) low (g253_1_ticket n)
      (by unfold buyer253 g253_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g253_1 ⟨13420385605870140098510,239299329230617529590083⟩ ⟨165683772911977038254,2954312706550833698643⟩
    101 101 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g253_2 n) :=
    cheap (x:=buyer253 n) low (g253_2_ticket n)
      (by unfold buyer253 g253_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g253_2 ⟨88051149960113989186305716,1570042899082081611640534563⟩ ⟨165683772911977038254,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g253_3 n) :=
    cheap (x:=buyer253 n) low (g253_3_ticket n)
      (by unfold buyer253 g253_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g253_3 ⟨4473461868623380032836,79766443076872509863361⟩ ⟨88051149960113989186305716,1570042899082081611640534563⟩
    94 94 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g253_4 n) :=
    cheap (x:=buyer253 n) low (g253_4_ticket n)
      (by unfold buyer253 g253_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g253_4 ⟨4473461868623380032836,79766443076872509863361⟩ ⟨120783470452831260886565,2153693963075557766310747⟩
    101 101 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g253_5 n) :=
    cheap (x:=buyer253 n) low (g253_5_ticket n)
      (by unfold buyer253 g253_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g253_5 ⟨1087051234075481347979087,19383245667680019896796723⟩ ⟨120783470452831260886565,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g253_6 n) :=
    cheap (x:=buyer253 n) low (g253_6_ticket n)
      (by unfold buyer253 g253_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g253_6 ⟨29350383320037996395435078,523347633027360537213511521⟩ ⟨1087051234075481347979087,19383245667680019896796723⟩
    90 90 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g253_7 n) :=
    cheap (x:=buyer253 n) low (g253_7_ticket n)
      (by unfold buyer253 g253_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g253_7 ⟨88051149960113989186307207,1570042899082081611640534563⟩ ⟨29350383320037996395435078,523347633027360537213511521⟩
    107 107 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b253 ⟨88051149960113989186307207,1570042899082081611640534563⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b253) ⟨362350411358493782659706,6461081889226673298932241⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b253 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer254 (n : ℕ) : ℕ := 1056512596827338866555282+2450839029319069455089664*n
private def b254 : Form := ⟨1056512596827338866555282,2450839029319069455089664⟩
private def g254_0 : Form := ⟨1037422736896537217778863346226,2406555436370779254403897491456⟩
private theorem g254_0_ticket (n : ℕ) : Ticket (value g254_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g254_1 : Form := ⟨265580220645513527751389068003378,616078191710919489127397757812736⟩
private theorem g254_1_ticket (n : ℕ) : Ticket (value g254_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g254_2 : Form := ⟨336124966754478058560352513368370,779723961384132478426862787231744⟩
private theorem g254_2_ticket (n : ℕ) : Ticket (value g254_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g254_3 : Form := ⟨472142614480912938224692673786674,1095250118597190202893151569444864⟩
private theorem g254_3_ticket (n : ℕ) : Ticket (value g254_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g254_4 : Form := ⟨378140587598787815880396598544434,877189456557149038230220635635712⟩
private theorem g254_4_ticket (n : ℕ) : Ticket (value g254_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g254_5 : Form := ⟨252093725065858543920264443742514,584792971038099358820147090423808⟩
private theorem g254_5_ticket (n : ℕ) : Ticket (value g254_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g254_6 : Form := ⟨14754456702528529319521650083890,34226566206162193840410986545152⟩
private theorem g254_6_ticket (n : ℕ) : Ticket (value g254_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g254_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:7232355:24. -/
theorem pay254 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer254 n)) : Q P (buyer254 n) := by
  apply transfer inv low (by constructor <;> unfold buyer254 <;> omega) (by unfold buyer254; omega)
  intro budget
  have paid0 : Q P (value g254_0 n) :=
    cheap (x:=buyer254 n) low (g254_0_ticket n)
      (by unfold buyer254 g254_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g254_0 ⟨309472902202055141084372,717897987691852588770249⟩ ⟨2785256119818496269759296,6461081889226673298932241⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g254_1 n) :=
    cheap (x:=buyer254 n) low (g254_1_ticket n)
      (by unfold buyer254 g254_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g254_1 ⟨309472902202055141084372,717897987691852588770249⟩ ⟨424517012622846558415,984770902183611232881⟩
    101 101 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g254_2 n) :=
    cheap (x:=buyer254 n) low (g254_2_ticket n)
      (by unfold buyer254 g254_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g254_2 ⟨3820653113605619025733,8862938119652501095929⟩ ⟨424517012622846558415,984770902183611232881⟩
    95 95 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g254_3 n) :=
    cheap (x:=buyer254 n) low (g254_3_ticket n)
      (by unfold buyer254 g254_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g254_3 ⟨3820653113605619025733,8862938119652501095929⟩ ⟨103157634067351713694790,239299329230617529590083⟩
    105 105 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g254_4 n) :=
    cheap (x:=buyer254 n) low (g254_4_ticket n)
      (by unfold buyer254 g254_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g254_4 ⟨103157634067351713694790,239299329230617529590083⟩ ⟨8355768359455488809277866,19383245667680019896796723⟩
    92 92 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g254_5 n) :=
    cheap (x:=buyer254 n) low (g254_5_ticket n)
      (by unfold buyer254 g254_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g254_5 ⟨25067305078366466427833605,58149737003040059690390169⟩ ⟨8355768359455488809277866,19383245667680019896796723⟩
    93 93 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g254_6 n) :=
    cheap (x:=buyer254 n) low (g254_6_ticket n)
      (by unfold buyer254 g254_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g254_6 ⟨25067305078366466427833605,58149737003040059690390169⟩ ⟨75201915235099399283500852,174449211009120179071170507⟩
    100 100 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b254 ⟨75201915235099399283500852,174449211009120179071170507⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b254) ⟨2785256119818496269759296,6461081889226673298932241⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b254 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer255 (n : ℕ) : ℕ := 1362867475492222548441490+2450839029319069455089664*n
private def b255 : Form := ⟨1362867475492222548441490,2450839029319069455089664⟩
private def g255_0 : Form := ⟨1338242166442884624579350532658,2406555436370779254403897491456⟩
private theorem g255_0_ticket (n : ℕ) : Ticket (value g255_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g255_1 : Form := ⟨406032586203707809057556625770290,730166745731460135262101046296576⟩
private theorem g255_1_ticket (n : ℕ) : Ticket (value g255_1 n) := by
  let r := Row314JointInterior.b41472_30052[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_1) (r:=r) .b41472_30052Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g255_2 : Form := ⟨1370359978437513855569253611975218,2464312766843677956509591031250944⟩
private theorem g255_2_ticket (n : ℕ) : Ticket (value g255_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g255_3 : Form := ⟨289060307951663078909139840551218,519815974256088318951241858154496⟩
private theorem g255_3_ticket (n : ℕ) : Ticket (value g255_3 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_3) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g255_4 : Form := ⟨365841952251323584244380102545202,657892092417861778672665476726784⟩
private theorem g255_4_ticket (n : ℕ) : Ticket (value g255_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g255_5 : Form := ⟨812065172407415618115114376139314,1460333491462920270524202092593152⟩
private theorem g255_5_ticket (n : ℕ) : Ticket (value g255_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g255_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:9329507:24. -/
theorem pay255 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer255 n)) : Q P (buyer255 n) := by
  apply transfer inv low (by constructor <;> unfold buyer255 <;> omega) (by unfold buyer255; omega)
  intro budget
  have paid0 : Q P (value g255_0 n) :=
    cheap (x:=buyer255 n) low (g255_0_ticket n)
      (by unfold buyer255 g255_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g255_0 ⟨44356683407059634964517,79766443076872509863361⟩ ⟨1197630451990610144041942,2153693963075557766310747⟩
    93 93 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g255_1 n) :=
    cheap (x:=buyer255 n) low (g255_1_ticket n)
      (by unfold buyer255 g255_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g255_1 ⟨44356683407059634964517,79766443076872509863361⟩ ⟨97008066611239421667396815,174449211009120179071170507⟩
    106 106 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g255_2 n) :=
    cheap (x:=buyer255 n) low (g255_2_ticket n)
      (by unfold buyer255 g255_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g255_2 ⟨97008066611239421667396815,174449211009120179071170507⟩ ⟨399210150663536714680646,717897987691852588770249⟩
    103 103 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g255_3 n) :=
    cheap (x:=buyer255 n) low (g255_3_ticket n)
      (by unfold buyer255 g255_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g255_3 ⟨32336022203746473889132346,58149737003040059690390169⟩ ⟨399210150663536714680646,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g255_4 n) :=
    cheap (x:=buyer255 n) low (g255_4_ticket n)
      (by unfold buyer255 g255_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g255_4 ⟨97008066611239421667396946,174449211009120179071170507⟩ ⟨32336022203746473889132346,58149737003040059690390169⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g255_5 n) :=
    cheap (x:=buyer255 n) low (g255_5_ticket n)
      (by unfold buyer255 g255_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g255_5 ⟨291024199833718265002191496,523347633027360537213511521⟩ ⟨97008066611239421667396946,174449211009120179071170507⟩
    107 107 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b255 ⟨291024199833718265002191496,523347633027360537213511521⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b255) ⟨1197630451990610144041942,2153693963075557766310747⟩
    62 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b255 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths31
