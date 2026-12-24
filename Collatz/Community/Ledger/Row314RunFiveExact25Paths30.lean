import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths30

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


abbrev buyer240 (n : ℕ) : ℕ := 34054706503132248466+1196698744784701882368*n
private def b240 : Form := ⟨34054706503132248466,1196698744784701882368⟩
private def g240_0 : Form := ⟨761790889092872545981564978,26769697770909089301459369984⟩
private theorem g240_0_ticket (n : ℕ) : Ticket (value g240_0 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g240_0) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g240_1 : Form := ⟨21668718623086152419031438130,761449181039191873463733190656⟩
private theorem g240_1_ticket (n : ℕ) : Ticket (value g240_1 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g240_1) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨765366682232261672515,26895352859468526256128⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g240_2 : Form := ⟨1902329206965039444197271346,66848762121410534844552708096⟩
private theorem g240_2_ticket (n : ℕ) : Ticket (value g240_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g240_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g240_3 : Form := ⟨4815270805130256093124342834,169210929119820416325274042368⟩
private theorem g240_3_ticket (n : ℕ) : Ticket (value g240_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g240_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g240_4 : Form := ⟨951164603482519722098635570,33424381060705267422276354048⟩
private theorem g240_4_ticket (n : ℕ) : Ticket (value g240_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g240_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:466:14. -/
theorem pay240 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer240 n)) : Q P (buyer240 n) := by
  apply transfer inv low (by constructor <;> unfold buyer240 <;> omega) (by unfold buyer240; omega)
  intro budget
  have paid0 : Q P (value g240_0 n) :=
    cheap (x:=buyer240 n) low (g240_0_ticket n)
      (by unfold buyer240 g240_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g240_0 ⟨9341277185212032347,328256967394537077627⟩ ⟨2269930356006523859953,79766443076872509863361⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g240_1 n) :=
    cheap (x:=buyer240 n) low (g240_1_ticket n)
      (by unfold buyer240 g240_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g240_1 ⟨2269930356006523859953,79766443076872509863361⟩ ⟨28023831555636097037,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g240_2 n) :=
    cheap (x:=buyer240 n) low (g240_2_ticket n)
      (by unfold buyer240 g240_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g240_2 ⟨28023831555636097037,984770902183611232881⟩ ⟨1654779229528755893907221,58149737003040059690390169⟩
    91 91 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g240_3 n) :=
    cheap (x:=buyer240 n) low (g240_3_ticket n)
      (by unfold buyer240 g240_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g240_3 ⟨1654779229528755893907221,58149737003040059690390169⟩ ⟨61288119612176144218787,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g240_4 n) :=
    cheap (x:=buyer240 n) low (g240_4_ticket n)
      (by unfold buyer240 g240_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g240_4 ⟨6809791068019571580578,239299329230617529590083⟩ ⟨61288119612176144218787,2153693963075557766310747⟩
    90 90 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b240 ⟨6809791068019571580578,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b240) ⟨9341277185212032347,328256967394537077627⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b240 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer241 (n : ℕ) : ℕ := 159684701683166869906+1196698744784701882368*n
private def b241 : Form := ⟨159684701683166869906,1196698744784701882368⟩
private def g241_0 : Form := ⟨156799399039944641074729522,1175075896665419557814403072⟩
private theorem g241_0_ticket (n : ℕ) : Ticket (value g241_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_1 : Form := ⟨10716258928136216563539583282,80309093312727267904378109952⟩
private theorem g241_1_ticket (n : ℕ) : Ticket (value g241_1 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_1) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_2 : Form := ⟨8467167548157010618105349938,63454098419932656121977765888⟩
private theorem g241_2_ticket (n : ℕ) : Ticket (value g241_2 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_3 : Form := ⟨42865035712544866253954862898,321236373250909071617512439808⟩
private theorem g241_3_ticket (n : ℕ) : Ticket (value g241_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g241_4 : Form := ⟨95148198291498259236199895602,713053462628379038341895553024⟩
private theorem g241_4_ticket (n : ℕ) : Ticket (value g241_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g241_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2186:14. -/
theorem pay241 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer241 n)) : Q P (buyer241 n) := by
  apply transfer inv low (by constructor <;> unfold buyer241 <;> omega) (by unfold buyer241; omega)
  intro budget
  have paid0 : Q P (value g241_0 n) :=
    cheap (x:=buyer241 n) low (g241_0_ticket n)
      (by unfold buyer241 g241_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g241_0 ⟨1622290647879407443,12157665459056928801⟩ ⟨1182649882304088025517,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g241_1 n) :=
    cheap (x:=buyer241 n) low (g241_1_ticket n)
      (by unfold buyer241 g241_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g241_1 ⟨394216627434696008500,2954312706550833698643⟩ ⟨1622290647879407443,12157665459056928801⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g241_2 n) :=
    cheap (x:=buyer241 n) low (g241_2_ticket n)
      (by unfold buyer241 g241_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g241_2 ⟨43801847492744000945,328256967394537077627⟩ ⟨394216627434696008500,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g241_3 n) :=
    cheap (x:=buyer241 n) low (g241_3_ticket n)
      (by unfold buyer241 g241_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g241_3 ⟨95794640466631130064892,717897987691852588770249⟩ ⟨43801847492744000945,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g241_4 n) :=
    cheap (x:=buyer241 n) low (g241_4_ticket n)
      (by unfold buyer241 g241_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g241_4 ⟨3547949646912264076547,26588814358957503287787⟩ ⟨95794640466631130064892,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b241 ⟨3547949646912264076547,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b241) ⟨1182649882304088025517,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b241 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer242 (n : ℕ) : ℕ := 240321628821979789714+1196698744784701882368*n
private def b242 : Form := ⟨240321628821979789714,1196698744784701882368⟩
private def g242_0 : Form := ⟨235979317858219982372770354,1175075896665419557814403072⟩
private theorem g242_0_ticket (n : ℕ) : Ticket (value g242_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g242_1 : Form := ⟨80547607162272420650029978162,401092572728463209067316248576⟩
private theorem g242_1_ticket (n : ℕ) : Ticket (value g242_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g242_2 : Form := ⟨135924087086334709846915191346,676843716479281665301096169472⟩
private theorem g242_2_ticket (n : ℕ) : Ticket (value g242_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g242_3 : Form := ⟨64510846019490887681306775346,321236373250909071617512439808⟩
private theorem g242_3_ticket (n : ℕ) : Ticket (value g242_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g242_4 : Form := ⟨143195746066262081155722154546,713053462628379038341895553024⟩
private theorem g242_4_ticket (n : ℕ) : Ticket (value g242_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g242_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3290:14. -/
theorem pay242 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer242 n)) : Q P (buyer242 n) := by
  apply transfer inv low (by constructor <;> unfold buyer242 <;> omega) (by unfold buyer242; omega)
  intro budget
  have paid0 : Q P (value g242_0 n) :=
    cheap (x:=buyer242 n) low (g242_0_ticket n)
      (by unfold buyer242 g242_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g242_0 ⟨593286526606578357338,2954312706550833698643⟩ ⟨593286526606578357341,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g242_1 n) :=
    cheap (x:=buyer242 n) low (g242_1_ticket n)
      (by unfold buyer242 g242_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g242_1 ⟨593286526606578357332,2954312706550833698643⟩ ⟨593286526606578357338,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g242_2 n) :=
    cheap (x:=buyer242 n) low (g242_2_ticket n)
      (by unfold buyer242 g242_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g242_2 ⟨1779859579819735072003,8862938119652501095929⟩ ⟨593286526606578357332,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g242_3 n) :=
    cheap (x:=buyer242 n) low (g242_3_ticket n)
      (by unfold buyer242 g242_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g242_3 ⟨432505877896195622494903,2153693963075557766310747⟩ ⟨1779859579819735072003,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g242_4 n) :=
    cheap (x:=buyer242 n) low (g242_4_ticket n)
      (by unfold buyer242 g242_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g242_4 ⟨144168625965398540833480,717897987691852588770249⟩ ⟨432505877896195622494903,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b242 ⟨144168625965398540833480,717897987691852588770249⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b242) ⟨593286526606578357341,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b242 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer243 (n : ℕ) : ℕ := 257997476981031172498+1196698744784701882368*n
private def b243 : Form := ⟨257997476981031172498,1196698744784701882368⟩
private def g243_0 : Form := ⟨253335785570197004650058290,1175075896665419557814403072⟩
private theorem g243_0_ticket (n : ℕ) : Ticket (value g243_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g243_1 : Form := ⟨64853961105970433190466291762,300819429546347406800487186432⟩
private theorem g243_1_ticket (n : ℕ) : Ticket (value g243_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g243_2 : Form := ⟨82080794524743829507408077106,380724590519595936731866595328⟩
private theorem g243_2_ticket (n : ℕ) : Ticket (value g243_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g243_3 : Form := ⟨3602997839220579621727766578,16712190530352633711138177024⟩
private theorem g243_3_ticket (n : ℕ) : Ticket (value g243_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g243_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3532:14. -/
theorem pay243 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer243 n)) : Q P (buyer243 n) := by
  apply transfer inv low (by constructor <;> unfold buyer243 <;> omega) (by unfold buyer243; omega)
  intro budget
  have paid0 : Q P (value g243_0 n) :=
    cheap (x:=buyer243 n) low (g243_0_ticket n)
      (by unfold buyer243 g243_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g243_0 ⟨7863249697768586006,36472996377170786403⟩ ⟨636923225519255466415,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g243_1 n) :=
    cheap (x:=buyer243 n) low (g243_1_ticket n)
      (by unfold buyer243 g243_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g243_1 ⟨7863249697768586006,36472996377170786403⟩ ⟨2621083232589528671,12157665459056928801⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g243_2 n) :=
    cheap (x:=buyer243 n) low (g243_2_ticket n)
      (by unfold buyer243 g243_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g243_2 ⟨1910769676557766399235,8862938119652501095929⟩ ⟨2621083232589528671,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g243_3 n) :=
    cheap (x:=buyer243 n) low (g243_3_ticket n)
      (by unfold buyer243 g243_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g243_3 ⟨1910769676557766399235,8862938119652501095929⟩ ⟨5732309029673299197725,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b243 ⟨5732309029673299197725,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b243) ⟨636923225519255466415,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b243 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer244 (n : ℕ) : ℕ := 352512136145545591186+1196698744784701882368*n
private def b244 : Form := ⟨352512136145545591186,1196698744784701882368⟩
private def g244_0 : Form := ⟨346142683170603065917870642,1175075896665419557814403072⟩
private theorem g244_0_ticket (n : ℕ) : Ticket (value g244_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g244_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g244_1 : Form := ⟨118150035855565846500090876466,401092572728463209067316248576⟩
private theorem g244_1_ticket (n : ℕ) : Ticket (value g244_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g244_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g244_2 : Form := ⟨199378185506267365968892957234,676843716479281665301096169472⟩
private theorem g244_2_ticket (n : ℕ) : Ticket (value g244_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g244_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g244_3 : Form := ⟨94626756011763613145448566578,321236373250909071617512439808⟩
private theorem g244_3_ticket (n : ℕ) : Ticket (value g244_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g244_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g244_4 : Form := ⟨210044508187672616000274862642,713053462628379038341895553024⟩
private theorem g244_4_ticket (n : ℕ) : Ticket (value g244_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g244_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4826:14. -/
theorem pay244 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer244 n)) : Q P (buyer244 n) := by
  apply transfer inv low (by constructor <;> unfold buyer244 <;> omega) (by unfold buyer244; omega)
  intro budget
  have paid0 : Q P (value g244_0 n) :=
    cheap (x:=buyer244 n) low (g244_0_ticket n)
      (by unfold buyer244 g244_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g244_0 ⟨96694815871746557399,328256967394537077627⟩ ⟨290084447615239672196,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g244_1 n) :=
    cheap (x:=buyer244 n) low (g244_1_ticket n)
      (by unfold buyer244 g244_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g244_1 ⟨2610760028537157049739,8862938119652501095929⟩ ⟨96694815871746557399,328256967394537077627⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g244_2 n) :=
    cheap (x:=buyer244 n) low (g244_2_ticket n)
      (by unfold buyer244 g244_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g244_2 ⟨96694815871746557398,328256967394537077627⟩ ⟨2610760028537157049739,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g244_3 n) :=
    cheap (x:=buyer244 n) low (g244_3_ticket n)
      (by unfold buyer244 g244_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g244_3 ⟨1903244060803587489259606,6461081889226673298932241⟩ ⟨96694815871746557398,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g244_4 n) :=
    cheap (x:=buyer244 n) low (g244_4_ticket n)
      (by unfold buyer244 g244_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g244_4 ⟨70490520770503240343564,239299329230617529590083⟩ ⟨1903244060803587489259606,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b244 ⟨70490520770503240343564,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b244) ⟨290084447615239672196,984770902183611232881⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b244 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer245 (n : ℕ) : ℕ := 384065716330298472850+1196698744784701882368*n
private def b245 : Form := ⟨384065716330298472850,1196698744784701882368⟩
private def g245_0 : Form := ⟨377126129664710808164930098,1175075896665419557814403072⟩
private theorem g245_0_ticket (n : ℕ) : Ticket (value g245_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_1 : Form := ⟨54306162671718356375946768946,169210929119820416325274042368⟩
private theorem g245_1_ticket (n : ℕ) : Ticket (value g245_1 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_1) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_2 : Form := ⟨16310244748953741585506781490,50820598111960224220739272704⟩
private theorem g245_2_ticket (n : ℕ) : Ticket (value g245_2 n) := by
  let r := Row314JointInterior.b41472_18610[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_2) (r:=r) .b41472_18610Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_3 : Form := ⟨103096855697090317182238445362,321236373250909071617512439808⟩
private theorem g245_3_ticket (n : ℕ) : Ticket (value g245_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g245_4 : Form := ⟨228845722534319328925305311794,713053462628379038341895553024⟩
private theorem g245_4_ticket (n : ℕ) : Ticket (value g245_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g245_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:5258:14. -/
theorem pay245 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer245 n)) : Q P (buyer245 n) := by
  apply transfer inv low (by constructor <;> unfold buyer245 <;> omega) (by unfold buyer245; omega)
  intro budget
  have paid0 : Q P (value g245_0 n) :=
    cheap (x:=buyer245 n) low (g245_0_ticket n)
      (by unfold buyer245 g245_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g245_0 ⟨3901852921452581593,12157665459056928801⟩ ⟨948150259912977327001,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g245_1 n) :=
    cheap (x:=buyer245 n) low (g245_1_ticket n)
      (by unfold buyer245 g245_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g245_1 ⟨230400513158853490459811,717897987691852588770249⟩ ⟨3901852921452581593,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g245_2 n) :=
    cheap (x:=buyer245 n) low (g245_2_ticket n)
      (by unfold buyer245 g245_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g245_2 ⟨316050086637659108999,984770902183611232881⟩ ⟨230400513158853490459811,717897987691852588770249⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g245_3 n) :=
    cheap (x:=buyer245 n) low (g245_3_ticket n)
      (by unfold buyer245 g245_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g245_3 ⟨25600057017650387828813,79766443076872509863361⟩ ⟨316050086637659108999,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g245_4 n) :=
    cheap (x:=buyer245 n) low (g245_4_ticket n)
      (by unfold buyer245 g245_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g245_4 ⟨25600057017650387829020,79766443076872509863361⟩ ⟨25600057017650387828813,79766443076872509863361⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b245 ⟨25600057017650387829020,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b245) ⟨948150259912977327001,2954312706550833698643⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b245 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer246 (n : ℕ) : ℕ := 389908971920067525010+1196698744784701882368*n
private def b246 : Form := ⟨389908971920067525010,1196698744784701882368⟩
private def g246_0 : Form := ⟨382863804941397427099570738,1175075896665419557814403072⟩
private theorem g246_0_ticket (n : ℕ) : Ticket (value g246_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g246_1 : Form := ⟨130684178753330321783444509234,401092572728463209067316248576⟩
private theorem g246_1_ticket (n : ℕ) : Ticket (value g246_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g246_2 : Form := ⟨165397163734683688507332661810,507632787359461248975822127104⟩
private theorem g246_2_ticket (n : ℕ) : Ticket (value g246_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g246_3 : Form := ⟨21780696458888386963890923314,66848762121410534844552708096⟩
private theorem g246_3_ticket (n : ℕ) : Ticket (value g246_3 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g246_4 : Form := ⟨55132387911561229502348899378,169210929119820416325274042368⟩
private theorem g246_4_ticket (n : ℕ) : Ticket (value g246_4 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g246_5 : Form := ⟨10890348229444193481945461554,33424381060705267422276354048⟩
private theorem g246_5_ticket (n : ℕ) : Ticket (value g246_5 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g246_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:5338:14. -/
theorem pay246 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer246 n)) : Q P (buyer246 n) := by
  apply transfer inv low (by constructor <;> unfold buyer246 <;> omega) (by unfold buyer246; omega)
  intro budget
  have paid0 : Q P (value g246_0 n) :=
    cheap (x:=buyer246 n) low (g246_0_ticket n)
      (by unfold buyer246 g246_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g246_0 ⟨962575614925432569668,2954312706550833698643⟩ ⟨320858538308477523224,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g246_1 n) :=
    cheap (x:=buyer246 n) low (g246_1_ticket n)
      (by unfold buyer246 g246_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g246_1 ⟨2887726844776297708988,8862938119652501095929⟩ ⟨962575614925432569668,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g246_2 n) :=
    cheap (x:=buyer246 n) low (g246_2_ticket n)
      (by unfold buyer246 g246_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g246_2 ⟨320858538308477523221,984770902183611232881⟩ ⟨2887726844776297708988,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g246_3 n) :=
    cheap (x:=buyer246 n) low (g246_3_ticket n)
      (by unfold buyer246 g246_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g246_3 ⟨320858538308477523221,984770902183611232881⟩ ⟨6315458609525763089545834,19383245667680019896796723⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g246_4 n) :=
    cheap (x:=buyer246 n) low (g246_4_ticket n)
      (by unfold buyer246 g246_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g246_4 ⟨6315458609525763089545834,19383245667680019896796723⟩ ⟨56839127485731867805912492,174449211009120179071170507⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g246_5 n) :=
    cheap (x:=buyer246 n) low (g246_5_ticket n)
      (by unfold buyer246 g246_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g246_5 ⟨77968624808960038143254,239299329230617529590083⟩ ⟨56839127485731867805912492,174449211009120179071170507⟩
    90 90 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b246 ⟨77968624808960038143254,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b246) ⟨320858538308477523224,984770902183611232881⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b246 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer247 (n : ℕ) : ℕ := 539496315018155260306+1196698744784701882368*n
private def b247 : Form := ⟨539496315018155260306,1196698744784701882368⟩
private def g247_0 : Form := ⟨529748292024574871826371122,1175075896665419557814403072⟩
private theorem g247_0_ticket (n : ℕ) : Ticket (value g247_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_1 : Form := ⟨135615562758291167187602376754,300819429546347406800487186432⟩
private theorem g247_1_ticket (n : ℕ) : Ticket (value g247_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_2 : Form := ⟨36204984833054538896472088882,80309093312727267904378109952⟩
private theorem g247_2_ticket (n : ℕ) : Ticket (value g247_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_3 : Form := ⟨144819939332218155585684885298,321236373250909071617512439808⟩
private theorem g247_3_ticket (n : ℕ) : Ticket (value g247_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g247_4 : Form := ⟨321459111723356840741196042802,713053462628379038341895553024⟩
private theorem g247_4_ticket (n : ℕ) : Ticket (value g247_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g247_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:7386:14. -/
theorem pay247 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer247 n)) : Q P (buyer247 n) := by
  apply transfer inv low (by constructor <;> unfold buyer247 <;> omega) (by unfold buyer247; omega)
  intro budget
  have paid0 : Q P (value g247_0 n) :=
    cheap (x:=buyer247 n) low (g247_0_ticket n)
      (by unfold buyer247 g247_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g247_0 ⟨443954901081428927333,984770902183611232881⟩ ⟨3995594109732860346005,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g247_1 n) :=
    cheap (x:=buyer247 n) low (g247_1_ticket n)
      (by unfold buyer247 g247_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g247_1 ⟨443954901081428927333,984770902183611232881⟩ ⟨5480924704708999103,12157665459056928801⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g247_2 n) :=
    cheap (x:=buyer247 n) low (g247_2_ticket n)
      (by unfold buyer247 g247_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g247_2 ⟨1331864703244286781995,2954312706550833698643⟩ ⟨5480924704708999103,12157665459056928801⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g247_3 n) :=
    cheap (x:=buyer247 n) low (g247_3_ticket n)
      (by unfold buyer247 g247_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g247_3 ⟨970929368665085064072590,2153693963075557766310747⟩ ⟨1331864703244286781995,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g247_4 n) :=
    cheap (x:=buyer247 n) low (g247_4_ticket n)
      (by unfold buyer247 g247_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g247_4 ⟨107881040962787229342014,239299329230617529590083⟩ ⟨970929368665085064072590,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b247 ⟨107881040962787229342014,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b247) ⟨3995594109732860346005,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b247 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths30
