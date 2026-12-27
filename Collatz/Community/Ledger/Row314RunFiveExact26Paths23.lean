import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths23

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


abbrev buyer184 (n : ℕ) : ℕ := 4016050789193561012626+19147179916555230117888*n
private def b184 : Form := ⟨4016050789193561012626,19147179916555230117888⟩
private def g184_0 : Form := ⟨3943485779300716681095844402,18801214346646712925030449152⟩
private theorem g184_0_ticket (n : ℕ) : Ticket (value g184_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_1 : Form := ⟨1794724194668415058418402216242,8556641551540548460102746636288⟩
private theorem g184_1_ticket (n : ℕ) : Ticket (value g184_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_2 : Form := ⟨1916534088740148307012228352050,9137390172470302481564798287872⟩
private theorem g184_2_ticket (n : ℕ) : Ticket (value g184_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_3 : Form := ⟨2271447808877212808311405842994,10829499463668506644817538711552⟩
private theorem g184_3_ticket (n : ℕ) : Ticket (value g184_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_4 : Form := ⟨1078050424916333422694727143218,5139781972014545145880199036928⟩
private theorem g184_4_ticket (n : ℕ) : Ticket (value g184_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g184_5 : Form := ⟨2392965592891220077891975680562,11408855402054064613470328848384⟩
private theorem g184_5_ticket (n : ℕ) : Ticket (value g184_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g184_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:27491:17. -/
theorem pay184 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer184 n)) : Q P (buyer184 n) := by
  apply transfer inv low (by constructor <;> unfold buyer184 <;> omega) (by unfold buyer184; omega)
  intro budget
  have paid0 : Q P (value g184_0 n) :=
    cheap (x:=buyer184 n) low (g184_0_ticket n)
      (by unfold buyer184 g184_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g184_0 ⟨68850695439659839888,328256967394537077627⟩ ⟨5576906330612447030896,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g184_1 n) :=
    cheap (x:=buyer184 n) low (g184_1_ticket n)
      (by unfold buyer184 g184_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g184_1 ⟨68850695439659839888,328256967394537077627⟩ ⟨150576470926536069834023,717897987691852588770249⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g184_2 n) :=
    cheap (x:=buyer184 n) low (g184_2_ticket n)
      (by unfold buyer184 g184_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g184_2 ⟨150576470926536069834023,717897987691852588770249⟩ ⟨5576906330612447030891,26588814358957503287787⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g184_3 n) :=
    cheap (x:=buyer184 n) low (g184_3_ticket n)
      (by unfold buyer184 g184_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g184_3 ⟨16730718991837341092678,79766443076872509863361⟩ ⟨5576906330612447030891,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g184_4 n) :=
    cheap (x:=buyer184 n) low (g184_4_ticket n)
      (by unfold buyer184 g184_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g184_4 ⟨12196694145049421656559027,58149737003040059690390169⟩ ⟨16730718991837341092678,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g184_5 n) :=
    cheap (x:=buyer184 n) low (g184_5_ticket n)
      (by unfold buyer184 g184_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g184_5 ⟨451729412779608209502533,2153693963075557766310747⟩ ⟨12196694145049421656559027,58149737003040059690390169⟩
    100 100 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b184 ⟨451729412779608209502533,2153693963075557766310747⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b184) ⟨5576906330612447030896,26588814358957503287787⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b184 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer185 (n : ℕ) : ℕ := 5362336877076350630290+19147179916555230117888*n
private def b185 : Form := ⟨5362336877076350630290,19147179916555230117888⟩
private def g185_0 : Form := ⟨1516448494958202340888409579314,5414749731834253322408769355776⟩
private theorem g185_0_ticket (n : ℕ) : Ticket (value g185_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_1 : Form := ⟨1597575369174073248014134764850,5704427701027032306735164424192⟩
private theorem g185_1_ticket (n : ℕ) : Ticket (value g185_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_2 : Form := ⟨94778030934887646304578343474,338421858239640832650548084736⟩
private theorem g185_2_ticket (n : ℕ) : Ticket (value g185_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_3 : Form := ⟨1706004556827977633483421743410,6091593448313534987709865525248⟩
private theorem g185_3_ticket (n : ℕ) : Ticket (value g185_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_4 : Form := ⟨42123569304394509468726463282,150409714773173703400243593216⟩
private theorem g185_4_ticket (n : ℕ) : Ticket (value g185_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_5 : Form := ⟨94778030934887646305273907250,338421858239640832650548084736⟩
private theorem g185_5_ticket (n : ℕ) : Ticket (value g185_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_6 : Form := ⟨1439441344823606128264428638002,5139781972014545145880199036928⟩
private theorem g185_6_ticket (n : ℕ) : Ticket (value g185_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g185_7 : Form := ⟨3195150738348146496026608177714,11408855402054064613470328848384⟩
private theorem g185_7_ticket (n : ℕ) : Ticket (value g185_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g185_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:36707:17. -/
theorem pay185 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer185 n)) : Q P (buyer185 n) := by
  apply transfer inv low (by constructor <;> unfold buyer185 <;> omega) (by unfold buyer185; omega)
  intro budget
  have paid0 : Q P (value g185_0 n) :=
    cheap (x:=buyer185 n) low (g185_0_ticket n)
      (by unfold buyer185 g185_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g185_0 ⟨603161019558358364946257,2153693963075557766310747⟩ ⟨67017891062039818327364,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g185_1 n) :=
    cheap (x:=buyer185 n) low (g185_1_ticket n)
      (by unfold buyer185 g185_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g185_1 ⟨275793790378764684475,984770902183611232881⟩ ⟨603161019558358364946257,2153693963075557766310747⟩
    99 99 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g185_2 n) :=
    cheap (x:=buyer185 n) low (g185_2_ticket n)
      (by unfold buyer185 g185_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g185_2 ⟨275793790378764684475,984770902183611232881⟩ ⟨275793790378764684473,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g185_3 n) :=
    cheap (x:=buyer185 n) low (g185_3_ticket n)
      (by unfold buyer185 g185_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g185_3 ⟨2482144113408882160250,8862938119652501095929⟩ ⟨275793790378764684473,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g185_4 n) :=
    cheap (x:=buyer185 n) low (g185_4_ticket n)
      (by unfold buyer185 g185_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g185_4 ⟨827381371136294053435,2954312706550833698643⟩ ⟨2482144113408882160250,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g185_5 n) :=
    cheap (x:=buyer185 n) low (g185_5_ticket n)
      (by unfold buyer185 g185_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g185_5 ⟨827381371136294053435,2954312706550833698643⟩ ⟨827381371136294053424,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g185_6 n) :=
    cheap (x:=buyer185 n) low (g185_6_ticket n)
      (by unfold buyer185 g185_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g185_6 ⟨1809483058675075094837732,6461081889226673298932241⟩ ⟨827381371136294053424,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g185_7 n) :=
    cheap (x:=buyer185 n) low (g185_7_ticket n)
      (by unfold buyer185 g185_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g185_7 ⟨5428449176025225284516321,19383245667680019896796723⟩ ⟨1809483058675075094837732,6461081889226673298932241⟩
    100 100 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b185 ⟨5428449176025225284516321,19383245667680019896796723⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b185) ⟨67017891062039818327364,239299329230617529590083⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b185 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer186 (n : ℕ) : ℕ := 5811098906370613836178+19147179916555230117888*n
private def b186 : Form := ⟨5811098906370613836178,19147179916555230117888⟩
private def g186_0 : Form := ⟨1731272893416894317703240181042,5704427701027032306735164424192⟩
private theorem g186_0_ticket (n : ℕ) : Ticket (value g186_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_1 : Form := ⟨102709793237379228319825564210,338421858239640832650548084736⟩
private theorem g186_1_ticket (n : ℕ) : Ticket (value g186_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_2 : Form := ⟨1848776278272826109757871716658,6091593448313534987709865525248⟩
private theorem g186_2_ticket (n : ℕ) : Ticket (value g186_2 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_3 : Form := ⟨45648796994390768142169672498,150409714773173703400243593216⟩
private theorem g186_3_ticket (n : ℕ) : Ticket (value g186_3 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_4 : Form := ⟨649227335031335369138250479410,2139160387885137115025686659072⟩
private theorem g186_4_ticket (n : ℕ) : Ticket (value g186_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_5 : Form := ⟨54102277919277947428181102386,178263365657094759585473888256⟩
private theorem g186_5_ticket (n : ℕ) : Ticket (value g186_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_6 : Form := ⟨432818223354223579425187040050,1426106925256758076683791106048⟩
private theorem g186_6_ticket (n : ℕ) : Ticket (value g186_6 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_6) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_7 : Form := ⟨865636446708447158850733416754,2852213850513516153367582212096⟩
private theorem g186_7_ticket (n : ℕ) : Ticket (value g186_7 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_7) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_8 : Form := ⟨3286713383596135306263050097202,10829499463668506644817538711552⟩
private theorem g186_8_ticket (n : ℕ) : Ticket (value g186_8 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_8) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_9 : Form := ⟨1559904984792697030120995802930,5139781972014545145880199036928⟩
private theorem g186_9_ticket (n : ℕ) : Ticket (value g186_9 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_9) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g186_10 : Form := ⟨3462545786833788635404819010098,11408855402054064613470328848384⟩
private theorem g186_10_ticket (n : ℕ) : Ticket (value g186_10 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g186_10) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:39779:17. -/
theorem pay186 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer186 n)) : Q P (buyer186 n) := by
  apply transfer inv low (by constructor <;> unfold buyer186 <;> omega) (by unfold buyer186; omega)
  intro budget
  have paid0 : Q P (value g186_0 n) :=
    cheap (x:=buyer186 n) low (g186_0_ticket n)
      (by unfold buyer186 g186_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g186_0 ⟨2689869225588237654709,8862938119652501095929⟩ ⟨8069607676764712964126,26588814358957503287787⟩
    99 99 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g186_1 n) :=
    cheap (x:=buyer186 n) low (g186_1_ticket n)
      (by unfold buyer186 g186_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g186_1 ⟨2689869225588237654709,8862938119652501095929⟩ ⟨896623075196079218230,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g186_2 n) :=
    cheap (x:=buyer186 n) low (g186_2_ticket n)
      (by unfold buyer186 g186_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g186_2 ⟨2689869225588237654686,8862938119652501095929⟩ ⟨896623075196079218230,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g186_3 n) :=
    cheap (x:=buyer186 n) low (g186_3_ticket n)
      (by unfold buyer186 g186_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g186_3 ⟨896623075196079218248,2954312706550833698643⟩ ⟨2689869225588237654686,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g186_4 n) :=
    cheap (x:=buyer186 n) low (g186_4_ticket n)
      (by unfold buyer186 g186_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g186_4 ⟨896623075196079218248,2954312706550833698643⟩ ⟨8069607676764712964120,26588814358957503287787⟩
    96 96 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g186_5 n) :=
    cheap (x:=buyer186 n) low (g186_5_ticket n)
      (by unfold buyer186 g186_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g186_5 ⟨896623075196079218236,2954312706550833698643⟩ ⟨8069607676764712964120,26588814358957503287787⟩
    94 94 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g186_6 n) :=
    cheap (x:=buyer186 n) low (g186_6_ticket n)
      (by unfold buyer186 g186_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g186_6 ⟨99624786132897690916,328256967394537077627⟩ ⟨896623075196079218236,2954312706550833698643⟩
    97 97 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g186_7 n) :=
    cheap (x:=buyer186 n) low (g186_7_ticket n)
      (by unfold buyer186 g186_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g186_7 ⟨2689869225588237654707,8862938119652501095929⟩ ⟨99624786132897690916,328256967394537077627⟩
    98 98 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g186_8 n) :=
    cheap (x:=buyer186 n) low (g186_8_ticket n)
      (by unfold buyer186 g186_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g186_8 ⟨8069607676764712964123,26588814358957503287787⟩ ⟨2689869225588237654707,8862938119652501095929⟩
    92 92 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g186_9 n) :=
    cheap (x:=buyer186 n) low (g186_9_ticket n)
      (by unfold buyer186 g186_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g186_9 ⟨17648231989084427252533106,58149737003040059690390169⟩ ⟨8069607676764712964123,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g186_10 n) :=
    cheap (x:=buyer186 n) low (g186_10_ticket n)
      (by unfold buyer186 g186_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g186_10 ⟨5882743996361475750847489,19383245667680019896796723⟩ ⟨17648231989084427252533106,58149737003040059690390169⟩
    100 100 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b186 ⟨5882743996361475750847489,19383245667680019896796723⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b186) ⟨8069607676764712964126,26588814358957503287787⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b186 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm.trans (edge10.symm))))))))))).symm.trans hi.symm)


abbrev buyer187 (n : ℕ) : ℕ := 8503671082136193071506+19147179916555230117888*n
private def b187 : Form := ⟨8503671082136193071506,19147179916555230117888⟩
private def g187_0 : Form := ⟨8350020391796040022899855922,18801214346646712925030449152⟩
private theorem g187_0_ticket (n : ℕ) : Ticket (value g187_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_1 : Form := ⟨2137605220299786245862414485554,4813110872741558508807794982912⟩
private theorem g187_1_ticket (n : ℕ) : Ticket (value g187_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_2 : Form := ⟨570671706151810610315150565682,1284945493003636286470049759232⟩
private theorem g187_2_ticket (n : ℕ) : Ticket (value g187_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_3 : Form := ⟨450901101156986161236662175538,1015265574718922497951644254208⟩
private theorem g187_3_ticket (n : ℕ) : Ticket (value g187_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_4 : Form := ⟨2282686824607242441260398792498,5139781972014545145880199036928⟩
private theorem g187_4_ticket (n : ℕ) : Ticket (value g187_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g187_5 : Form := ⟨5066916077747641471674084004402,11408855402054064613470328848384⟩
private theorem g187_5_ticket (n : ℕ) : Ticket (value g187_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g187_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:58211:17. -/
theorem pay187 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer187 n)) : Q P (buyer187 n) := by
  apply transfer inv low (by constructor <;> unfold buyer187 <;> omega) (by unfold buyer187; omega)
  intro budget
  have paid0 : Q P (value g187_0 n) :=
    cheap (x:=buyer187 n) low (g187_0_ticket n)
      (by unfold buyer187 g187_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g187_0 ⟨437357766518263402370,984770902183611232881⟩ ⟨35425979087979335591915,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g187_1 n) :=
    cheap (x:=buyer187 n) low (g187_1_ticket n)
      (by unfold buyer187 g187_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g187_1 ⟨437357766518263402370,984770902183611232881⟩ ⟨48595307390918155819,109418989131512359209⟩
    94 94 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g187_2 n) :=
    cheap (x:=buyer187 n) low (g187_2_ticket n)
      (by unfold buyer187 g187_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g187_2 ⟨2869504306126326182944061,6461081889226673298932241⟩ ⟨48595307390918155819,109418989131512359209⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g187_3 n) :=
    cheap (x:=buyer187 n) low (g187_3_ticket n)
      (by unfold buyer187 g187_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g187_3 ⟨3936219898664370621323,8862938119652501095929⟩ ⟨2869504306126326182944061,6461081889226673298932241⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g187_4 n) :=
    cheap (x:=buyer187 n) low (g187_4_ticket n)
      (by unfold buyer187 g187_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g187_4 ⟨2869504306126326182943803,6461081889226673298932241⟩ ⟨3936219898664370621323,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g187_5 n) :=
    cheap (x:=buyer187 n) low (g187_5_ticket n)
      (by unfold buyer187 g187_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g187_5 ⟨106277937263938006775735,239299329230617529590083⟩ ⟨2869504306126326182943803,6461081889226673298932241⟩
    100 100 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b187 ⟨106277937263938006775735,239299329230617529590083⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b187) ⟨35425979087979335591915,79766443076872509863361⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b187 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer188 (n : ℕ) : ℕ := 11345830600999860042130+19147179916555230117888*n
private def b188 : Form := ⟨11345830600999860042130,19147179916555230117888⟩
private def g188_0 : Form := ⟨6417115572312813008282170516786,10829499463668506644817538711552⟩
private theorem g188_0_ticket (n : ℕ) : Ticket (value g188_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g188_1 : Form := ⟨158447298081797852056344725554,267395048485642139378210832384⟩
private theorem g188_1_ticket (n : ℕ) : Ticket (value g188_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g188_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:77667:17. -/
theorem pay188 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer188 n)) : Q P (buyer188 n) := by
  apply transfer inv low (by constructor <;> unfold buyer188 <;> omega) (by unfold buyer188; omega)
  intro budget
  have paid0 : Q P (value g188_0 n) :=
    cheap (x:=buyer188 n) low (g188_0_ticket n)
      (by unfold buyer188 g188_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g188_0 ⟨47266310482202598774755,79766443076872509863361⟩ ⟨47266310482202598774752,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g188_1 n) :=
    cheap (x:=buyer188 n) low (g188_1_ticket n)
      (by unfold buyer188 g188_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g188_1 ⟨47266310482202598774752,79766443076872509863361⟩ ⟨3828571149058410500755100,6461081889226673298932241⟩
    93 93 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b188 ⟨3828571149058410500755100,6461081889226673298932241⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b188) ⟨47266310482202598774755,79766443076872509863361⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b188 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1)).symm.trans hi.symm)


abbrev buyer189 (n : ℕ) : ℕ := 14337577462961614748050+19147179916555230117888*n
private def b189 : Form := ⟨14337577462961614748050,19147179916555230117888⟩
private def g189_0 : Form := ⟨14078515388039960367245070898,18801214346646712925030449152⟩
private theorem g189_0_ticket (n : ℕ) : Ticket (value g189_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_1 : Form := ⟨450512492417278731751825958194,601638859092694813600974372864⟩
private theorem g189_1_ticket (n : ℕ) : Ticket (value g189_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_2 : Form := ⟨8109224863511017171533360304690,10829499463668506644817538711552⟩
private theorem g189_2_ticket (n : ℕ) : Ticket (value g189_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_3 : Form := ⟨3848714144205424165395771936562,5139781972014545145880199036928⟩
private theorem g189_3_ticket (n : ℕ) : Ticket (value g189_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g189_4 : Form := ⟨8543051708060989283590824825394,11408855402054064613470328848384⟩
private theorem g189_4_ticket (n : ℕ) : Ticket (value g189_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g189_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:98147:17. -/
theorem pay189 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer189 n)) : Q P (buyer189 n) := by
  apply transfer inv low (by constructor <;> unfold buyer189 <;> omega) (by unfold buyer189; omega)
  intro budget
  have paid0 : Q P (value g189_0 n) :=
    cheap (x:=buyer189 n) low (g189_0_ticket n)
      (by unfold buyer189 g189_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g189_0 ⟨6636646356995992048991,8862938119652501095929⟩ ⟨179189451638891785322716,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g189_1 n) :=
    cheap (x:=buyer189 n) low (g189_1_ticket n)
      (by unfold buyer189 g189_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g189_1 ⟨59729817212963928440891,79766443076872509863361⟩ ⟨6636646356995992048991,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g189_2 n) :=
    cheap (x:=buyer189 n) low (g189_2_ticket n)
      (by unfold buyer189 g189_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g189_2 ⟨19909939070987976146966,26588814358957503287787⟩ ⟨59729817212963928440891,79766443076872509863361⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g189_3 n) :=
    cheap (x:=buyer189 n) low (g189_3_ticket n)
      (by unfold buyer189 g189_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g189_3 ⟨4838115194250078203712220,6461081889226673298932241⟩ ⟨19909939070987976146966,26588814358957503287787⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g189_4 n) :=
    cheap (x:=buyer189 n) low (g189_4_ticket n)
      (by unfold buyer189 g189_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g189_4 ⟨1612705064750026067904421,2153693963075557766310747⟩ ⟨4838115194250078203712220,6461081889226673298932241⟩
    100 100 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b189 ⟨1612705064750026067904421,2153693963075557766310747⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b189) ⟨179189451638891785322716,239299329230617529590083⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b189 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer190 (n : ℕ) : ℕ := 14786339492255877953938+19147179916555230117888*n
private def b190 : Form := ⟨14786339492255877953938,19147179916555230117888⟩
private def g190_0 : Form := ⟨4405223378273315711485348504882,5704427701027032306735164424192⟩
private theorem g190_0_ticket (n : ℕ) : Ticket (value g190_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_1 : Form := ⟨261345039287210868624769978930,338421858239640832650548084736⟩
private theorem g190_1_ticket (n : ℕ) : Ticket (value g190_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_2 : Form := ⟨4704210707169795635246871181618,6091593448313534987709865525248⟩
private theorem g190_2_ticket (n : ℕ) : Ticket (value g190_2 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_3 : Form := ⟨116153350794315941611033856818,150409714773173703400243593216⟩
private theorem g190_3_ticket (n : ℕ) : Ticket (value g190_3 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_4 : Form := ⟨1651958766852493391806541100850,2139160387885137115025686659072⟩
private theorem g190_4_ticket (n : ℕ) : Ticket (value g190_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_5 : Form := ⟨137663230571041115983871987506,178263365657094759585473888256⟩
private theorem g190_5_ticket (n : ℕ) : Ticket (value g190_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_6 : Form := ⟨3969177784174515067252339101490,5139781972014545145880199036928⟩
private theorem g190_6_ticket (n : ℕ) : Ticket (value g190_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g190_7 : Form := ⟨8810446756546631422969035657778,11408855402054064613470328848384⟩
private theorem g190_7_ticket (n : ℕ) : Ticket (value g190_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g190_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:101219:17. -/
theorem pay190 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer190 n)) : Q P (buyer190 n) := by
  apply transfer inv low (by constructor <;> unfold buyer190 <;> omega) (by unfold buyer190; omega)
  intro budget
  have paid0 : Q P (value g190_0 n) :=
    cheap (x:=buyer190 n) low (g190_0_ticket n)
      (by unfold buyer190 g190_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g190_0 ⟨6844371469175347543426,8862938119652501095929⟩ ⟨20533114407526042630276,26588814358957503287787⟩
    99 99 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g190_1 n) :=
    cheap (x:=buyer190 n) low (g190_1_ticket n)
      (by unfold buyer190 g190_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g190_1 ⟨6844371469175347543426,8862938119652501095929⟩ ⟨6844371469175347543406,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g190_2 n) :=
    cheap (x:=buyer190 n) low (g190_2_ticket n)
      (by unfold buyer190 g190_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g190_2 ⟨20533114407526042630207,26588814358957503287787⟩ ⟨6844371469175347543406,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g190_3 n) :=
    cheap (x:=buyer190 n) low (g190_3_ticket n)
      (by unfold buyer190 g190_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g190_3 ⟨760485718797260838164,984770902183611232881⟩ ⟨20533114407526042630207,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g190_4 n) :=
    cheap (x:=buyer190 n) low (g190_4_ticket n)
      (by unfold buyer190 g190_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g190_4 ⟨760485718797260838164,984770902183611232881⟩ ⟨61599343222578127890811,79766443076872509863361⟩
    96 96 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g190_5 n) :=
    cheap (x:=buyer190 n) low (g190_5_ticket n)
      (by unfold buyer190 g190_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g190_5 ⟨61599343222578127890818,79766443076872509863361⟩ ⟨61599343222578127890811,79766443076872509863361⟩
    94 94 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g190_6 n) :=
    cheap (x:=buyer190 n) low (g190_6_ticket n)
      (by unfold buyer190 g190_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g190_6 ⟨44905921209259455232403497,58149737003040059690390169⟩ ⟨61599343222578127890818,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g190_7 n) :=
    cheap (x:=buyer190 n) low (g190_7_ticket n)
      (by unfold buyer190 g190_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g190_7 ⟨4989546801028828359156986,6461081889226673298932241⟩ ⟨44905921209259455232403497,58149737003040059690390169⟩
    100 100 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b190 ⟨4989546801028828359156986,6461081889226673298932241⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b190) ⟨20533114407526042630276,26588814358957503287787⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b190 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer191 (n : ℕ) : ℕ := 14935926835353965689234+19147179916555230117888*n
private def b191 : Form := ⟨14935926835353965689234,19147179916555230117888⟩
private def g191_0 : Form := ⟨14666053336372670146152272434,18801214346646712925030449152⟩
private theorem g191_0_ticket (n : ℕ) : Ticket (value g191_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_1 : Form := ⟨6674683829531384102072167314226,8556641551540548460102746636288⟩
private theorem g191_1_ticket (n : ℕ) : Ticket (value g191_1 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_1) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_2 : Form := ⟨4009332330830878701205023249202,5139781972014545145880199036928⟩
private theorem g191_2_ticket (n : ℕ) : Ticket (value g191_2 n) := by
  let r := Row314JointInterior.b124416_42162[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_2) (r:=r) .b124416_42162Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_3 : Form := ⟨4009332330830878701204528156466,5139781972014545145880199036928⟩
private theorem g191_3_ticket (n : ℕ) : Ticket (value g191_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g191_4 : Form := ⟨8899578439375178802761772601906,11408855402054064613470328848384⟩
private theorem g191_4_ticket (n : ℕ) : Ticket (value g191_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g191_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:102243:17. -/
theorem pay191 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer191 n)) : Q P (buyer191 n) := by
  apply transfer inv low (by constructor <;> unfold buyer191 <;> omega) (by unfold buyer191; omega)
  intro budget
  have paid0 : Q P (value g191_0 n) :=
    cheap (x:=buyer191 n) low (g191_0_ticket n)
      (by unfold buyer191 g191_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g191_0 ⟨2304537724411710902747,2954312706550833698643⟩ ⟨560002667032045749367217,717897987691852588770249⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g191_1 n) :=
    cheap (x:=buyer191 n) low (g191_1_ticket n)
      (by unfold buyer191 g191_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g191_1 ⟨2304537724411710902747,2954312706550833698643⟩ ⟨560002667032045749367172,717897987691852588770249⟩
    98 98 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g191_2 n) :=
    cheap (x:=buyer191 n) low (g191_2_ticket n)
      (by unfold buyer191 g191_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g191_2 ⟨560002667032045749367172,717897987691852588770249⟩ ⟨6913613173235132708237,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g191_3 n) :=
    cheap (x:=buyer191 n) low (g191_3_ticket n)
      (by unfold buyer191 g191_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g191_3 ⟨15120072009865235232911558,19383245667680019896796723⟩ ⟨6913613173235132708237,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g191_4 n) :=
    cheap (x:=buyer191 n) low (g191_4_ticket n)
      (by unfold buyer191 g191_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g191_4 ⟨5040024003288411744304894,6461081889226673298932241⟩ ⟨15120072009865235232911558,19383245667680019896796723⟩
    100 100 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b191 ⟨5040024003288411744304894,6461081889226673298932241⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b191) ⟨560002667032045749367217,717897987691852588770249⟩
    55 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b191 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths23
