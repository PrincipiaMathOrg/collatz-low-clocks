import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths27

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


abbrev buyer216 (n : ℕ) : ℕ := 258435721150263851410+299174686196175470592*n
private def b216 : Form := ⟨258435721150263851410,299174686196175470592⟩
private def g216_0 : Form := ⟨253766111215948501070156338,293768974166354889453600768⟩
private theorem g216_0_ticket (n : ℕ) : Ticket (value g216_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_1 : Form := ⟨86618832628377088365404394034,100273143182115802266829062144⟩
private theorem g216_1_ticket (n : ℕ) : Ticket (value g216_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_2 : Form := ⟨14436472104729514727550904114,16712190530352633711138177024⟩
private theorem g216_2_ticket (n : ℕ) : Ticket (value g216_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_3 : Form := ⟨36542320015096584154113225778,42302732279955104081318510592⟩
private theorem g216_3_ticket (n : ℕ) : Ticket (value g216_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g216_4 : Form := ⟨7218236052364757363775451954,8356095265176316855569088512⟩
private theorem g216_4_ticket (n : ℕ) : Ticket (value g216_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g216_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3538:12. -/
theorem pay216 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer216 n)) : Q P (buyer216 n) := by
  apply transfer inv low (by constructor <;> unfold buyer216 <;> omega) (by unfold buyer216; omega)
  intro budget
  have paid0 : Q P (value g216_0 n) :=
    cheap (x:=buyer216 n) low (g216_0_ticket n)
      (by unfold buyer216 g216_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g216_0 ⟨94519278095583645868,109418989131512359209⟩ ⟨850673502860252812820,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g216_1 n) :=
    cheap (x:=buyer216 n) low (g216_1_ticket n)
      (by unfold buyer216 g216_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g216_1 ⟨283557834286750937603,328256967394537077627⟩ ⟨94519278095583645868,109418989131512359209⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g216_2 n) :=
    cheap (x:=buyer216 n) low (g216_2_ticket n)
      (by unfold buyer216 g216_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g216_2 ⟨283557834286750937603,328256967394537077627⟩ ⟨16743806556798356114473835,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g216_3 n) :=
    cheap (x:=buyer216 n) low (g216_3_ticket n)
      (by unfold buyer216 g216_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g216_3 ⟨16743806556798356114473835,19383245667680019896796723⟩ ⟨1860422950755372901608206,2153693963075557766310747⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g216_4 n) :=
    cheap (x:=buyer216 n) low (g216_4_ticket n)
      (by unfold buyer216 g216_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g216_4 ⟨22968184577226825946097,26588814358957503287787⟩ ⟨1860422950755372901608206,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b216 ⟨22968184577226825946097,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b216) ⟨850673502860252812820,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b216 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer217 (n : ℕ) : ℕ := 276549813478547913106+299174686196175470592*n
private def b217 : Form := ⟨276549813478547913106,299174686196175470592⟩
private def g217_0 : Form := ⟨271552904573677019767542322,293768974166354889453600768⟩
private theorem g217_0_ticket (n : ℕ) : Ticket (value g217_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_1 : Form := ⟨29327713693957118134951121458,31727049209966328060988882944⟩
private theorem g217_1_ticket (n : ℕ) : Ticket (value g217_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_2 : Form := ⟨15448343015746959346779973426,16712190530352633711138177024⟩
private theorem g217_2_ticket (n : ℕ) : Ticket (value g217_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_3 : Form := ⟨39103618258609490846536807474,42302732279955104081318510592⟩
private theorem g217_3_ticket (n : ℕ) : Ticket (value g217_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g217_4 : Form := ⟨7724171507873479673389986610,8356095265176316855569088512⟩
private theorem g217_4_ticket (n : ℕ) : Ticket (value g217_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g217_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3786:12. -/
theorem pay217 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer217 n)) : Q P (buyer217 n) := by
  apply transfer inv low (by constructor <;> unfold buyer217 <;> omega) (by unfold buyer217; omega)
  intro budget
  have paid0 : Q P (value g217_0 n) :=
    cheap (x:=buyer217 n) low (g217_0_ticket n)
      (by unfold buyer217 g217_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g217_0 ⟨33714751984385227748,36472996377170786403⟩ ⟨2730894910735203447554,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g217_1 n) :=
    cheap (x:=buyer217 n) low (g217_1_ticket n)
      (by unfold buyer217 g217_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g217_1 ⟨33714751984385227748,36472996377170786403⟩ ⟨303432767859467049725,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g217_2 n) :=
    cheap (x:=buyer217 n) low (g217_2_ticket n)
      (by unfold buyer217 g217_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g217_2 ⟨303432767859467049725,328256967394537077627⟩ ⟨663607463308654437746767,717897987691852588770249⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g217_3 n) :=
    cheap (x:=buyer217 n) low (g217_3_ticket n)
      (by unfold buyer217 g217_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g217_3 ⟨663607463308654437746767,717897987691852588770249⟩ ⟨5972467169777889939720899,6461081889226673298932241⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g217_4 n) :=
    cheap (x:=buyer217 n) low (g217_4_ticket n)
      (by unfold buyer217 g217_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g217_4 ⟨2730894910735203447553,2954312706550833698643⟩ ⟨5972467169777889939720899,6461081889226673298932241⟩
    88 88 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b217 ⟨2730894910735203447553,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b217) ⟨2730894910735203447554,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b217 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer218 (n : ℕ) : ℕ := 284073005050375567762+299174686196175470592*n
private def b218 : Form := ⟨284073005050375567762,299174686196175470592⟩
private def g218_0 : Form := ⟨13389127751635729999002823474,14100910759985034693772836864⟩
private theorem g218_0_ticket (n : ℕ) : Ticket (value g218_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_1 : Form := ⟨26778255503271459997937444146,28201821519970069387545673728⟩
private theorem g218_1_ticket (n : ℕ) : Ticket (value g218_1 n) := by
  let donor := Row314JointCheap.book729_13[0]'(by decide +kernel)
  let origin := Row314FootRank.b243_212[29]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g218_1) (g:=donor) (e:=origin)
    .of729_13 (List.getElem_mem (by decide +kernel))
    .of243_212 (List.getElem_mem (by decide +kernel))
    ⟨44336344638254013322,46693320936577302528⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g218_2 : Form := ⟨3177302776999494521237312050,3346212221363636162682421248⟩
private theorem g218_2_ticket (n : ℕ) : Ticket (value g218_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_3 : Form := ⟨160669533019628759989942559026,169210929119820416325274042368⟩
private theorem g218_3_ticket (n : ℕ) : Ticket (value g218_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g218_4 : Form := ⟨31737191707580989627647002674,33424381060705267422276354048⟩
private theorem g218_4_ticket (n : ℕ) : Ticket (value g218_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g218_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3889:12. -/
theorem pay218 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer218 n)) : Q P (buyer218 n) := by
  apply transfer inv low (by constructor <;> unfold buyer218 <;> omega) (by unfold buyer218; omega)
  intro budget
  have paid0 : Q P (value g218_0 n) :=
    cheap (x:=buyer218 n) low (g218_0_ticket n)
      (by unfold buyer218 g218_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g218_0 ⟨311687276561038660808,328256967394537077627⟩ ⟨935061829683115982435,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g218_1 n) :=
    cheap (x:=buyer218 n) low (g218_1_ticket n)
      (by unfold buyer218 g218_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g218_1 ⟨311687276561038660808,328256967394537077627⟩ ⟨2805185489049347947256,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g218_2 n) :=
    cheap (x:=buyer218 n) low (g218_2_ticket n)
      (by unfold buyer218 g218_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g218_2 ⟨2805185489049347947256,2954312706550833698643⟩ ⟨11543973205964394845,12157665459056928801⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g218_3 n) :=
    cheap (x:=buyer218 n) low (g218_3_ticket n)
      (by unfold buyer218 g218_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g218_3 ⟨11543973205964394845,12157665459056928801⟩ ⟨2805185489049347947297,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g218_4 n) :=
    cheap (x:=buyer218 n) low (g218_4_ticket n)
      (by unfold buyer218 g218_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g218_4 ⟨2805185489049347947297,2954312706550833698643⟩ ⟨227220024612997183731209,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b218 ⟨227220024612997183731209,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b218) ⟨935061829683115982435,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b218 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer219 (n : ℕ) : ℕ := 294736946501704087954+299174686196175470592*n
private def b219 : Form := ⟨294736946501704087954,299174686196175470592⟩
private def g219_0 : Form := ⟨289411418872364121201611314,293768974166354889453600768⟩
private theorem g219_0_ticket (n : ℕ) : Ticket (value g219_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_1 : Form := ⟨74089323231325215027663865906,75204857386586851700121796608⟩
private theorem g219_1_ticket (n : ℕ) : Ticket (value g219_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_2 : Form := ⟨3472937026468369452181375282,3525227689996258673443209216⟩
private theorem g219_2_ticket (n : ℕ) : Ticket (value g219_2 n) := by
  let r := Row314JointInterior.b124416_6322[19]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_2) (r:=r) .b124416_6322Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_3 : Form := ⟨24696441077108404993293152818,25068285795528950566707265536⟩
private theorem g219_3_ticket (n : ℕ) : Ticket (value g219_3 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_3) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_4 : Form := ⟨976763538694228908440756530,991470287811447751905902592⟩
private theorem g219_4_ticket (n : ℕ) : Ticket (value g219_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_5 : Form := ⟨868234256617092363060498226,881306922499064668360802304⟩
private theorem g219_5_ticket (n : ℕ) : Ticket (value g219_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_6 : Form := ⟨81396961557852409062789682,82622523984287312658825216⟩
private theorem g219_6_ticket (n : ℕ) : Ticket (value g219_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_7 : Form := ⟨49392882154216810002802053682,50136571591057901133414531072⟩
private theorem g219_7_ticket (n : ℕ) : Ticket (value g219_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_8 : Form := ⟨166700977270481733814036799794,169210929119820416325274042368⟩
private theorem g219_8_ticket (n : ℕ) : Ticket (value g219_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g219_9 : Form := ⟨32928588102811206679319939122,33424381060705267422276354048⟩
private theorem g219_9_ticket (n : ℕ) : Ticket (value g219_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g219_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4035:12. -/
theorem pay219 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer219 n)) : Q P (buyer219 n) := by
  apply transfer inv low (by constructor <;> unfold buyer219 <;> omega) (by unfold buyer219; omega)
  intro budget
  have paid0 : Q P (value g219_0 n) :=
    cheap (x:=buyer219 n) low (g219_0_ticket n)
      (by unfold buyer219 g219_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g219_0 ⟨970163526880090406258,984770902183611232881⟩ ⟨323387842293363468755,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g219_1 n) :=
    cheap (x:=buyer219 n) low (g219_1_ticket n)
      (by unfold buyer219 g219_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g219_1 ⟨970163526880090406258,984770902183611232881⟩ ⟨11977327492346795140,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g219_2 n) :=
    cheap (x:=buyer219 n) low (g219_2_ticket n)
      (by unfold buyer219 g219_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g219_2 ⟨11977327492346795140,12157665459056928801⟩ ⟨970163526880090405625,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g219_3 n) :=
    cheap (x:=buyer219 n) low (g219_3_ticket n)
      (by unfold buyer219 g219_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g219_3 ⟨11977327492346795132,12157665459056928801⟩ ⟨970163526880090405625,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g219_4 n) :=
    cheap (x:=buyer219 n) low (g219_4_ticket n)
      (by unfold buyer219 g219_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g219_4 ⟨11977327492346795132,12157665459056928801⟩ ⟨35931982477040385395,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g219_5 n) :=
    cheap (x:=buyer219 n) low (g219_5_ticket n)
      (by unfold buyer219 g219_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g219_5 ⟨35931982477040385395,36472996377170786403⟩ ⟨1330814165816310571,1350851717672992089⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g219_6 n) :=
    cheap (x:=buyer219 n) low (g219_6_ticket n)
      (by unfold buyer219 g219_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g219_6 ⟨1330814165816310571,1350851717672992089⟩ ⟨107795947431121156217,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g219_7 n) :=
    cheap (x:=buyer219 n) low (g219_7_ticket n)
      (by unfold buyer219 g219_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g219_7 ⟨35931982477040385418,36472996377170786403⟩ ⟨107795947431121156217,109418989131512359209⟩
    89 89 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g219_8 n) :=
    cheap (x:=buyer219 n) low (g219_8_ticket n)
      (by unfold buyer219 g219_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g219_8 ⟨35931982477040385418,36472996377170786403⟩ ⟨2910490580640271218782,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g219_9 n) :=
    cheap (x:=buyer219 n) low (g219_9_ticket n)
      (by unfold buyer219 g219_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g219_9 ⟨2910490580640271218782,2954312706550833698643⟩ ⟨78583245677287322907161,79766443076872509863361⟩
    90 90 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b219 ⟨78583245677287322907161,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b219) ⟨323387842293363468755,328256967394537077627⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b219 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer220 (n : ℕ) : ℕ := 24267253390269086098+598349372392350941184*n
private def b220 : Form := ⟨24267253390269086098,598349372392350941184⟩
private def g220_0 : Form := ⟨23828774502732247264432690,587537948332709778907201536⟩
private theorem g220_0_ticket (n : ℕ) : Ticket (value g220_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_1 : Form := ⟨6100166272699455299746138162,150409714773173703400243593216⟩
private theorem g220_1_ticket (n : ℕ) : Ticket (value g220_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_2 : Form := ⟨1628547807421107024067109170,40154546656363633952189054976⟩
private theorem g220_2_ticket (n : ℕ) : Ticket (value g220_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_3 : Form := ⟨1286753823147541352349321010,31727049209966328060988882944⟩
private theorem g220_3_ticket (n : ℕ) : Ticket (value g220_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_4 : Form := ⟨2711185010088646799773955890,66848762121410534844552708096⟩
private theorem g220_4_ticket (n : ℕ) : Ticket (value g220_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_5 : Form := ⟨11580784408327872170162260018,285543442889696952548899946496⟩
private theorem g220_5_ticket (n : ℕ) : Ticket (value g220_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_6 : Form := ⟨2287562352262295737319928370,56403643039940138775091347456⟩
private theorem g220_6_ticket (n : ℕ) : Ticket (value g220_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_7 : Form := ⟨5422370020177293599573163826,133697524242821069689105416192⟩
private theorem g220_7_ticket (n : ℕ) : Ticket (value g220_7 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_8 : Form := ⟨85880450781972440720754994,2117524921331676009197469696⟩
private theorem g220_8_ticket (n : ℕ) : Ticket (value g220_8 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_8) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_9 : Form := ⟨6956316513339767698380765490,171519518627865756744995045376⟩
private theorem g220_9_ticket (n : ℕ) : Ticket (value g220_9 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_491[12]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g220_9) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of729_491 (List.getElem_mem (by decide +kernel))
    ⟨184279455432355872746,4543715546604414959616⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g220_10 : Form := ⟨6514191229684428096064966450,160618186625454535808756219904⟩
private theorem g220_10_ticket (n : ℕ) : Ticket (value g220_10 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_10) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g220_11 : Form := ⟨14459653387139449599610884658,356526731314189519170947776512⟩
private theorem g220_11_ticket (n : ℕ) : Ticket (value g220_11 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g220_11) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:332:13. -/
theorem pay220 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer220 n)) : Q P (buyer220 n) := by
  apply transfer inv low (by constructor <;> unfold buyer220 <;> omega) (by unfold buyer220; omega)
  intro budget
  have paid0 : Q P (value g220_0 n) :=
    cheap (x:=buyer220 n) low (g220_0_ticket n)
      (by unfold buyer220 g220_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g220_0 ⟨13313116671343502147,328256967394537077627⟩ ⟨13313116671343502144,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g220_1 n) :=
    cheap (x:=buyer220 n) low (g220_1_ticket n)
      (by unfold buyer220 g220_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g220_1 ⟨13313116671343502147,328256967394537077627⟩ ⟨164359465078314842,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g220_2 n) :=
    cheap (x:=buyer220 n) low (g220_2_ticket n)
      (by unfold buyer220 g220_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g220_2 ⟨359454150126274557851,8862938119652501095929⟩ ⟨164359465078314842,4052555153018976267⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g220_3 n) :=
    cheap (x:=buyer220 n) low (g220_3_ticket n)
      (by unfold buyer220 g220_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g220_3 ⟨4437705557114500715,109418989131512359209⟩ ⟨359454150126274557851,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g220_4 n) :=
    cheap (x:=buyer220 n) low (g220_4_ticket n)
      (by unfold buyer220 g220_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g220_4 ⟨4437705557114500715,109418989131512359209⟩ ⟨119818050042091519277,2954312706550833698643⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g220_5 n) :=
    cheap (x:=buyer220 n) low (g220_5_ticket n)
      (by unfold buyer220 g220_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g220_5 ⟨13313116671343502143,328256967394537077627⟩ ⟨119818050042091519277,2954312706550833698643⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g220_6 n) :=
    cheap (x:=buyer220 n) low (g220_6_ticket n)
      (by unfold buyer220 g220_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g220_6 ⟨63676224332419159094180546,1570042899082081611640534563⟩ ⟨13313116671343502143,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g220_7 n) :=
    cheap (x:=buyer220 n) low (g220_7_ticket n)
      (by unfold buyer220 g220_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g220_7 ⟨359454150126274557860,8862938119652501095929⟩ ⟨63676224332419159094180546,1570042899082081611640534563⟩
    92 92 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g220_8 n) :=
    cheap (x:=buyer220 n) low (g220_8_ticket n)
      (by unfold buyer220 g220_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g220_8 ⟨359454150126274557860,8862938119652501095929⟩ ⟨87347358480684717556010,2153693963075557766310747⟩
    67 67 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g220_9 n) :=
    cheap (x:=buyer220 n) low (g220_9_ticket n)
      (by unfold buyer220 g220_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g220_9 ⟨39939350014030506428,984770902183611232881⟩ ⟨87347358480684717556010,2153693963075557766310747⟩
    67 67 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g220_10 n) :=
    cheap (x:=buyer220 n) low (g220_10_ticket n)
      (by unfold buyer220 g220_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g220_10 ⟨262042075442054152664540,6461081889226673298932241⟩ ⟨39939350014030506428,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g220_11 n) :=
    cheap (x:=buyer220 n) low (g220_11_ticket n)
      (by unfold buyer220 g220_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g220_11 ⟨9705262053409413062885,239299329230617529590083⟩ ⟨262042075442054152664540,6461081889226673298932241⟩
    95 95 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b220 ⟨9705262053409413062885,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b220) ⟨13313116671343502144,328256967394537077627⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b220 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.symm.trans (edge10.symm.trans (edge11.symm)))))))))))).symm.trans hi.symm)


abbrev buyer221 (n : ℕ) : ℕ := 25289823118478670226+598349372392350941184*n
private def b221 : Form := ⟨25289823118478670226,598349372392350941184⟩
private def g221_0 : Form := ⟨7151865890731892807402299186,169210929119820416325274042368⟩
private theorem g221_0_ticket (n : ℕ) : Ticket (value g221_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_1 : Form := ⟨16091698254146758816647185458,380724590519595936731866595328⟩
private theorem g221_1_ticket (n : ℕ) : Ticket (value g221_1 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_1) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g221_2 : Form := ⟨25428856500380063315119608370,601638859092694813600974372864⟩
private theorem g221_2_ticket (n : ℕ) : Ticket (value g221_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g221_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:346:13. -/
theorem pay221 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer221 n)) : Q P (buyer221 n) := by
  apply transfer inv low (by constructor <;> unfold buyer221 <;> omega) (by unfold buyer221; omega)
  intro budget
  have paid0 : Q P (value g221_0 n) :=
    cheap (x:=buyer221 n) low (g221_0_ticket n)
      (by unfold buyer221 g221_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g221_0 ⟨4624700899868550157,109418989131512359209⟩ ⟨1123802318668057688069,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g221_1 n) :=
    cheap (x:=buyer221 n) low (g221_1_ticket n)
      (by unfold buyer221 g221_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g221_1 ⟨4624700899868550157,109418989131512359209⟩ ⟨374600772889352562683,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g221_2 n) :=
    cheap (x:=buyer221 n) low (g221_2_ticket n)
      (by unfold buyer221 g221_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g221_2 ⟨10114220868012519192551,239299329230617529590083⟩ ⟨374600772889352562683,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b221 ⟨10114220868012519192551,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b221) ⟨1123802318668057688069,26588814358957503287787⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b221 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer222 (n : ℕ) : ℕ := 53337449949370120594+598349372392350941184*n
private def b222 : Form := ⟨53337449949370120594,598349372392350941184⟩
private def g222_0 : Form := ⟨52373709004248176464269874,587537948332709778907201536⟩
private theorem g222_0_ticket (n : ℕ) : Ticket (value g222_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g222_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g222_1 : Form := ⟨3972642816322232051434785586,44565841414273689896368472064⟩
private theorem g222_1_ticket (n : ℕ) : Ticket (value g222_1 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g222_1) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g222_2 : Form := ⟨2979482112241674038860474162,33424381060705267422276354048⟩
private theorem g222_2_ticket (n : ℕ) : Ticket (value g222_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g222_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g222_3 : Form := ⟨7541814096611737410865574962,84605464559910208162637021184⟩
private theorem g222_3_ticket (n : ℕ) : Ticket (value g222_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g222_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g222_4 : Form := ⟨1489741056120837019430236978,16712190530352633711138177024⟩
private theorem g222_4_ticket (n : ℕ) : Ticket (value g222_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g222_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:730:13. -/
theorem pay222 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer222 n)) : Q P (buyer222 n) := by
  apply transfer inv low (by constructor <;> unfold buyer222 <;> omega) (by unfold buyer222; omega)
  intro budget
  have paid0 : Q P (value g222_0 n) :=
    cheap (x:=buyer222 n) low (g222_0_ticket n)
      (by unfold buyer222 g222_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g222_0 ⟨29261148046224575984,328256967394537077627⟩ ⟨263350332416021183855,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g222_1 n) :=
    cheap (x:=buyer222 n) low (g222_1_ticket n)
      (by unfold buyer222 g222_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g222_1 ⟨9753716015408191994,109418989131512359209⟩ ⟨29261148046224575984,328256967394537077627⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g222_2 n) :=
    cheap (x:=buyer222 n) low (g222_2_ticket n)
      (by unfold buyer222 g222_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g222_2 ⟨9753716015408191994,109418989131512359209⟩ ⟨575947176993838329047837,6461081889226673298932241⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g222_3 n) :=
    cheap (x:=buyer222 n) low (g222_3_ticket n)
      (by unfold buyer222 g222_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g222_3 ⟨575947176993838329047837,6461081889226673298932241⟩ ⟨575947176993838329047836,6461081889226673298932241⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g222_4 n) :=
    cheap (x:=buyer222 n) low (g222_4_ticket n)
      (by unfold buyer222 g222_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g222_4 ⟨21331376925697715892086,239299329230617529590083⟩ ⟨575947176993838329047836,6461081889226673298932241⟩
    89 89 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b222 ⟨21331376925697715892086,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b222) ⟨263350332416021183855,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b222 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer223 (n : ℕ) : ℕ := 84891030134123002258+598349372392350941184*n
private def b223 : Form := ⟨84891030134123002258,598349372392350941184⟩
private def g223_0 : Form := ⟨83357155498355918711329330,587537948332709778907201536⟩
private theorem g223_0_ticket (n : ℕ) : Ticket (value g223_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_1 : Form := ⟨21339431807579115190151678002,150409714773173703400243593216⟩
private theorem g223_1_ticket (n : ℕ) : Ticket (value g223_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_2 : Form := ⟨5696940596090762319515951410,40154546656363633952189054976⟩
private theorem g223_2_ticket (n : ℕ) : Ticket (value g223_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_3 : Form := ⟨9002572793822439220941066034,63454098419932656121977765888⟩
private theorem g223_3_ticket (n : ℕ) : Ticket (value g223_3 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g223_3) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨79495578287464064323,560319851238927630336⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g223_4 : Form := ⟨187553599871300817104537650,1321960383748597002541203456⟩
private theorem g223_4_ticket (n : ℕ) : Ticket (value g223_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_5 : Form := ⟨1125321599227804902633542194,7931762302491582015247220736⟩
private theorem g223_5_ticket (n : ℕ) : Ticket (value g223_5 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_5) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g223_6 : Form := ⟨1185523989309950843932510258,8356095265176316855569088512⟩
private theorem g223_6_ticket (n : ℕ) : Ticket (value g223_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g223_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1162:13. -/
theorem pay223 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer223 n)) : Q P (buyer223 n) := by
  apply transfer inv low (by constructor <;> unfold buyer223 <;> omega) (by unfold buyer223; omega)
  intro budget
  have paid0 : Q P (value g223_0 n) :=
    cheap (x:=buyer223 n) low (g223_0_ticket n)
      (by unfold buyer223 g223_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g223_0 ⟨574957704458899595,4052555153018976267⟩ ⟨1257432499651613414042,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g223_1 n) :=
    cheap (x:=buyer223 n) low (g223_1_ticket n)
      (by unfold buyer223 g223_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g223_1 ⟨574957704458899595,4052555153018976267⟩ ⟨5174619340130096357,36472996377170786403⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g223_2 n) :=
    cheap (x:=buyer223 n) low (g223_2_ticket n)
      (by unfold buyer223 g223_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g223_2 ⟨419144166550537804669,2954312706550833698643⟩ ⟨5174619340130096357,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g223_3 n) :=
    cheap (x:=buyer223 n) low (g223_3_ticket n)
      (by unfold buyer223 g223_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g223_3 ⟨419144166550537804669,2954312706550833698643⟩ ⟨139714722183512601557,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g223_4 n) :=
    cheap (x:=buyer223 n) low (g223_4_ticket n)
      (by unfold buyer223 g223_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g223_4 ⟨1257432499651613414021,8862938119652501095929⟩ ⟨139714722183512601557,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g223_5 n) :=
    cheap (x:=buyer223 n) low (g223_5_ticket n)
      (by unfold buyer223 g223_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g223_5 ⟨1257432499651613414021,8862938119652501095929⟩ ⟨419144166550537804676,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g223_6 n) :=
    cheap (x:=buyer223 n) low (g223_6_ticket n)
      (by unfold buyer223 g223_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g223_6 ⟨419144166550537804676,2954312706550833698643⟩ ⟨11316892496864520726359,79766443076872509863361⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b223 ⟨11316892496864520726359,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b223) ⟨1257432499651613414042,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b223 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths27
