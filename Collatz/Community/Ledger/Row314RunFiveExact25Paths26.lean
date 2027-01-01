import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths26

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


abbrev buyer208 (n : ℕ) : ℕ := 173854596488356821394+299174686196175470592*n
private def b208 : Form := ⟨173854596488356821394,299174686196175470592⟩
private def g208_0 : Form := ⟨170713261585909691991233074,293768974166354889453600768⟩
private theorem g208_0_ticket (n : ℕ) : Ticket (value g208_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_1 : Form := ⟨43702594965992881149807036466,75204857386586851700121796608⟩
private theorem g208_1_ticket (n : ℕ) : Ticket (value g208_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_2 : Form := ⟨98330838673483982586791178802,169210929119820416325274042368⟩
private theorem g208_2_ticket (n : ℕ) : Ticket (value g208_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_3 : Form := ⟨19688373795676526176584220210,33880398741306816147159515136⟩
private theorem g208_3_ticket (n : ℕ) : Ticket (value g208_3 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g208_3) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨347709192976713642836,598349372392350941184⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g208_4 : Form := ⟨98330838673483982587149718066,169210929119820416325274042368⟩
private theorem g208_4_ticket (n : ℕ) : Ticket (value g208_4 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_4) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_5 : Form := ⟨46668737886048062048254021426,80309093312727267904378109952⟩
private theorem g208_5_ticket (n : ℕ) : Ticket (value g208_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g208_6 : Form := ⟨103591336215686829392347828786,178263365657094759585473888256⟩
private theorem g208_6_ticket (n : ℕ) : Ticket (value g208_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g208_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2380:12. -/
theorem pay208 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer208 n)) : Q P (buyer208 n) := by
  apply transfer inv low (by constructor <;> unfold buyer208 <;> omega) (by unfold buyer208; omega)
  intro budget
  have paid0 : Q P (value g208_0 n) :=
    cheap (x:=buyer208 n) low (g208_0_ticket n)
      (by unfold buyer208 g208_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g208_0 ⟨21194968559995060345,36472996377170786403⟩ ⟨572264151119866629305,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g208_1 n) :=
    cheap (x:=buyer208 n) low (g208_1_ticket n)
      (by unfold buyer208 g208_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g208_1 ⟨21194968559995060345,36472996377170786403⟩ ⟨2354996506666117817,4052555153018976267⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g208_2 n) :=
    cheap (x:=buyer208 n) low (g208_2_ticket n)
      (by unfold buyer208 g208_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g208_2 ⟨190754717039955543098,328256967394537077627⟩ ⟨2354996506666117817,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g208_3 n) :=
    cheap (x:=buyer208 n) low (g208_3_ticket n)
      (by unfold buyer208 g208_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g208_3 ⟨190754717039955543098,328256967394537077627⟩ ⟨572264151119866629293,984770902183611232881⟩
    71 71 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g208_4 n) :=
    cheap (x:=buyer208 n) low (g208_4_ticket n)
      (by unfold buyer208 g208_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g208_4 ⟨572264151119866629296,984770902183611232881⟩ ⟨572264151119866629293,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g208_5 n) :=
    cheap (x:=buyer208 n) low (g208_5_ticket n)
      (by unfold buyer208 g208_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g208_5 ⟨417180566166382772755022,717897987691852588770249⟩ ⟨572264151119866629296,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g208_6 n) :=
    cheap (x:=buyer208 n) low (g208_6_ticket n)
      (by unfold buyer208 g208_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g208_6 ⟨15451132080236398991201,26588814358957503287787⟩ ⟨417180566166382772755022,717897987691852588770249⟩
    94 94 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b208 ⟨15451132080236398991201,26588814358957503287787⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b208) ⟨572264151119866629305,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b208 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer209 (n : ℕ) : ℕ := 174877166216566405522+299174686196175470592*n
private def b209 : Form := ⟨174877166216566405522,299174686196175470592⟩
private def g209_0 : Form := ⟨171717354759329850304795186,293768974166354889453600768⟩
private theorem g209_0_ticket (n : ℕ) : Ticket (value g209_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g209_1 : Form := ⟨43959642818388441678078937138,75204857386586851700121796608⟩
private theorem g209_1_ticket (n : ℕ) : Ticket (value g209_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g209_2 : Form := ⟨98909196341373993775088945458,169210929119820416325274042368⟩
private theorem g209_2_ticket (n : ℕ) : Ticket (value g209_2 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_2) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g209_3 : Form := ⟨46943231857331797827224063794,80309093312727267904378109952⟩
private theorem g209_3_ticket (n : ℕ) : Ticket (value g209_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g209_4 : Form := ⟨104200634828772602496399741490,178263365657094759585473888256⟩
private theorem g209_4_ticket (n : ℕ) : Ticket (value g209_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g209_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2394:12. -/
theorem pay209 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer209 n)) : Q P (buyer209 n) := by
  apply transfer inv low (by constructor <;> unfold buyer209 <;> omega) (by unfold buyer209; omega)
  intro budget
  have paid0 : Q P (value g209_0 n) :=
    cheap (x:=buyer209 n) low (g209_0_ticket n)
      (by unfold buyer209 g209_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g209_0 ⟨21319632121831093306,36472996377170786403⟩ ⟨1726890201868318557781,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g209_1 n) :=
    cheap (x:=buyer209 n) low (g209_1_ticket n)
      (by unfold buyer209 g209_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g209_1 ⟨21319632121831093306,36472996377170786403⟩ ⟨7106544040610364436,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g209_2 n) :=
    cheap (x:=buyer209 n) low (g209_2_ticket n)
      (by unfold buyer209 g209_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g209_2 ⟨7106544040610364436,12157665459056928801⟩ ⟨63958896365493279917,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g209_3 n) :=
    cheap (x:=buyer209 n) low (g209_3_ticket n)
      (by unfold buyer209 g209_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g209_3 ⟨419634319054001409533045,717897987691852588770249⟩ ⟨63958896365493279917,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g209_4 n) :=
    cheap (x:=buyer209 n) low (g209_4_ticket n)
      (by unfold buyer209 g209_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g209_4 ⟨139878106351333803180143,239299329230617529590083⟩ ⟨419634319054001409533045,717897987691852588770249⟩
    94 94 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b209 ⟨139878106351333803180143,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b209) ⟨1726890201868318557781,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b209 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer210 (n : ℕ) : ℕ := 183642049601219983762+299174686196175470592*n
private def b210 : Form := ⟨183642049601219983762,299174686196175470592⟩
private def g210_0 : Form := ⟨180323867674359778706756146,293768974166354889453600768⟩
private theorem g210_0_ticket (n : ℕ) : Ticket (value g210_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g210_1 : Form := ⟨49296037325478104504110141234,80309093312727267904378109952⟩
private theorem g210_1_ticket (n : ℕ) : Ticket (value g210_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g210_2 : Form := ⟨109423194369507800531130421810,178263365657094759585473888256⟩
private theorem g210_2_ticket (n : ℕ) : Ticket (value g210_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g210_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2514:12. -/
theorem pay210 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer210 n)) : Q P (buyer210 n) := by
  apply transfer inv low (by constructor <;> unfold buyer210 <;> omega) (by unfold buyer210; omega)
  intro budget
  have paid0 : Q P (value g210_0 n) :=
    cheap (x:=buyer210 n) low (g210_0_ticket n)
      (by unfold buyer210 g210_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g210_0 ⟨67164530812705556066,109418989131512359209⟩ ⟨201493592438116668200,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g210_1 n) :=
    cheap (x:=buyer210 n) low (g210_1_ticket n)
      (by unfold buyer210 g210_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g210_1 ⟨146888828887387051114892,239299329230617529590083⟩ ⟨67164530812705556066,109418989131512359209⟩
    77 77 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g210_2 n) :=
    cheap (x:=buyer210 n) low (g210_2_ticket n)
      (by unfold buyer210 g210_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g210_2 ⟨48962942962462350372451,79766443076872509863361⟩ ⟨146888828887387051114892,239299329230617529590083⟩
    94 94 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b210 ⟨48962942962462350372451,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b210) ⟨201493592438116668200,328256967394537077627⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b210 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer211 (n : ℕ) : ℕ := 193429502714083146130+299174686196175470592*n
private def b211 : Form := ⟨193429502714083146130,299174686196175470592⟩
private def g211_0 : Form := ⟨189934473762809865422279218,293768974166354889453600768⟩
private theorem g211_0_ticket (n : ℕ) : Ticket (value g211_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_1 : Form := ⟨86441289392496578751855216946,133697524242821069689105416192⟩
private theorem g211_1_ticket (n : ℕ) : Ticket (value g211_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_2 : Form := ⟨18233709481229747080473195058,28201821519970069387545673728⟩
private theorem g211_2_ticket (n : ℕ) : Ticket (value g211_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_3 : Form := ⟨43220644696248289375936462642,66848762121410534844552708096⟩
private theorem g211_3_ticket (n : ℕ) : Ticket (value g211_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_4 : Form := ⟨20512923166383465465662706226,31727049209966328060988882944⟩
private theorem g211_4_ticket (n : ℕ) : Ticket (value g211_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_5 : Form := ⟨184616308497451189191099680818,285543442889696952548899946496⟩
private theorem g211_5_ticket (n : ℕ) : Ticket (value g211_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_6 : Form := ⟨10805161174062072344027227954,16712190530352633711138177024⟩
private theorem g211_6_ticket (n : ℕ) : Ticket (value g211_6 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_7 : Form := ⟨27350564221844620620818920498,42302732279955104081318510592⟩
private theorem g211_7_ticket (n : ℕ) : Ticket (value g211_7 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_7) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g211_8 : Form := ⟨5402580587031036172013613874,8356095265176316855569088512⟩
private theorem g211_8_ticket (n : ℕ) : Ticket (value g211_8 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g211_8) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2648:12. -/
theorem pay211 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer211 n)) : Q P (buyer211 n) := by
  apply transfer inv low (by constructor <;> unfold buyer211 <;> omega) (by unfold buyer211; omega)
  intro budget
  have paid0 : Q P (value g211_0 n) :=
    cheap (x:=buyer211 n) low (g211_0_ticket n)
      (by unfold buyer211 g211_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g211_0 ⟨23581385315141977034,36472996377170786403⟩ ⟨212232467836277793298,328256967394537077627⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g211_1 n) :=
    cheap (x:=buyer211 n) low (g211_1_ticket n)
      (by unfold buyer211 g211_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g211_1 ⟨23581385315141977034,36472996377170786403⟩ ⟨70744155945425931098,109418989131512359209⟩
    92 92 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g211_2 n) :=
    cheap (x:=buyer211 n) low (g211_2_ticket n)
      (by unfold buyer211 g211_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g211_2 ⟨4177371664421455805381749,6461081889226673298932241⟩ ⟨70744155945425931098,109418989131512359209⟩
    85 85 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g211_3 n) :=
    cheap (x:=buyer211 n) low (g211_3_ticket n)
      (by unfold buyer211 g211_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g211_3 ⟨636697403508833379890,984770902183611232881⟩ ⟨4177371664421455805381749,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g211_4 n) :=
    cheap (x:=buyer211 n) low (g211_4_ticket n)
      (by unfold buyer211 g211_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g211_4 ⟨636697403508833379890,984770902183611232881⟩ ⟨636697403508833379883,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g211_5 n) :=
    cheap (x:=buyer211 n) low (g211_5_ticket n)
      (by unfold buyer211 g211_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g211_5 ⟨636697403508833379883,984770902183611232881⟩ ⟨636697403508833379884,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g211_6 n) :=
    cheap (x:=buyer211 n) low (g211_6_ticket n)
      (by unfold buyer211 g211_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g211_6 ⟨636697403508833379884,984770902183611232881⟩ ⟨12532114993264367416195252,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g211_7 n) :=
    cheap (x:=buyer211 n) low (g211_7_ticket n)
      (by unfold buyer211 g211_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g211_7 ⟨12532114993264367416195252,19383245667680019896796723⟩ ⟨4177371664421455805398421,6461081889226673298932241⟩
    84 84 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g211_8 n) :=
    cheap (x:=buyer211 n) low (g211_8_ticket n)
      (by unfold buyer211 g211_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g211_8 ⟨1910092210526500139678,2954312706550833698643⟩ ⟨4177371664421455805398421,6461081889226673298932241⟩
    88 88 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b211 ⟨1910092210526500139678,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b211) ⟨212232467836277793298,328256967394537077627⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b211 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer212 (n : ℕ) : ℕ := 211251432262878755218+299174686196175470592*n
private def b212 : Form := ⟨211251432262878755218,299174686196175470592⟩
private def g212_0 : Form := ⟨207434383356704053172933170,293768974166354889453600768⟩
private theorem g212_0_ticket (n : ℕ) : Ticket (value g212_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_1 : Form := ⟨53103202139316237612322261042,75204857386586851700121796608⟩
private theorem g212_1_ticket (n : ℕ) : Ticket (value g212_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_2 : Form := ⟨67208740207572113228819538226,95181147629898984182966648832⟩
private theorem g212_2_ticket (n : ℕ) : Ticket (value g212_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_3 : Form := ⟨13275800534829059403226375474,18801214346646712925030449152⟩
private theorem g212_3_ticket (n : ℕ) : Ticket (value g212_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_4 : Form := ⟨393801212153742850950156082,557702036893939360447070208⟩
private theorem g212_4_ticket (n : ℕ) : Ticket (value g212_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_5 : Form := ⟨50406555155679084921673369906,71385860722424238137224986624⟩
private theorem g212_5_ticket (n : ℕ) : Ticket (value g212_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g212_6 : Form := ⟨2950177896628679867386431538,4178047632588158427784544256⟩
private theorem g212_6_ticket (n : ℕ) : Ticket (value g212_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g212_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2892:12. -/
theorem pay212 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer212 n)) : Q P (buyer212 n) := by
  apply transfer inv low (by constructor <;> unfold buyer212 <;> omega) (by unfold buyer212; omega)
  intro budget
  have paid0 : Q P (value g212_0 n) :=
    cheap (x:=buyer212 n) low (g212_0_ticket n)
      (by unfold buyer212 g212_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g212_0 ⟨77262279321424225936,109418989131512359209⟩ ⟨6258244625035362300734,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g212_1 n) :=
    cheap (x:=buyer212 n) low (g212_1_ticket n)
      (by unfold buyer212 g212_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g212_1 ⟨77262279321424225936,109418989131512359209⟩ ⟨2861565900793489850,4052555153018976267⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g212_2 n) :=
    cheap (x:=buyer212 n) low (g212_2_ticket n)
      (by unfold buyer212 g212_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g212_2 ⟨231786837964272677804,328256967394537077627⟩ ⟨2861565900793489850,4052555153018976267⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g212_3 n) :=
    cheap (x:=buyer212 n) low (g212_3_ticket n)
      (by unfold buyer212 g212_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g212_3 ⟨231786837964272677804,328256967394537077627⟩ ⟨6258244625035362300694,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g212_4 n) :=
    cheap (x:=buyer212 n) low (g212_4_ticket n)
      (by unfold buyer212 g212_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g212_4 ⟨6258244625035362300698,8862938119652501095929⟩ ⟨6258244625035362300694,8862938119652501095929⟩
    73 73 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g212_5 n) :=
    cheap (x:=buyer212 n) low (g212_5_ticket n)
      (by unfold buyer212 g212_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g212_5 ⟨6258244625035362300698,8862938119652501095929⟩ ⟨695360513892818033411,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g212_6 n) :=
    cheap (x:=buyer212 n) low (g212_6_ticket n)
      (by unfold buyer212 g212_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g212_6 ⟨695360513892818033411,984770902183611232881⟩ ⟨56324201625318260706524,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b212 ⟨56324201625318260706524,79766443076872509863361⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b212) ⟨6258244625035362300734,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b212 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer213 (n : ℕ) : ℕ := 211689676432111434130+299174686196175470592*n
private def b213 : Form := ⟨211689676432111434130,299174686196175470592⟩
private def g213_0 : Form := ⟨207864709002455549593031218,293768974166354889453600768⟩
private theorem g213_0_ticket (n : ℕ) : Ticket (value g213_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g213_1 : Form := ⟨70951154006171494261212353074,100273143182115802266829062144⟩
private theorem g213_1_ticket (n : ℕ) : Ticket (value g213_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g213_2 : Form := ⟨11825192334361915710185563954,16712190530352633711138177024⟩
private theorem g213_2_ticket (n : ℕ) : Ticket (value g213_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g213_3 : Form := ⟨5912596167180957855092781874,8356095265176316855569088512⟩
private theorem g213_3_ticket (n : ℕ) : Ticket (value g213_3 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g213_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2898:12. -/
theorem pay213 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer213 n)) : Q P (buyer213 n) := by
  apply transfer inv low (by constructor <;> unfold buyer213 <;> omega) (by unfold buyer213; omega)
  intro budget
  have paid0 : Q P (value g213_0 n) :=
    cheap (x:=buyer213 n) low (g213_0_ticket n)
      (by unfold buyer213 g213_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g213_0 ⟨25807520347928279914,36472996377170786403⟩ ⟨2090409148182190673044,2954312706550833698643⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g213_1 n) :=
    cheap (x:=buyer213 n) low (g213_1_ticket n)
      (by unfold buyer213 g213_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g213_1 ⟨696803049394063557671,984770902183611232881⟩ ⟨25807520347928279914,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g213_2 n) :=
    cheap (x:=buyer213 n) low (g213_2_ticket n)
      (by unfold buyer213 g213_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g213_2 ⟨696803049394063557671,984770902183611232881⟩ ⟨1523908269024817000622150,2153693963075557766310747⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g213_3 n) :=
    cheap (x:=buyer213 n) low (g213_3_ticket n)
      (by unfold buyer213 g213_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g213_3 ⟨169323141002757444516422,239299329230617529590083⟩ ⟨1523908269024817000622150,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b213 ⟨169323141002757444516422,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b213) ⟨2090409148182190673044,2954312706550833698643⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b213 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer214 (n : ℕ) : ℕ := 234478373232210737554+299174686196175470592*n
private def b214 : Form := ⟨234478373232210737554,299174686196175470592⟩
private def g214_0 : Form := ⟨230241642581533363438129714,293768974166354889453600768⟩
private theorem g214_0_ticket (n : ℕ) : Ticket (value g214_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_1 : Form := ⟨58941860500872541040212576306,75204857386586851700121796608⟩
private theorem g214_1_ticket (n : ℕ) : Ticket (value g214_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_2 : Form := ⟨26196382444832240462203483954,33424381060705267422276354048⟩
private theorem g214_2_ticket (n : ℕ) : Ticket (value g214_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_3 : Form := ⟨2183031870402686705177186098,2785365088392105618523029504⟩
private theorem g214_3_ticket (n : ℕ) : Ticket (value g214_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_4 : Form := ⟨13098191222416120231151167282,16712190530352633711138177024⟩
private theorem g214_4_ticket (n : ℕ) : Ticket (value g214_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_5 : Form := ⟨33154796531740804335101391922,42302732279955104081318510592⟩
private theorem g214_5_ticket (n : ℕ) : Ticket (value g214_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g214_6 : Form := ⟨6549095611208060115575583538,8356095265176316855569088512⟩
private theorem g214_6_ticket (n : ℕ) : Ticket (value g214_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g214_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3210:12. -/
theorem pay214 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer214 n)) : Q P (buyer214 n) := by
  apply transfer inv low (by constructor <;> unfold buyer214 <;> omega) (by unfold buyer214; omega)
  intro budget
  have paid0 : Q P (value g214_0 n) :=
    cheap (x:=buyer214 n) low (g214_0_ticket n)
      (by unfold buyer214 g214_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g214_0 ⟨9528578956281861971,12157665459056928801⟩ ⟨6946334059129477376048,8862938119652501095929⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g214_1 n) :=
    cheap (x:=buyer214 n) low (g214_1_ticket n)
      (by unfold buyer214 g214_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g214_1 ⟨9528578956281861971,12157665459056928801⟩ ⟨28585736868845585915,36472996377170786403⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g214_2 n) :=
    cheap (x:=buyer214 n) low (g214_2_ticket n)
      (by unfold buyer214 g214_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g214_2 ⟨28585736868845585915,36472996377170786403⟩ ⟨257271631819610273183,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g214_3 n) :=
    cheap (x:=buyer214 n) low (g214_3_ticket n)
      (by unfold buyer214 g214_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g214_3 ⟨2315444686376492458649,2954312706550833698643⟩ ⟨257271631819610273183,328256967394537077627⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g214_4 n) :=
    cheap (x:=buyer214 n) low (g214_4_ticket n)
      (by unfold buyer214 g214_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g214_4 ⟨2315444686376492458649,2954312706550833698643⟩ ⟨5063877529105389007058554,6461081889226673298932241⟩
    89 89 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g214_5 n) :=
    cheap (x:=buyer214 n) low (g214_5_ticket n)
      (by unfold buyer214 g214_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g214_5 ⟨5063877529105389007058554,6461081889226673298932241⟩ ⟨1687959176368463002352852,2153693963075557766310747⟩
    84 84 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g214_6 n) :=
    cheap (x:=buyer214 n) low (g214_6_ticket n)
      (by unfold buyer214 g214_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g214_6 ⟨6946334059129477376044,8862938119652501095929⟩ ⟨1687959176368463002352852,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b214 ⟨6946334059129477376044,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b214) ⟨6946334059129477376048,8862938119652501095929⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b214 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer215 (n : ℕ) : ℕ := 248648268037400689042+299174686196175470592*n
private def b215 : Form := ⟨248648268037400689042,299174686196175470592⟩
private def g215_0 : Form := ⟨244155505127498414354633266,293768974166354889453600768⟩
private theorem g215_0_ticket (n : ℕ) : Ticket (value g215_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_1 : Form := ⟨62503809312639594074837485618,75204857386586851700121796608⟩
private theorem g215_1_ticket (n : ℕ) : Ticket (value g215_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_2 : Form := ⟨16686502803557469756138004786,20077273328181816976094527488⟩
private theorem g215_2_ticket (n : ℕ) : Ticket (value g215_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_3 : Form := ⟨13184397276884914375220152114,15863524604983164030494441472⟩
private theorem g215_3_ticket (n : ℕ) : Ticket (value g215_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_4 : Form := ⟨27779470805617597366481221426,33424381060705267422276354048⟩
private theorem g215_4_ticket (n : ℕ) : Ticket (value g215_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_5 : Form := ⟨118659575491964229375999739954,142771721444848476274449973248⟩
private theorem g215_5_ticket (n : ℕ) : Ticket (value g215_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_6 : Form := ⟨23438928492239847777979183666,28201821519970069387545673728⟩
private theorem g215_6_ticket (n : ℕ) : Ticket (value g215_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_7 : Form := ⟨55558941611235194732987694898,66848762121410534844552708096⟩
private theorem g215_7_ticket (n : ℕ) : Ticket (value g215_7 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_7) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_8 : Form := ⟨88994681618973172032477106738,107078791083636357205837479936⟩
private theorem g215_8_ticket (n : ℕ) : Ticket (value g215_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_9 : Form := ⟨112633893924012920853602173234,135521594965227264588638060544⟩
private theorem g215_9_ticket (n : ℕ) : Ticket (value g215_9 n) := by
  let r := Row314JointInterior.b41472_29874[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_9) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_10 : Form := ⟨118659575491964229376634388274,142771721444848476274449973248⟩
private theorem g215_10_ticket (n : ℕ) : Ticket (value g215_10 n) := by
  let r := Row314JointInterior.b41472_29874[9]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_10) (r:=r) .b41472_29874Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_11 : Form := ⟨187511427937918782224968637746,225614572159760555100365389824⟩
private theorem g215_11_ticket (n : ℕ) : Ticket (value g215_11 n) := by
  let r := Row314JointInterior.b41472_31204[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_11) (r:=r) .b41472_31204Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_12 : Form := ⟨28158473481003230213374098994,33880398741306816147159515136⟩
private theorem g215_12_ticket (n : ℕ) : Ticket (value g215_12 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g215_12) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨497296536074801378132,598349372392350941184⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g215_13 : Form := ⟨140633570953439086668468228658,169210929119820416325274042368⟩
private theorem g215_13_ticket (n : ℕ) : Ticket (value g215_13 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_13) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_14 : Form := ⟨66746011214229879024348548914,80309093312727267904378109952⟩
private theorem g215_14_ticket (n : ℕ) : Ticket (value g215_14 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_14) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g215_15 : Form := ⟨148157177629960519288716300850,178263365657094759585473888256⟩
private theorem g215_15_ticket (n : ℕ) : Ticket (value g215_15 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g215_15) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3404:12. -/
theorem pay215 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer215 n)) : Q P (buyer215 n) := by
  apply transfer inv low (by constructor <;> unfold buyer215 <;> omega) (by unfold buyer215; omega)
  intro budget
  have paid0 : Q P (value g215_0 n) :=
    cheap (x:=buyer215 n) low (g215_0_ticket n)
      (by unfold buyer215 g215_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g215_0 ⟨30313217654287756946,36472996377170786403⟩ ⟨818456876665769437525,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g215_1 n) :=
    cheap (x:=buyer215 n) low (g215_1_ticket n)
      (by unfold buyer215 g215_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g215_1 ⟨30313217654287756946,36472996377170786403⟩ ⟨10104405884762585651,12157665459056928801⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g215_2 n) :=
    cheap (x:=buyer215 n) low (g215_2_ticket n)
      (by unfold buyer215 g215_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g215_2 ⟨7366111889991924937648,8862938119652501095929⟩ ⟨10104405884762585651,12157665459056928801⟩
    75 75 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g215_3 n) :=
    cheap (x:=buyer215 n) low (g215_3_ticket n)
      (by unfold buyer215 g215_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g215_3 ⟨90939652962863270836,109418989131512359209⟩ ⟨7366111889991924937648,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g215_4 n) :=
    cheap (x:=buyer215 n) low (g215_4_ticket n)
      (by unfold buyer215 g215_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g215_4 ⟨90939652962863270836,109418989131512359209⟩ ⟨272818958888589812504,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g215_5 n) :=
    cheap (x:=buyer215 n) low (g215_5_ticket n)
      (by unfold buyer215 g215_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g215_5 ⟨30313217654287756945,36472996377170786403⟩ ⟨272818958888589812504,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g215_6 n) :=
    cheap (x:=buyer215 n) low (g215_6_ticket n)
      (by unfold buyer215 g215_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g215_6 ⟨434961540992133175639587338,523347633027360537213511521⟩ ⟨30313217654287756945,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g215_7 n) :=
    cheap (x:=buyer215 n) low (g215_7_ticket n)
      (by unfold buyer215 g215_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g215_7 ⟨272818958888589812506,328256967394537077627⟩ ⟨434961540992133175639587338,523347633027360537213511521⟩
    91 91 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g215_8 n) :=
    cheap (x:=buyer215 n) low (g215_8_ticket n)
      (by unfold buyer215 g215_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g215_8 ⟨272818958888589812506,328256967394537077627⟩ ⟨22098335669975774812877,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g215_9 n) :=
    cheap (x:=buyer215 n) low (g215_9_ticket n)
      (by unfold buyer215 g215_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g215_9 ⟨22098335669975774812877,26588814358957503287787⟩ ⟨144987180330711058547280254,174449211009120179071170507⟩
    73 73 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g215_10 n) :=
    cheap (x:=buyer215 n) low (g215_10_ticket n)
      (by unfold buyer215 g215_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g215_10 ⟨2455370629997308312546,2954312706550833698643⟩ ⟨144987180330711058547280254,174449211009120179071170507⟩
    81 81 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g215_11 n) :=
    cheap (x:=buyer215 n) low (g215_11_ticket n)
      (by unfold buyer215 g215_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g215_11 ⟨2455370629997308312546,2954312706550833698643⟩ ⟨2455370629997308312544,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g215_12 n) :=
    cheap (x:=buyer215 n) low (g215_12_ticket n)
      (by unfold buyer215 g215_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g215_12 ⟨2455370629997308312544,2954312706550833698643⟩ ⟨2455370629997308312540,2954312706550833698643⟩
    71 71 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g215_13 n) :=
    cheap (x:=buyer215 n) low (g215_13_ticket n)
      (by unfold buyer215 g215_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g215_13 ⟨818456876665769437516,984770902183611232881⟩ ⟨2455370629997308312540,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid13
  have paid14 : Q P (value g215_14 n) :=
    cheap (x:=buyer215 n) low (g215_14_ticket n)
      (by unfold buyer215 g215_14 value; norm_num <;> omega) budget
  have edge14 := Row314DyadicAnchor.align inv g215_14 ⟨1789965189268037759842753,2153693963075557766310747⟩ ⟨818456876665769437516,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid14
  have paid15 : Q P (value g215_15 n) :=
    cheap (x:=buyer215 n) low (g215_15_ticket n)
      (by unfold buyer215 g215_15 value; norm_num <;> omega) budget
  have edge15 := Row314DyadicAnchor.align inv g215_15 ⟨198885021029781973318331,239299329230617529590083⟩ ⟨1789965189268037759842753,2153693963075557766310747⟩
    94 94 0 0 n (by decide +kernel) paid15
  have lo := Row314DyadicAnchor.contact inv b215 ⟨198885021029781973318331,239299329230617529590083⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b215) ⟨818456876665769437525,984770902183611232881⟩
    49 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b215 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.trans (edge9.trans (edge10.symm.trans (edge11.trans (edge12.trans (edge13.symm.trans (edge14.symm.trans (edge15.symm)))))))))))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths26
