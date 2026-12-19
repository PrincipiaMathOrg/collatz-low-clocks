import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths33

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


abbrev buyer264 (n : ℕ) : ℕ := 982415088722649414034+2393397489569403764736*n
private def b264 : Form := ⟨982415088722649414034,2393397489569403764736⟩
private def g264_0 : Form := ⟨277823254463257129077713706802,676843716479281665301096169472⟩
private theorem g264_0_ticket (n : ℕ) : Ticket (value g264_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g264_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g264_1 : Form := ⟨3090410652217322495967867442,7528977498068181366035447808⟩
private theorem g264_1_ticket (n : ℕ) : Ticket (value g264_1 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g264_1) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g264_2 : Form := ⟨610451486857742715252912178,1487205431717171627858853888⟩
private theorem g264_2_ticket (n : ℕ) : Ticket (value g264_2 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g264_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g264_3 : Form := ⟨13719666887074426127286143026,33424381060705267422276354048⟩
private theorem g264_3_ticket (n : ℕ) : Ticket (value g264_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g264_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:13450:15. -/
theorem pay264 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer264 n)) : Q P (buyer264 n) := by
  apply transfer inv low (by constructor <;> unfold buyer264 <;> omega) (by unfold buyer264; omega)
  intro budget
  have paid0 : Q P (value g264_0 n) :=
    cheap (x:=buyer264 n) low (g264_0_ticket n)
      (by unfold buyer264 g264_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g264_0 ⟨3637959919782591264488,8862938119652501095929⟩ ⟨3637959919782591264484,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g264_1 n) :=
    cheap (x:=buyer264 n) low (g264_1_ticket n)
      (by unfold buyer264 g264_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g264_1 ⟨294674753502389892420277,717897987691852588770249⟩ ⟨3637959919782591264488,8862938119652501095929⟩
    72 72 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g264_2 n) :=
    cheap (x:=buyer264 n) low (g264_2_ticket n)
      (by unfold buyer264 g264_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g264_2 ⟨404217768864732362720,984770902183611232881⟩ ⟨294674753502389892420277,717897987691852588770249⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g264_3 n) :=
    cheap (x:=buyer264 n) low (g264_3_ticket n)
      (by unfold buyer264 g264_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g264_3 ⟨404217768864732362720,984770902183611232881⟩ ⟨10913879759347773793450,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b264 ⟨10913879759347773793450,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b264) ⟨3637959919782591264484,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b264 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer265 (n : ℕ) : ℕ := 1155521535569557584274+2393397489569403764736*n
private def b265 : Form := ⟨1155521535569557584274,2393397489569403764736⟩
private def g265_0 : Form := ⟨326777099923947361828067647282,676843716479281665301096169472⟩
private theorem g265_0_ticket (n : ℕ) : Ticket (value g265_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g265_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g265_1 : Form := ⟨3634956449044153240520602162,7528977498068181366035447808⟩
private theorem g265_1_ticket (n : ℕ) : Ticket (value g265_1 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g265_1) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g265_2 : Form := ⟨718016088700079652448514098,1487205431717171627858853888⟩
private theorem g265_2_ticket (n : ℕ) : Ticket (value g265_2 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g265_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g265_3 : Form := ⟨653554199847894723654455169586,1353687432958563330602192338944⟩
private theorem g265_3_ticket (n : ℕ) : Ticket (value g265_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g265_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g265_4 : Form := ⟨310182950318434409859494694706,642472746501818143235024879616⟩
private theorem g265_4_ticket (n : ℕ) : Ticket (value g265_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g265_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g265_5 : Form := ⟨688518004778029009282184024626,1426106925256758076683791106048⟩
private theorem g265_5_ticket (n : ℕ) : Ticket (value g265_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g265_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:15820:15. -/
theorem pay265 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer265 n)) : Q P (buyer265 n) := by
  apply transfer inv low (by constructor <;> unfold buyer265 <;> omega) (by unfold buyer265; omega)
  intro budget
  have paid0 : Q P (value g265_0 n) :=
    cheap (x:=buyer265 n) low (g265_0_ticket n)
      (by unfold buyer265 g265_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g265_0 ⟨158480986412910041135,328256967394537077627⟩ ⟨1426328877716190370199,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g265_1 n) :=
    cheap (x:=buyer265 n) low (g265_1_ticket n)
      (by unfold buyer265 g265_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g265_1 ⟨1039793751855102779865704,2153693963075557766310747⟩ ⟨158480986412910041135,328256967394537077627⟩
    72 72 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g265_2 n) :=
    cheap (x:=buyer265 n) low (g265_2_ticket n)
      (by unfold buyer265 g265_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g265_2 ⟨475442959238730123398,984770902183611232881⟩ ⟨1039793751855102779865704,2153693963075557766310747⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g265_3 n) :=
    cheap (x:=buyer265 n) low (g265_3_ticket n)
      (by unfold buyer265 g265_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g265_3 ⟨38510879698337139995264,79766443076872509863361⟩ ⟨475442959238730123398,984770902183611232881⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g265_4 n) :=
    cheap (x:=buyer265 n) low (g265_4_ticket n)
      (by unfold buyer265 g265_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g265_4 ⟨1039793751855102779871527,2153693963075557766310747⟩ ⟨38510879698337139995264,79766443076872509863361⟩
    80 80 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g265_5 n) :=
    cheap (x:=buyer265 n) low (g265_5_ticket n)
      (by unfold buyer265 g265_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g265_5 ⟨1426328877716190370198,2954312706550833698643⟩ ⟨1039793751855102779871527,2153693963075557766310747⟩
    97 97 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b265 ⟨1426328877716190370198,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b265) ⟨1426328877716190370199,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b265 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer266 (n : ℕ) : ℕ := 1206796103369781016978+2393397489569403764736*n
private def b266 : Form := ⟨1206796103369781016978,2393397489569403764736⟩
private def g266_0 : Form := ⟨341277352883189785199691472690,676843716479281665301096169472⟩
private theorem g266_0_ticket (n : ℕ) : Ticket (value g266_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g266_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g266_1 : Form := ⟨682554705766379570399412035890,1353687432958563330602192338944⟩
private theorem g266_1_ticket (n : ℕ) : Ticket (value g266_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g266_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g266_2 : Form := ⟨1213430588029119236265481114162,2406555436370779254403897491456⟩
private theorem g266_2_ticket (n : ℕ) : Ticket (value g266_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g266_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:16522:15. -/
theorem pay266 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer266 n)) : Q P (buyer266 n) := by
  apply transfer inv low (by constructor <;> unfold buyer266 <;> omega) (by unfold buyer266; omega)
  intro budget
  have paid0 : Q P (value g266_0 n) :=
    cheap (x:=buyer266 n) low (g266_0_ticket n)
      (by unfold buyer266 g266_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g266_0 ⟨1489620122833337747410,2954312706550833698643⟩ ⟨496540040944445915803,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g266_1 n) :=
    cheap (x:=buyer266 n) low (g266_1_ticket n)
      (by unfold buyer266 g266_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g266_1 ⟨1489620122833337747410,2954312706550833698643⟩ ⟨4468860368500013242226,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g266_2 n) :=
    cheap (x:=buyer266 n) low (g266_2_ticket n)
      (by unfold buyer266 g266_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g266_2 ⟨40219743316500119180042,79766443076872509863361⟩ ⟨4468860368500013242226,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b266 ⟨40219743316500119180042,79766443076872509863361⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b266) ⟨496540040944445915803,984770902183611232881⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b266 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer267 (n : ℕ) : ℕ := 1287433030508593936786+2393397489569403764736*n
private def b267 : Form := ⟨1287433030508593936786,2393397489569403764736⟩
private def g267_0 : Form := ⟨1264170727440462095460373042,2350151793330839115628806144⟩
private theorem g267_0_ticket (n : ℕ) : Ticket (value g267_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g267_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g267_1 : Form := ⟨323627706224758296437906868274,601638859092694813600974372864⟩
private theorem g267_1_ticket (n : ℕ) : Ticket (value g267_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g267_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g267_2 : Form := ⟨86398168153509081336708407602,160618186625454535808756219904⟩
private theorem g267_2_ticket (n : ℕ) : Ticket (value g267_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g267_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g267_3 : Form := ⟨68265219281784953154930100018,126908196839865312243955531776⟩
private theorem g267_3_ticket (n : ℕ) : Ticket (value g267_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g267_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g267_4 : Form := ⟨970883118674274889315809851698,1804916577278084440802923118592⟩
private theorem g267_4_ticket (n : ℕ) : Ticket (value g267_4 n) := by
  let r := Row314JointInterior.b41472_6834[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g267_4) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g267_5 : Form := ⟨287669072199785152389869592370,534790096971284278756421664768⟩
private theorem g267_5_ticket (n : ℕ) : Ticket (value g267_5 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g267_5) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g267_6 : Form := ⟨1294510824899033185754674926130,2406555436370779254403897491456⟩
private theorem g267_6_ticket (n : ℕ) : Ticket (value g267_6 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g267_6) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:17626:15. -/
theorem pay267 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer267 n)) : Q P (buyer267 n) := by
  apply transfer inv low (by constructor <;> unfold buyer267 <;> omega) (by unfold buyer267; omega)
  intro budget
  have paid0 : Q P (value g267_0 n) :=
    cheap (x:=buyer267 n) low (g267_0_ticket n)
      (by unfold buyer267 g267_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g267_0 ⟨1589155072419278921825,2954312706550833698643⟩ ⟨1589155072419278921827,2954312706550833698643⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g267_1 n) :=
    cheap (x:=buyer267 n) low (g267_1_ticket n)
      (by unfold buyer267 g267_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g267_1 ⟨1589155072419278921825,2954312706550833698643⟩ ⟨58857595274788108217,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g267_2 n) :=
    cheap (x:=buyer267 n) low (g267_2_ticket n)
      (by unfold buyer267 g267_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g267_2 ⟨4767465217257836765470,8862938119652501095929⟩ ⟨58857595274788108217,109418989131512359209⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g267_3 n) :=
    cheap (x:=buyer267 n) low (g267_3_ticket n)
      (by unfold buyer267 g267_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g267_3 ⟨14302395651773510296427,26588814358957503287787⟩ ⟨4767465217257836765470,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g267_4 n) :=
    cheap (x:=buyer267 n) low (g267_4_ticket n)
      (by unfold buyer267 g267_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g267_4 ⟨1158494047793654334010577,2153693963075557766310747⟩ ⟨14302395651773510296427,26588814358957503287787⟩
    91 91 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g267_5 n) :=
    cheap (x:=buyer267 n) low (g267_5_ticket n)
      (by unfold buyer267 g267_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g267_5 ⟨14302395651773510296433,26588814358957503287787⟩ ⟨1158494047793654334010577,2153693963075557766310747⟩
    94 94 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g267_6 n) :=
    cheap (x:=buyer267 n) low (g267_6_ticket n)
      (by unfold buyer267 g267_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g267_6 ⟨128721560865961592667908,239299329230617529590083⟩ ⟨14302395651773510296433,26588814358957503287787⟩
    93 93 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b267 ⟨128721560865961592667908,239299329230617529590083⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b267) ⟨1589155072419278921827,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b267 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer268 (n : ℕ) : ℕ := 1505970789565956487570+2393397489569403764736*n
private def b268 : Form := ⟨1505970789565956487570,2393397489569403764736⟩
private def g268_0 : Form := ⟨425882817443099993362328493874,676843716479281665301096169472⟩
private theorem g268_0_ticket (n : ℕ) : Ticket (value g268_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g268_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g268_1 : Form := ⟨958236339246974985065231123506,1522898362078383746927466381312⟩
private theorem g268_1_ticket (n : ℕ) : Ticket (value g268_1 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g268_1) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g268_2 : Form := ⟨404255955619817571823656357682,642472746501818143235024879616⟩
private theorem g268_2_ticket (n : ℕ) : Ticket (value g268_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g268_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g268_3 : Form := ⟨897333343748424677370832392754,1426106925256758076683791106048⟩
private theorem g268_3_ticket (n : ℕ) : Ticket (value g268_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g268_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:20618:15. -/
theorem pay268 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer268 n)) : Q P (buyer268 n) := by
  apply transfer inv low (by constructor <;> unfold buyer268 <;> omega) (by unfold buyer268; omega)
  intro budget
  have paid0 : Q P (value g268_0 n) :=
    cheap (x:=buyer268 n) low (g268_0_ticket n)
      (by unfold buyer268 g268_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g268_0 ⟨1858909211152191959741,2954312706550833698643⟩ ⟨5576727633456575879219,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g268_1 n) :=
    cheap (x:=buyer268 n) low (g268_1_ticket n)
      (by unfold buyer268 g268_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g268_1 ⟨1858909211152191959741,2954312706550833698643⟩ ⟨619636403717397319913,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g268_2 n) :=
    cheap (x:=buyer268 n) low (g268_2_ticket n)
      (by unfold buyer268 g268_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g268_2 ⟨451714938309982646215712,717897987691852588770249⟩ ⟨619636403717397319913,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g268_3 n) :=
    cheap (x:=buyer268 n) low (g268_3_ticket n)
      (by unfold buyer268 g268_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g268_3 ⟨5576727633456575879218,8862938119652501095929⟩ ⟨451714938309982646215712,717897987691852588770249⟩
    97 97 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b268 ⟨5576727633456575879218,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b268) ⟨5576727633456575879219,8862938119652501095929⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b268 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer269 (n : ℕ) : ℕ := 1529928137484009601426+2393397489569403764736*n
private def b269 : Form := ⟨1529928137484009601426,2393397489569403764736⟩
private def g269_0 : Form := ⟨1502284251422956781247959602,2350151793330839115628806144⟩
private theorem g269_0_ticket (n : ℕ) : Ticket (value g269_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g269_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g269_1 : Form := ⟨512779691152369247999427908146,802185145456926418134632497152⟩
private theorem g269_1_ticket (n : ℕ) : Ticket (value g269_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g269_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g269_2 : Form := ⟨85463281858728207999888156466,133697524242821069689105416192⟩
private theorem g269_2_ticket (n : ℕ) : Ticket (value g269_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g269_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g269_3 : Form := ⟨216328932204905776499716895794,338421858239640832650548084736⟩
private theorem g269_3_ticket (n : ℕ) : Ticket (value g269_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g269_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g269_4 : Form := ⟨42731640929364103999944078130,66848762121410534844552708096⟩
private theorem g269_4_ticket (n : ℕ) : Ticket (value g269_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g269_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:20946:15. -/
theorem pay269 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer269 n)) : Q P (buyer269 n) := by
  apply transfer inv low (by constructor <;> unfold buyer269 <;> omega) (by unfold buyer269; omega)
  intro budget
  have paid0 : Q P (value g269_0 n) :=
    cheap (x:=buyer269 n) low (g269_0_ticket n)
      (by unfold buyer269 g269_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g269_0 ⟨209831243214191689691,328256967394537077627⟩ ⟨629493729642575069071,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g269_1 n) :=
    cheap (x:=buyer269 n) low (g269_1_ticket n)
      (by unfold buyer269 g269_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g269_1 ⟨5665443566783175621623,8862938119652501095929⟩ ⟨209831243214191689691,328256967394537077627⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g269_2 n) :=
    cheap (x:=buyer269 n) low (g269_2_ticket n)
      (by unfold buyer269 g269_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g269_2 ⟨5665443566783175621623,8862938119652501095929⟩ ⟨12390325080554805084482489,19383245667680019896796723⟩
    92 92 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g269_3 n) :=
    cheap (x:=buyer269 n) low (g269_3_ticket n)
      (by unfold buyer269 g269_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g269_3 ⟨12390325080554805084482489,19383245667680019896796723⟩ ⟨4130108360184935028160831,6461081889226673298932241⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g269_4 n) :=
    cheap (x:=buyer269 n) low (g269_4_ticket n)
      (by unfold buyer269 g269_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g269_4 ⟨4130108360184935028170456,6461081889226673298932241⟩ ⟨4130108360184935028160831,6461081889226673298932241⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b269 ⟨4130108360184935028170456,6461081889226673298932241⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b269) ⟨629493729642575069071,984770902183611232881⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b269 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer270 (n : ℕ) : ℕ := 1885782402900944877970+2393397489569403764736*n
private def b270 : Form := ⟨1885782402900944877970,2393397489569403764736⟩
private def g270_0 : Form := ⟨533292098622673499818801274674,676843716479281665301096169472⟩
private theorem g270_0_ticket (n : ℕ) : Ticket (value g270_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g270_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g270_1 : Form := ⟨474037420997931999838964847154,601638859092694813600974372864⟩
private theorem g270_1_ticket (n : ℕ) : Ticket (value g270_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g270_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g270_2 : Form := ⟨1896149683991727999355649298994,2406555436370779254403897491456⟩
private theorem g270_2_ticket (n : ℕ) : Ticket (value g270_2 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g270_2) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:25818:15. -/
theorem pay270 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer270 n)) : Q P (buyer270 n) := by
  apply transfer inv low (by constructor <;> unfold buyer270 <;> omega) (by unfold buyer270; omega)
  intro budget
  have paid0 : Q P (value g270_0 n) :=
    cheap (x:=buyer270 n) low (g270_0_ticket n)
      (by unfold buyer270 g270_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g270_0 ⟨775911083018995782163,984770902183611232881⟩ ⟨2327733249056987346488,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g270_1 n) :=
    cheap (x:=buyer270 n) low (g270_1_ticket n)
      (by unfold buyer270 g270_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g270_1 ⟨6983199747170962039460,8862938119652501095929⟩ ⟨775911083018995782163,984770902183611232881⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g270_2 n) :=
    cheap (x:=buyer270 n) low (g270_2_ticket n)
      (by unfold buyer270 g270_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g270_2 ⟨1696917538562543775588860,2153693963075557766310747⟩ ⟨6983199747170962039460,8862938119652501095929⟩
    93 93 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b270 ⟨1696917538562543775588860,2153693963075557766310747⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b270) ⟨2327733249056987346488,2954312706550833698643⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b270 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer271 (n : ℕ) : ℕ := 2053045594158083996050+2393397489569403764736*n
private def b271 : Form := ⟨2053045594158083996050,2393397489569403764736⟩
private def g271_0 : Form := ⟨580593493603677986315978710834,676843716479281665301096169472⟩
private theorem g271_0_ticket (n : ℕ) : Ticket (value g271_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g271_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g271_1 : Form := ⟨1161186987207355972631986512178,1353687432958563330602192338944⟩
private theorem g271_1_ticket (n : ℕ) : Ticket (value g271_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g271_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g271_2 : Form := ⟨72574186700459748289500536626,84605464559910208162637021184⟩
private theorem g271_2_ticket (n : ℕ) : Ticket (value g271_2 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g271_2) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:28108:15. -/
theorem pay271 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer271 n)) : Q P (buyer271 n) := by
  apply transfer inv low (by constructor <;> unfold buyer271 <;> omega) (by unfold buyer271; omega)
  intro budget
  have paid0 : Q P (value g271_0 n) :=
    cheap (x:=buyer271 n) low (g271_0_ticket n)
      (by unfold buyer271 g271_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g271_0 ⟨844732047557584335734,984770902183611232881⟩ ⟨22807765284054777064709,26588814358957503287787⟩
    88 88 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g271_1 n) :=
    cheap (x:=buyer271 n) low (g271_1_ticket n)
      (by unfold buyer271 g271_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g271_1 ⟨844732047557584335734,984770902183611232881⟩ ⟨205269887556492993582299,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g271_2 n) :=
    cheap (x:=buyer271 n) low (g271_2_ticket n)
      (by unfold buyer271 g271_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g271_2 ⟨22807765284054777064703,26588814358957503287787⟩ ⟨205269887556492993582299,239299329230617529590083⟩
    85 85 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b271 ⟨22807765284054777064703,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b271) ⟨22807765284054777064709,26588814358957503287787⟩
    52 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b271 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths33
