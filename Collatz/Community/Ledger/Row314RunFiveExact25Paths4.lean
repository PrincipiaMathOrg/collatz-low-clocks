import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths4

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


abbrev buyer32 (n : ℕ) : ℕ := 4400184385054308754+9349208943630483456*n
private def b32 : Form := ⟨4400184385054308754,9349208943630483456⟩
private def g32_0 : Form := ⟨4320678561997742886654514,9180280442698590295425024⟩
private theorem g32_0_ticket (n : ℕ) : Ticket (value g32_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_1 : Form := ⟨491597205276187635013416754,1044511908147039606946136064⟩
private theorem g32_1_ticket (n : ℕ) : Ticket (value g32_1 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_1) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_2 : Form := ⟨2099849781130903042562066482,4461616295151514883576561664⟩
private theorem g32_2_ticket (n : ℕ) : Ticket (value g32_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_3 : Form := ⟨1966388821104750540086462770,4178047632588158427784544256⟩
private theorem g32_3_ticket (n : ℕ) : Ticket (value g32_3 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_3) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_4 : Form := ⟨245798602638093817556133682,522255954073519803473068032⟩
private theorem g32_4_ticket (n : ℕ) : Ticket (value g32_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_5 : Form := ⟨622177712927674975688963122,1321960383748597002541203456⟩
private theorem g32_5_ticket (n : ℕ) : Ticket (value g32_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g32_6 : Form := ⟨122899301319046908778066738,261127977036759901736534016⟩
private theorem g32_6_ticket (n : ℕ) : Ticket (value g32_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g32_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:60:7. -/
theorem pay32 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer32 n)) : Q P (buyer32 n) := by
  apply transfer inv low (by constructor <;> unfold buyer32 <;> omega) (by unfold buyer32; omega)
  intro budget
  have paid0 : Q P (value g32_0 n) :=
    cheap (x:=buyer32 n) low (g32_0_ticket n)
      (by unfold buyer32 g32_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g32_0 ⟨635775354948941758,1350851717672992089⟩ ⟨51497803750864282418,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g32_1 n) :=
    cheap (x:=buyer32 n) low (g32_1_ticket n)
      (by unfold buyer32 g32_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g32_1 ⟨635775354948941758,1350851717672992089⟩ ⟨17165934583621427456,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g32_2 n) :=
    cheap (x:=buyer32 n) low (g32_2_ticket n)
      (by unfold buyer32 g32_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g32_2 ⟨1907326064846825273,4052555153018976267⟩ ⟨17165934583621427456,36472996377170786403⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g32_3 n) :=
    cheap (x:=buyer32 n) low (g32_3_ticket n)
      (by unfold buyer32 g32_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g32_3 ⟨17165934583621427459,36472996377170786403⟩ ⟨1907326064846825273,4052555153018976267⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g32_4 n) :=
    cheap (x:=buyer32 n) low (g32_4_ticket n)
      (by unfold buyer32 g32_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g32_4 ⟨17165934583621427459,36472996377170786403⟩ ⟨12513966311460020617132,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g32_5 n) :=
    cheap (x:=buyer32 n) low (g32_5_ticket n)
      (by unfold buyer32 g32_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g32_5 ⟨12513966311460020617132,26588814358957503287787⟩ ⟨337877090409420556662563,717897987691852588770249⟩
    79 79 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g32_6 n) :=
    cheap (x:=buyer32 n) low (g32_6_ticket n)
      (by unfold buyer32 g32_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g32_6 ⟨1390440701273335625252,2954312706550833698643⟩ ⟨337877090409420556662563,717897987691852588770249⟩
    83 83 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b32 ⟨1390440701273335625252,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b32) ⟨51497803750864282418,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b32 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer33 (n : ℕ) : ℕ := 4619306469670648210+9349208943630483456*n
private def b33 : Form := ⟨4619306469670648210,9349208943630483456⟩
private def g33_0 : Form := ⟨217720386473927572641770290,440653461249532334180401152⟩
private theorem g33_0_ticket (n : ℕ) : Ticket (value g33_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_1 : Form := ⟨1161175394527613720715891250,2350151793330839115628806144⟩
private theorem g33_1_ticket (n : ℕ) : Ticket (value g33_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_2 : Form := ⟨2204418913048516672938723634,4461616295151514883576561664⟩
private theorem g33_2_ticket (n : ℕ) : Ticket (value g33_2 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_2) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_3 : Form := ⟨2612644637687130873609920818,5287841534994388010164813824⟩
private theorem g33_3_ticket (n : ℕ) : Ticket (value g33_3 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_3) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g33_4 : Form := ⟨516077953123383876272654386,1044511908147039606946136064⟩
private theorem g33_4_ticket (n : ℕ) : Ticket (value g33_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g33_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:63:7. -/
theorem pay33 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer33 n)) : Q P (buyer33 n) := by
  apply transfer inv low (by constructor <;> unfold buyer33 <;> omega) (by unfold buyer33; omega)
  intro budget
  have paid0 : Q P (value g33_0 n) :=
    cheap (x:=buyer33 n) low (g33_0_ticket n)
      (by unfold buyer33 g33_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g33_0 ⟨18020770436211367765,36472996377170786403⟩ ⟨2002307826245707531,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g33_1 n) :=
    cheap (x:=buyer33 n) low (g33_1_ticket n)
      (by unfold buyer33 g33_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g33_1 ⟨18020770436211367765,36472996377170786403⟩ ⟨162186933925902309875,328256967394537077627⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g33_2 n) :=
    cheap (x:=buyer33 n) low (g33_2_ticket n)
      (by unfold buyer33 g33_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g33_2 ⟨2002307826245707532,4052555153018976267⟩ ⟨162186933925902309875,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g33_3 n) :=
    cheap (x:=buyer33 n) low (g33_3_ticket n)
      (by unfold buyer33 g33_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g33_3 ⟨2002307826245707532,4052555153018976267⟩ ⟨162186933925902310001,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g33_4 n) :=
    cheap (x:=buyer33 n) low (g33_4_ticket n)
      (by unfold buyer33 g33_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g33_4 ⟨162186933925902310001,328256967394537077627⟩ ⟨162186933925902310007,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b33 ⟨162186933925902310007,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b33) ⟨2002307826245707531,4052555153018976267⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b33 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4))))).symm.trans hi.symm)


abbrev buyer34 (n : ℕ) : ℕ := 5057550638903327122+9349208943630483456*n
private def b34 : Form := ⟨5057550638903327122,9349208943630483456⟩
private def g34_0 : Form := ⟨4966167030624987516801586,9180280442698590295425024⟩
private theorem g34_0_ticket (n : ℕ) : Ticket (value g34_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_1 : Form := ⟨1271338759839996804352575538,2350151793330839115628806144⟩
private theorem g34_1_ticket (n : ℕ) : Ticket (value g34_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_2 : Form := ⟨339406477999276490689945906,627414791505681780502953984⟩
private theorem g34_2_ticket (n : ℕ) : Ticket (value g34_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_3 : Form := ⟨268173019653749325977241394,495735143905723875952951296⟩
private theorem g34_3_ticket (n : ℕ) : Ticket (value g34_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_4 : Form := ⟨1130078897635552714778885938,2089023816294079213892272128⟩
private theorem g34_4_ticket (n : ℕ) : Ticket (value g34_4 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_4) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_5 : Form := ⟨476752034939998801547342386,881306922499064668360802304⟩
private theorem g34_5_ticket (n : ℕ) : Ticket (value g34_5 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_5) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_6 : Form := ⟨2413557176883743932813543474,4461616295151514883576561664⟩
private theorem g34_6_ticket (n : ℕ) : Ticket (value g34_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_7 : Form := ⟨565039448817776357376816946,1044511908147039606946136064⟩
private theorem g34_7_ticket (n : ℕ) : Ticket (value g34_7 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_7) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_8 : Form := ⟨1609038117922495956232905010,2974410863434343255717707776⟩
private theorem g34_8_ticket (n : ℕ) : Ticket (value g34_8 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_8) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_9 : Form := ⟨2860512209639992811586396466,5287841534994388010164813824⟩
private theorem g34_9_ticket (n : ℕ) : Ticket (value g34_9 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_9) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g34_10 : Form := ⟨565039448817776357848254514,1044511908147039606946136064⟩
private theorem g34_10_ticket (n : ℕ) : Ticket (value g34_10 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g34_10) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:69:7. -/
theorem pay34 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer34 n)) : Q P (buyer34 n) := by
  apply transfer inv low (by constructor <;> unfold buyer34 <;> omega) (by unfold buyer34; omega)
  intro budget
  have paid0 : Q P (value g34_0 n) :=
    cheap (x:=buyer34 n) low (g34_0_ticket n)
      (by unfold buyer34 g34_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g34_0 ⟨19730442141391248379,36472996377170786403⟩ ⟨177573979272521235523,328256967394537077627⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g34_1 n) :=
    cheap (x:=buyer34 n) low (g34_1_ticket n)
      (by unfold buyer34 g34_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g34_1 ⟨19730442141391248379,36472996377170786403⟩ ⟨2192271349043472047,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g34_2 n) :=
    cheap (x:=buyer34 n) low (g34_2_ticket n)
      (by unfold buyer34 g34_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g34_2 ⟨177573979272521235440,328256967394537077627⟩ ⟨2192271349043472047,4052555153018976267⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g34_3 n) :=
    cheap (x:=buyer34 n) low (g34_3_ticket n)
      (by unfold buyer34 g34_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g34_3 ⟨6576814047130416128,12157665459056928801⟩ ⟨177573979272521235440,328256967394537077627⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g34_4 n) :=
    cheap (x:=buyer34 n) low (g34_4_ticket n)
      (by unfold buyer34 g34_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g34_4 ⟨6576814047130416128,12157665459056928801⟩ ⟨1165062878007011825253626,2153693963075557766310747⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g34_5 n) :=
    cheap (x:=buyer34 n) low (g34_5_ticket n)
      (by unfold buyer34 g34_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g34_5 ⟨1165062878007011825253626,2153693963075557766310747⟩ ⟨19730442141391248377,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g34_6 n) :=
    cheap (x:=buyer34 n) low (g34_6_ticket n)
      (by unfold buyer34 g34_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g34_6 ⟨19730442141391248377,36472996377170786403⟩ ⟨59191326424173745124,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g34_7 n) :=
    cheap (x:=buyer34 n) low (g34_7_ticket n)
      (by unfold buyer34 g34_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g34_7 ⟨2192271349043472043,4052555153018976267⟩ ⟨59191326424173745124,109418989131512359209⟩
    85 85 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g34_8 n) :=
    cheap (x:=buyer34 n) low (g34_8_ticket n)
      (by unfold buyer34 g34_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g34_8 ⟨2192271349043472043,4052555153018976267⟩ ⟨730757116347824015,1350851717672992089⟩
    77 77 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g34_9 n) :=
    cheap (x:=buyer34 n) low (g34_9_ticket n)
      (by unfold buyer34 g34_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g34_9 ⟨730757116347824015,1350851717672992089⟩ ⟨532721937817563706540,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g34_10 n) :=
    cheap (x:=buyer34 n) low (g34_10_ticket n)
      (by unfold buyer34 g34_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g34_10 ⟨532721937817563706540,984770902183611232881⟩ ⟨532721937817563706562,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid10
  have lo := Row314DyadicAnchor.contact inv b34 ⟨532721937817563706562,984770902183611232881⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b34) ⟨177573979272521235523,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b34 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9.trans (edge10))))))))))).symm.trans hi.symm)


abbrev buyer35 (n : ℕ) : ℕ := 5641876197880232338+9349208943630483456*n
private def b35 : Form := ⟨5641876197880232338,9349208943630483456⟩
private def g35_0 : Form := ⟨3781928658461797999550057266,6267071448882237641676816384⟩
private theorem g35_0_ticket (n : ℕ) : Ticket (value g35_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_1 : Form := ⟨1890964329230898999775028530,3133535724441118820838408192⟩
private theorem g35_1_ticket (n : ℕ) : Ticket (value g35_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_2 : Form := ⟨177277905865396781112190258,293768974166354889453600768⟩
private theorem g35_2_ticket (n : ℕ) : Ticket (value g35_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_3 : Form := ⟨52526786923080527727808306,87042659012253300578844672⟩
private theorem g35_3_ticket (n : ℕ) : Ticket (value g35_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_4 : Form := ⟨420214295384644221560687410,696341272098026404630757376⟩
private theorem g35_4_ticket (n : ℕ) : Ticket (value g35_4 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_4) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_5 : Form := ⟨472741082307724749306630706,783383931110279705209602048⟩
private theorem g35_5_ticket (n : ℕ) : Ticket (value g35_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_6 : Form := ⟨3505739837670200013762610,5809396217645201671323648⟩
private theorem g35_6_ticket (n : ℕ) : Ticket (value g35_6 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_6) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_7 : Form := ⟨17747807928205387569672754,29410068351828833461075968⟩
private theorem g35_7_ticket (n : ℕ) : Ticket (value g35_7 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_7) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_8 : Form := ⟨3191002305577142062221697330,5287841534994388010164813824⟩
private theorem g35_8_ticket (n : ℕ) : Ticket (value g35_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g35_9 : Form := ⟨630321443076966333282388018,1044511908147039606946136064⟩
private theorem g35_9_ticket (n : ℕ) : Ticket (value g35_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g35_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:77:7. -/
theorem pay35 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer35 n)) : Q P (buyer35 n) := by
  apply transfer inv low (by constructor <;> unfold buyer35 <;> omega) (by unfold buyer35; omega)
  intro budget
  have paid0 : Q P (value g35_0 n) :=
    cheap (x:=buyer35 n) low (g35_0_ticket n)
      (by unfold buyer35 g35_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g35_0 ⟨22010004414964422542,36472996377170786403⟩ ⟨16045293218509064031416,26588814358957503287787⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g35_1 n) :=
    cheap (x:=buyer35 n) low (g35_1_ticket n)
      (by unfold buyer35 g35_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g35_1 ⟨16045293218509064031416,26588814358957503287787⟩ ⟨815185348702386020,1350851717672992089⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g35_2 n) :=
    cheap (x:=buyer35 n) low (g35_2_ticket n)
      (by unfold buyer35 g35_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g35_2 ⟨22010004414964422526,36472996377170786403⟩ ⟨815185348702386020,1350851717672992089⟩
    80 80 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g35_3 n) :=
    cheap (x:=buyer35 n) low (g35_3_ticket n)
      (by unfold buyer35 g35_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g35_3 ⟨2445556046107158062,4052555153018976267⟩ ⟨22010004414964422526,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g35_4 n) :=
    cheap (x:=buyer35 n) low (g35_4_ticket n)
      (by unfold buyer35 g35_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g35_4 ⟨2445556046107158058,4052555153018976267⟩ ⟨2445556046107158062,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g35_5 n) :=
    cheap (x:=buyer35 n) low (g35_5_ticket n)
      (by unfold buyer35 g35_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g35_5 ⟨22010004414964422512,36472996377170786403⟩ ⟨2445556046107158058,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g35_6 n) :=
    cheap (x:=buyer35 n) low (g35_6_ticket n)
      (by unfold buyer35 g35_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g35_6 ⟨22010004414964422512,36472996377170786403⟩ ⟨594270119204039407612,984770902183611232881⟩
    68 68 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g35_7 n) :=
    cheap (x:=buyer35 n) low (g35_7_ticket n)
      (by unfold buyer35 g35_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g35_7 ⟨594270119204039407612,984770902183611232881⟩ ⟨7336668138321474182,12157665459056928801⟩
    64 64 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g35_8 n) :=
    cheap (x:=buyer35 n) low (g35_8_ticket n)
      (by unfold buyer35 g35_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g35_8 ⟨7336668138321474182,12157665459056928801⟩ ⟨198090039734679802865,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g35_9 n) :=
    cheap (x:=buyer35 n) low (g35_9_ticket n)
      (by unfold buyer35 g35_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g35_9 ⟨198090039734679802865,328256967394537077627⟩ ⟨5348431072836354677554,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b35 ⟨5348431072836354677554,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b35) ⟨22010004414964422542,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b35 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer36 (n : ℕ) : ℕ := 5787957587624458642+9349208943630483456*n
private def b36 : Form := ⟨5787957587624458642,9349208943630483456⟩
private def g36_0 : Form := ⟨1636812414780714687425716018,2643920767497194005082406912⟩
private theorem g36_0_ticket (n : ℕ) : Ticket (value g36_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_1 : Form := ⟨484981456231322870345196850,783383931110279705209602048⟩
private theorem g36_1_ticket (n : ℕ) : Ticket (value g36_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_2 : Form := ⟨204601551847589335931412274,330490095937149250635300864⟩
private theorem g36_2_ticket (n : ℕ) : Ticket (value g36_2 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_2) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g36_3 : Form := ⟨646641941641763827140921394,1044511908147039606946136064⟩
private theorem g36_3_ticket (n : ℕ) : Ticket (value g36_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g36_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:79:7. -/
theorem pay36 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer36 n)) : Q P (buyer36 n) := by
  apply transfer inv low (by constructor <;> unfold buyer36 <;> omega) (by unfold buyer36; omega)
  intro budget
  have paid0 : Q P (value g36_0 n) :=
    cheap (x:=buyer36 n) low (g36_0_ticket n)
      (by unfold buyer36 g36_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g36_0 ⟨7526631661119238693,12157665459056928801⟩ ⟨22579894983357716080,36472996377170786403⟩
    80 80 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g36_1 n) :=
    cheap (x:=buyer36 n) low (g36_1_ticket n)
      (by unfold buyer36 g36_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g36_1 ⟨203219054850219444710,328256967394537077627⟩ ⟨7526631661119238693,12157665459056928801⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g36_2 n) :=
    cheap (x:=buyer36 n) low (g36_2_ticket n)
      (by unfold buyer36 g36_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g36_2 ⟨203219054850219444710,328256967394537077627⟩ ⟨203219054850219444704,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g36_3 n) :=
    cheap (x:=buyer36 n) low (g36_3_ticket n)
      (by unfold buyer36 g36_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g36_3 ⟨203219054850219444704,328256967394537077627⟩ ⟨609657164550658334132,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b36 ⟨609657164550658334132,984770902183611232881⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b36) ⟨22579894983357716080,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b36 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer37 (n : ℕ) : ℕ := 6664445926089816466+9349208943630483456*n
private def b37 : Form := ⟨6664445926089816466,9349208943630483456⟩
private def g37_0 : Form := ⟨6544027731713807723827762,9180280442698590295425024⟩
private theorem g37_0_ticket (n : ℕ) : Ticket (value g37_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_1 : Form := ⟨1675271099318734777351276594,2350151793330839115628806144⟩
private theorem g37_1_ticket (n : ℕ) : Ticket (value g37_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_2 : Form := ⟨447243395289315546713891122,627414791505681780502953984⟩
private theorem g37_2_ticket (n : ℕ) : Ticket (value g37_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_3 : Form := ⟨353377497512545617156654898,495735143905723875952951296⟩
private theorem g37_3_ticket (n : ℕ) : Ticket (value g37_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_4 : Form := ⟨2120264985075273703309386034,2974410863434343255717707776⟩
private theorem g37_4_ticket (n : ℕ) : Ticket (value g37_4 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_4) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_5 : Form := ⟨3769359973467153250833473842,5287841534994388010164813824⟩
private theorem g37_5_ticket (n : ℕ) : Ticket (value g37_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g37_6 : Form := ⟨744564933030548790292121650,1044511908147039606946136064⟩
private theorem g37_6_ticket (n : ℕ) : Ticket (value g37_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g37_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:91:7. -/
theorem pay37 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer37 n)) : Q P (buyer37 n) := by
  apply transfer inv low (by constructor <;> unfold buyer37 <;> omega) (by unfold buyer37; omega)
  intro budget
  have paid0 : Q P (value g37_0 n) :=
    cheap (x:=buyer37 n) low (g37_0_ticket n)
      (by unfold buyer37 g37_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g37_0 ⟨2888804265968608588,4052555153018976267⟩ ⟨25999238393717477305,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g37_1 n) :=
    cheap (x:=buyer37 n) low (g37_1_ticket n)
      (by unfold buyer37 g37_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g37_1 ⟨2888804265968608588,4052555153018976267⟩ ⟨2888804265968608595,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g37_2 n) :=
    cheap (x:=buyer37 n) low (g37_2_ticket n)
      (by unfold buyer37 g37_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g37_2 ⟨701979436630371886970,984770902183611232881⟩ ⟨2888804265968608595,4052555153018976267⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g37_3 n) :=
    cheap (x:=buyer37 n) low (g37_3_ticket n)
      (by unfold buyer37 g37_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g37_3 ⟨2888804265968608589,4052555153018976267⟩ ⟨701979436630371886970,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g37_4 n) :=
    cheap (x:=buyer37 n) low (g37_4_ticket n)
      (by unfold buyer37 g37_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g37_4 ⟨2888804265968608589,4052555153018976267⟩ ⟨962934755322869531,1350851717672992089⟩
    77 77 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g37_5 n) :=
    cheap (x:=buyer37 n) low (g37_5_ticket n)
      (by unfold buyer37 g37_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g37_5 ⟨962934755322869531,1350851717672992089⟩ ⟨233993145543457295731,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g37_6 n) :=
    cheap (x:=buyer37 n) low (g37_6_ticket n)
      (by unfold buyer37 g37_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g37_6 ⟨233993145543457295731,328256967394537077627⟩ ⟨2105938309891115661641,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b37 ⟨2105938309891115661641,2954312706550833698643⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b37) ⟨25999238393717477305,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b37 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer38 (n : ℕ) : ℕ := 6737486620961929618+9349208943630483456*n
private def b38 : Form := ⟨6737486620961929618,9349208943630483456⟩
private def g38_0 : Form := ⟨6615748672672390460510770,9180280442698590295425024⟩
private theorem g38_0_ticket (n : ℕ) : Ticket (value g38_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_1 : Form := ⟨1693631660204131957942126642,2350151793330839115628806144⟩
private theorem g38_1_ticket (n : ℕ) : Ticket (value g38_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_2 : Form := ⟨452145073347953685624070450,627414791505681780502953984⟩
private theorem g38_2_ticket (n : ℕ) : Ticket (value g38_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_3 : Form := ⟨357250428324309084937537330,495735143905723875952951296⟩
private theorem g38_3_ticket (n : ℕ) : Ticket (value g38_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g38_4 : Form := ⟨952667808864824226601612594,1321960383748597002541203456⟩
private theorem g38_4_ticket (n : ℕ) : Ticket (value g38_4 n) := by
  let donor := Row314JointCheap.book729_13[8]'(by decide +kernel)
  let origin := Row314FootRank.b243_65[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g38_4) (g:=donor) (e:=origin)
    .of729_13 (List.getElem_mem (by decide +kernel))
    .of243_65 (List.getElem_mem (by decide +kernel))
    ⟨1661700633527940151,2305843009213693952⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g38_5 : Form := ⟨94090647789118442133932338,130563988518379950868267008⟩
private theorem g38_5_ticket (n : ℕ) : Ticket (value g38_5 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g38_5) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:92:7. -/
theorem pay38 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer38 n)) : Q P (buyer38 n) := by
  apply transfer inv low (by constructor <;> unfold buyer38 <;> omega) (by unfold buyer38; omega)
  intro budget
  have paid0 : Q P (value g38_0 n) :=
    cheap (x:=buyer38 n) low (g38_0_ticket n)
      (by unfold buyer38 g38_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g38_0 ⟨324496094789063260,450283905890997363⟩ ⟨78852551033742372220,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g38_1 n) :=
    cheap (x:=buyer38 n) low (g38_1_ticket n)
      (by unfold buyer38 g38_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g38_1 ⟨324496094789063260,450283905890997363⟩ ⟨324496094789063261,450283905890997363⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g38_2 n) :=
    cheap (x:=buyer38 n) low (g38_2_ticket n)
      (by unfold buyer38 g38_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g38_2 ⟨2129018877911044049183,2954312706550833698643⟩ ⟨324496094789063261,450283905890997363⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g38_3 n) :=
    cheap (x:=buyer38 n) low (g38_3_ticket n)
      (by unfold buyer38 g38_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g38_3 ⟨2920464853101569341,4052555153018976267⟩ ⟨2129018877911044049183,2954312706550833698643⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g38_4 n) :=
    cheap (x:=buyer38 n) low (g38_4_ticket n)
      (by unfold buyer38 g38_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g38_4 ⟨236557653101227116602,328256967394537077627⟩ ⟨2920464853101569341,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g38_5 n) :=
    cheap (x:=buyer38 n) low (g38_5_ticket n)
      (by unfold buyer38 g38_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g38_5 ⟨6387056633733132149738,8862938119652501095929⟩ ⟨236557653101227116602,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b38 ⟨6387056633733132149738,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b38) ⟨78852551033742372220,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b38 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer39 (n : ℕ) : ℕ := 6810527315834042770+9349208943630483456*n
private def b39 : Form := ⟨6810527315834042770,9349208943630483456⟩
private def g39_0 : Form := ⟨320998541454286713465301810,440653461249532334180401152⟩
private theorem g39_0_ticket (n : ℕ) : Ticket (value g39_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_1 : Form := ⟨507256954396897522139532082,696341272098026404630757376⟩
private theorem g39_1_ticket (n : ℕ) : Ticket (value g39_1 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_1) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_2 : Form := ⟨120374453045357517356533810,165245047968574625317650432⟩
private theorem g39_2_ticket (n : ℕ) : Ticket (value g39_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_3 : Form := ⟨4231914364875850222678066,5809396217645201671323648⟩
private theorem g39_3_ticket (n : ℕ) : Ticket (value g39_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_4 : Form := ⟨21424066472183991752307250,29410068351828833461075968⟩
private theorem g39_4_ticket (n : ℕ) : Ticket (value g39_4 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_5 : Form := ⟨3851982497451440563492299058,5287841534994388010164813824⟩
private theorem g39_5_ticket (n : ℕ) : Ticket (value g39_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g39_6 : Form := ⟨760885431595346284150655026,1044511908147039606946136064⟩
private theorem g39_6_ticket (n : ℕ) : Ticket (value g39_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g39_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:93:7. -/
theorem pay39 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer39 n)) : Q P (buyer39 n) := by
  apply transfer inv low (by constructor <;> unfold buyer39 <;> omega) (by unfold buyer39; omega)
  intro budget
  have paid0 : Q P (value g39_0 n) :=
    cheap (x:=buyer39 n) low (g39_0_ticket n)
      (by unfold buyer39 g39_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g39_0 ⟨2952125440234530092,4052555153018976267⟩ ⟨26569128962110770842,36472996377170786403⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g39_1 n) :=
    cheap (x:=buyer39 n) low (g39_1_ticket n)
      (by unfold buyer39 g39_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g39_1 ⟨2952125440234530092,4052555153018976267⟩ ⟨109337979267945559,150094635296999121⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g39_2 n) :=
    cheap (x:=buyer39 n) low (g39_2_ticket n)
      (by unfold buyer39 g39_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g39_2 ⟨109337979267945559,150094635296999121⟩ ⟨984041813411510030,1350851717672992089⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g39_3 n) :=
    cheap (x:=buyer39 n) low (g39_3_ticket n)
      (by unfold buyer39 g39_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g39_3 ⟨984041813411510030,1350851717672992089⟩ ⟨6456298337792917305500,8862938119652501095929⟩
    68 68 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g39_4 n) :=
    cheap (x:=buyer39 n) low (g39_4_ticket n)
      (by unfold buyer39 g39_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g39_4 ⟨6456298337792917305500,8862938119652501095929⟩ ⟨2952125440234530094,4052555153018976267⟩
    64 64 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g39_5 n) :=
    cheap (x:=buyer39 n) low (g39_5_ticket n)
      (by unfold buyer39 g39_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g39_5 ⟨2952125440234530094,4052555153018976267⟩ ⟨717366481976990812706,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g39_6 n) :=
    cheap (x:=buyer39 n) low (g39_6_ticket n)
      (by unfold buyer39 g39_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g39_6 ⟨717366481976990812706,984770902183611232881⟩ ⟨6456298337792917314545,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b39 ⟨6456298337792917314545,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b39) ⟨26569128962110770842,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b39 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths4
