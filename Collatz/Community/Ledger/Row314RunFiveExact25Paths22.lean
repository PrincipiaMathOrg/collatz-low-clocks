import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths22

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


abbrev buyer176 (n : ℕ) : ℕ := 59691990403243964818+149587343098087735296*n
private def b176 : Form := ⟨59691990403243964818,149587343098087735296⟩
private def g176_0 : Form := ⟨58613430867644874555691570,146884487083177444726800384⟩
private theorem g176_0_ticket (n : ℕ) : Ticket (value g176_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g176_1 : Form := ⟨22507557453175631829441221170,56403643039940138775091347456⟩
private theorem g176_1_ticket (n : ℕ) : Ticket (value g176_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g176_2 : Form := ⟨3334452956026019530283575090,8356095265176316855569088512⟩
private theorem g176_2_ticket (n : ℕ) : Ticket (value g176_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g176_3 : Form := ⟨1667226478013009765141787442,4178047632588158427784544256⟩
private theorem g176_3_ticket (n : ℕ) : Ticket (value g176_3 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g176_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:817:11. -/
theorem pay176 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer176 n)) : Q P (buyer176 n) := by
  apply transfer inv low (by constructor <;> unfold buyer176 <;> omega) (by unfold buyer176; omega)
  intro budget
  have paid0 : Q P (value g176_0 n) :=
    cheap (x:=buyer176 n) low (g176_0_ticket n)
      (by unfold buyer176 g176_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g176_0 ⟨130989102030271705175,328256967394537077627⟩ ⟨392967306090815115548,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g176_1 n) :=
    cheap (x:=buyer176 n) low (g176_1_ticket n)
      (by unfold buyer176 g176_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g176_1 ⟨3536705754817336039697,8862938119652501095929⟩ ⟨130989102030271705175,328256967394537077627⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g176_2 n) :=
    cheap (x:=buyer176 n) low (g176_2_ticket n)
      (by unfold buyer176 g176_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g176_2 ⟨3536705754817336039697,8862938119652501095929⟩ ⟨859419498420612657644366,2153693963075557766310747⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g176_3 n) :=
    cheap (x:=buyer176 n) low (g176_3_ticket n)
      (by unfold buyer176 g176_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g176_3 ⟨10610117264452008119699,26588814358957503287787⟩ ⟨859419498420612657644366,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b176 ⟨10610117264452008119699,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b176) ⟨392967306090815115548,984770902183611232881⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b176 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer177 (n : ℕ) : ℕ := 70355931854572485010+149587343098087735296*n
private def b177 : Form := ⟨70355931854572485010,149587343098087735296⟩
private def g177_0 : Form := ⟨69084688247597954111410738,146884487083177444726800384⟩
private theorem g177_0_ticket (n : ℕ) : Ticket (value g177_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_1 : Form := ⟨15720604614564512224307724082,33424381060705267422276354048⟩
private theorem g177_1_ticket (n : ℕ) : Ticket (value g177_1 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_1) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_2 : Form := ⟨6632130071769403594629820978,14100910759985034693772836864⟩
private theorem g177_2_ticket (n : ℕ) : Ticket (value g177_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_3 : Form := ⟨31441209229129024448597739826,66848762121410534844552708096⟩
private theorem g177_3_ticket (n : ℕ) : Ticket (value g177_3 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_3) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_4 : Form := ⟨2210710023923134531548833074,4700303586661678231257612288⟩
private theorem g177_4_ticket (n : ℕ) : Ticket (value g177_4 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_4) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_5 : Form := ⟨7461146330740579043982592306,15863524604983164030494441472⟩
private theorem g177_5_ticket (n : ℕ) : Ticket (value g177_5 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_5) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_6 : Form := ⟨39792780430616421568013513266,84605464559910208162637021184⟩
private theorem g177_6_ticket (n : ℕ) : Ticket (value g177_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_7 : Form := ⟨39792780430616421570081268018,84605464559910208162637021184⟩
private theorem g177_7_ticket (n : ℕ) : Ticket (value g177_7 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_7) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g177_8 : Form := ⟨7860302307282256112612673586,16712190530352633711138177024⟩
private theorem g177_8_ticket (n : ℕ) : Ticket (value g177_8 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g177_8) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:963:11. -/
theorem pay177 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer177 n)) : Q P (buyer177 n) := by
  apply transfer inv low (by constructor <;> unfold buyer177 <;> omega) (by unfold buyer177; omega)
  intro budget
  have paid0 : Q P (value g177_0 n) :=
    cheap (x:=buyer177 n) low (g177_0_ticket n)
      (by unfold buyer177 g177_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g177_0 ⟨51463411164973773688,109418989131512359209⟩ ⟨154390233494921321069,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g177_1 n) :=
    cheap (x:=buyer177 n) low (g177_1_ticket n)
      (by unfold buyer177 g177_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g177_1 ⟨51463411164973773688,109418989131512359209⟩ ⟨3038862965880536362374422,6461081889226673298932241⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g177_2 n) :=
    cheap (x:=buyer177 n) low (g177_2_ticket n)
      (by unfold buyer177 g177_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g177_2 ⟨3038862965880536362374422,6461081889226673298932241⟩ ⟨4168536304362875668565,8862938119652501095929⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g177_3 n) :=
    cheap (x:=buyer177 n) low (g177_3_ticket n)
      (by unfold buyer177 g177_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g177_3 ⟨1906052265369399026,4052555153018976267⟩ ⟨4168536304362875668565,8862938119652501095929⟩
    91 91 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g177_4 n) :=
    cheap (x:=buyer177 n) low (g177_4_ticket n)
      (by unfold buyer177 g177_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g177_4 ⟨1389512101454291889524,2954312706550833698643⟩ ⟨1906052265369399026,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g177_5 n) :=
    cheap (x:=buyer177 n) low (g177_5_ticket n)
      (by unfold buyer177 g177_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g177_5 ⟨463170700484763963176,984770902183611232881⟩ ⟨1389512101454291889524,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g177_6 n) :=
    cheap (x:=buyer177 n) low (g177_6_ticket n)
      (by unfold buyer177 g177_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g177_6 ⟨463170700484763963176,984770902183611232881⟩ ⟨5718156796108197077,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g177_7 n) :=
    cheap (x:=buyer177 n) low (g177_7_ticket n)
      (by unfold buyer177 g177_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g177_7 ⟨5718156796108197077,12157665459056928801⟩ ⟨4168536304362875668799,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g177_8 n) :=
    cheap (x:=buyer177 n) low (g177_8_ticket n)
      (by unfold buyer177 g177_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g177_8 ⟨4168536304362875668799,8862938119652501095929⟩ ⟨112550480217797643057842,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b177 ⟨112550480217797643057842,239299329230617529590083⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b177) ⟨154390233494921321069,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b177 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7.trans (edge8))))))))).symm.trans hi.symm)


abbrev buyer178 (n : ℕ) : ℕ := 70867216718677277074+149587343098087735296*n
private def b178 : Form := ⟨70867216718677277074,149587343098087735296⟩
private def g178_0 : Form := ⟨69586734834308033268191794,146884487083177444726800384⟩
private theorem g178_0_ticket (n : ℕ) : Ticket (value g178_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_1 : Form := ⟨26721306176374284775041307186,56403643039940138775091347456⟩
private theorem g178_1_ticket (n : ℕ) : Ticket (value g178_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_2 : Form := ⟨42802365679490156838146445106,90347729976818176392425373696⟩
private theorem g178_2_ticket (n : ℕ) : Ticket (value g178_2 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g178_2) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨377958489166278811190,797799163189801254912⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g178_3 : Form := ⟨3958712026129523670372476722,8356095265176316855569088512⟩
private theorem g178_3_ticket (n : ℕ) : Ticket (value g178_3 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_4 : Form := ⟨10020489816140356790630331442,21151366139977552040659255296⟩
private theorem g178_4_ticket (n : ℕ) : Ticket (value g178_4 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g178_5 : Form := ⟨1979356013064761835186238258,4178047632588158427784544256⟩
private theorem g178_5_ticket (n : ℕ) : Ticket (value g178_5 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g178_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:970:11. -/
theorem pay178 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer178 n)) : Q P (buyer178 n) := by
  apply transfer inv low (by constructor <;> unfold buyer178 <;> omega) (by unfold buyer178; omega)
  intro budget
  have paid0 : Q P (value g178_0 n) :=
    cheap (x:=buyer178 n) low (g178_0_ticket n)
      (by unfold buyer178 g178_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g178_0 ⟨5759711316720208064,12157665459056928801⟩ ⟨1399609849963010559473,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g178_1 n) :=
    cheap (x:=buyer178 n) low (g178_1_ticket n)
      (by unfold buyer178 g178_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g178_1 ⟨4198829549889031678208,8862938119652501095929⟩ ⟨5759711316720208064,12157665459056928801⟩
    86 86 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g178_2 n) :=
    cheap (x:=buyer178 n) low (g178_2_ticket n)
      (by unfold buyer178 g178_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g178_2 ⟨155512205551445617712,328256967394537077627⟩ ⟨4198829549889031678208,8862938119652501095929⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g178_3 n) :=
    cheap (x:=buyer178 n) low (g178_3_ticket n)
      (by unfold buyer178 g178_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g178_3 ⟨155512205551445617712,328256967394537077627⟩ ⟨340105193541011565934442,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g178_4 n) :=
    cheap (x:=buyer178 n) low (g178_4_ticket n)
      (by unfold buyer178 g178_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g178_4 ⟨340105193541011565934442,717897987691852588770249⟩ ⟨9182840225607312280229900,19383245667680019896796723⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g178_5 n) :=
    cheap (x:=buyer178 n) low (g178_5_ticket n)
      (by unfold buyer178 g178_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g178_5 ⟨4198829549889031678415,8862938119652501095929⟩ ⟨9182840225607312280229900,19383245667680019896796723⟩
    87 87 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b178 ⟨4198829549889031678415,8862938119652501095929⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b178) ⟨1399609849963010559473,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b178 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer179 (n : ℕ) : ℕ := 75322699105876179346+149587343098087735296*n
private def b179 : Form := ⟨75322699105876179346,149587343098087735296⟩
private def g179_0 : Form := ⟨73961712232781580205855282,146884487083177444726800384⟩
private theorem g179_0_ticket (n : ℕ) : Ticket (value g179_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_1 : Form := ⟨18934198331592084532750321714,37602428693293425850060898304⟩
private theorem g179_1_ticket (n : ℕ) : Ticket (value g179_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_2 : Form := ⟨887540546793378960232302898,1762613844998129336721604608⟩
private theorem g179_2_ticket (n : ℕ) : Ticket (value g179_2 n) := by
  let r := Row314JointInterior.b124416_6322[19]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_2) (r:=r) .b124416_6322Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_3 : Form := ⟨6311399443864028161655304754,12534142897764475283353632768⟩
private theorem g179_3_ticket (n : ℕ) : Ticket (value g179_3 n) := by
  let r := Row314JointInterior.b124416_75954[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_3) (r:=r) .b124416_75954Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_4 : Form := ⟨591693697862252640250663474,1175075896665419557814403072⟩
private theorem g179_4_ticket (n : ℕ) : Ticket (value g179_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_5 : Form := ⟨65743744206916959652269874,130563988518379950868267008⟩
private theorem g179_5_ticket (n : ℕ) : Ticket (value g179_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_6 : Form := ⟨12622798887728056255543076146,25068285795528950566707265536⟩
private theorem g179_6_ticket (n : ℕ) : Ticket (value g179_6 n) := by
  let r := Row314JointInterior.b41472_28338[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_6) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_7 : Form := ⟨8217968025864619958035762,16320498564797493858533376⟩
private theorem g179_7_ticket (n : ℕ) : Ticket (value g179_7 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_7) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_8 : Form := ⟨44881062711921977806641733426,89131682828547379792736944128⟩
private theorem g179_8_ticket (n : ℕ) : Ticket (value g179_8 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_8) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_9 : Form := ⟨1684940256803055361124634418,3346212221363636162682421248⟩
private theorem g179_9_ticket (n : ℕ) : Ticket (value g179_9 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g179_9) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨14878557848074306921,29548117155177824256⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g179_10 : Form := ⟨18490428058195394801996338,36721121770794361181700096⟩
private theorem g179_10_ticket (n : ℕ) : Ticket (value g179_10 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_10) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_11 : Form := ⟨394462465241501757177213490,783383931110279705209602048⟩
private theorem g179_11_ticket (n : ℕ) : Ticket (value g179_11 n) := by
  let r := Row314JointInterior.b13824_11442[11]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_11) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_12 : Form := ⟨32871872103458479764767794,65281994259189975434133504⟩
private theorem g179_12_ticket (n : ℕ) : Ticket (value g179_12 n) := by
  let r := Row314JointInterior.b13824_11442[12]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_12) (r:=r) .b13824_11442Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_13 : Form := ⟨42601946246082190200481325362,84605464559910208162637021184⟩
private theorem g179_13_ticket (n : ℕ) : Ticket (value g179_13 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_13) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g179_14 : Form := ⟨8415199258485370903802808370,16712190530352633711138177024⟩
private theorem g179_14_ticket (n : ℕ) : Ticket (value g179_14 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g179_14) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1031:11. -/
theorem pay179 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer179 n)) : Q P (buyer179 n) := by
  apply transfer inv low (by constructor <;> unfold buyer179 <;> omega) (by unfold buyer179; omega)
  intro budget
  have paid0 : Q P (value g179_0 n) :=
    cheap (x:=buyer179 n) low (g179_0_ticket n)
      (by unfold buyer179 g179_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g179_0 ⟨55096463538481019989,109418989131512359209⟩ ⟨165289390615443059975,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g179_1 n) :=
    cheap (x:=buyer179 n) low (g179_1_ticket n)
      (by unfold buyer179 g179_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g179_1 ⟨55096463538481019989,109418989131512359209⟩ ⟨2040609760684482224,4052555153018976267⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g179_2 n) :=
    cheap (x:=buyer179 n) low (g179_2_ticket n)
      (by unfold buyer179 g179_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g179_2 ⟨2040609760684482224,4052555153018976267⟩ ⟨495868171846329178645,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g179_3 n) :=
    cheap (x:=buyer179 n) low (g179_3_ticket n)
      (by unfold buyer179 g179_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g179_3 ⟨495868171846329178751,984770902183611232881⟩ ⟨495868171846329178645,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g179_4 n) :=
    cheap (x:=buyer179 n) low (g179_4_ticket n)
      (by unfold buyer179 g179_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g179_4 ⟨8397571031623385,16677181699666569⟩ ⟨495868171846329178751,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g179_5 n) :=
    cheap (x:=buyer179 n) low (g179_5_ticket n)
      (by unfold buyer179 g179_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g179_5 ⟨25192713094870151,50031545098999707⟩ ⟨8397571031623385,16677181699666569⟩
    82 82 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g179_6 n) :=
    cheap (x:=buyer179 n) low (g179_6_ticket n)
      (by unfold buyer179 g179_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g179_6 ⟨1487604515538987527945,2954312706550833698643⟩ ⟨25192713094870151,50031545098999707⟩
    88 88 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g179_7 n) :=
    cheap (x:=buyer179 n) low (g179_7_ticket n)
      (by unfold buyer179 g179_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g179_7 ⟨6121829282053446623,12157665459056928801⟩ ⟨1487604515538987527945,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g179_8 n) :=
    cheap (x:=buyer179 n) low (g179_8_ticket n)
      (by unfold buyer179 g179_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g179_8 ⟨18365487846160339856,36472996377170786403⟩ ⟨6121829282053446623,12157665459056928801⟩
    93 93 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g179_9 n) :=
    cheap (x:=buyer179 n) low (g179_9_ticket n)
      (by unfold buyer179 g179_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g179_9 ⟨18365487846160339856,36472996377170786403⟩ ⟨680203253561494070,1350851717672992089⟩
    74 74 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g179_10 n) :=
    cheap (x:=buyer179 n) low (g179_10_ticket n)
      (by unfold buyer179 g179_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g179_10 ⟨680203253561494070,1350851717672992089⟩ ⟨75578139284610452,150094635296999121⟩
    77 77 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g179_11 n) :=
    cheap (x:=buyer179 n) low (g179_11_ticket n)
      (by unfold buyer179 g179_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g179_11 ⟨75578139284610452,150094635296999121⟩ ⟨2040609760684482203,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid11
  have paid12 : Q P (value g179_12 n) :=
    cheap (x:=buyer179 n) low (g179_12_ticket n)
      (by unfold buyer179 g179_12 value; norm_num <;> omega) budget
  have edge12 := Row314DyadicAnchor.align inv g179_12 ⟨165289390615443059981,328256967394537077627⟩ ⟨2040609760684482203,4052555153018976267⟩
    81 81 0 0 n (by decide +kernel) paid12
  have paid13 : Q P (value g179_13 n) :=
    cheap (x:=buyer179 n) low (g179_13_ticket n)
      (by unfold buyer179 g179_13 value; norm_num <;> omega) budget
  have edge13 := Row314DyadicAnchor.align inv g179_13 ⟨165289390615443059981,328256967394537077627⟩ ⟨495868171846329179918,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid13
  have paid14 : Q P (value g179_14 n) :=
    cheap (x:=buyer179 n) low (g179_14_ticket n)
      (by unfold buyer179 g179_14 value; norm_num <;> omega) budget
  have edge14 := Row314DyadicAnchor.align inv g179_14 ⟨495868171846329179918,984770902183611232881⟩ ⟨13388440639850887857779,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid14
  have lo := Row314DyadicAnchor.contact inv b179 ⟨13388440639850887857779,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b179) ⟨165289390615443059975,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b179 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm.trans (edge9.trans (edge10.trans (edge11.trans (edge12.symm.trans (edge13.trans (edge14))))))))))))))).symm.trans hi.symm)


abbrev buyer180 (n : ℕ) : ℕ := 85694477777716246930+149587343098087735296*n
private def b180 : Form := ⟨85694477777716246930,149587343098087735296⟩
private def g180_0 : Form := ⟨84146085848900328814842418,146884487083177444726800384⟩
private theorem g180_0_ticket (n : ℕ) : Ticket (value g180_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_1 : Form := ⟨21541397977318484176651028530,37602428693293425850060898304⟩
private theorem g180_1_ticket (n : ℕ) : Ticket (value g180_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_2 : Form := ⟨74796520754578069526925106,130563988518379950868267008⟩
private theorem g180_2_ticket (n : ℕ) : Ticket (value g180_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_3 : Form := ⟨779130424526854867257394,1360041547066457821544448⟩
private theorem g180_3_ticket (n : ℕ) : Ticket (value g180_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_4 : Form := ⟨673168686791202627914601010,1175075896665419557814403072⟩
private theorem g180_4_ticket (n : ℕ) : Ticket (value g180_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_5 : Form := ⟨12117036362241647339775509554,21151366139977552040659255296⟩
private theorem g180_5_ticket (n : ℕ) : Ticket (value g180_5 n) := by
  let donor := Row314JointCheap.book243_123[14]'(by decide +kernel)
  let origin := Row314FootRank.b81_73[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g180_5) (g:=donor) (e:=origin)
    .of243_123 (List.getElem_mem (by decide +kernel))
    .of81_73 (List.getElem_mem (by decide +kernel))
    ⟨156734298633225873,273593677362757632⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g180_6 : Form := ⟨57443727939515957763831439666,100273143182115802266829062144⟩
private theorem g180_6_ticket (n : ℕ) : Ticket (value g180_6 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_6) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_7 : Form := ⟨48468145448966589363213436978,84605464559910208162637021184⟩
private theorem g180_7_ticket (n : ℕ) : Ticket (value g180_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_8 : Form := ⟨61342496583848339662821542194,107078791083636357205837479936⟩
private theorem g180_8_ticket (n : ℕ) : Ticket (value g180_8 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_8) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_9 : Form := ⟨12765272875447990614171095602,22282920707136844948184236032⟩
private theorem g180_9_ticket (n : ℕ) : Ticket (value g180_9 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_9) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_10 : Form := ⟨48468145448966589399257915698,84605464559910208162637021184⟩
private theorem g180_10_ticket (n : ℕ) : Ticket (value g180_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g180_11 : Form := ⟨9573954656585992967758678066,16712190530352633711138177024⟩
private theorem g180_11_ticket (n : ℕ) : Ticket (value g180_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g180_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1173:11. -/
theorem pay180 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer180 n)) : Q P (buyer180 n) := by
  apply transfer inv low (by constructor <;> unfold buyer180 <;> omega) (by unfold buyer180; omega)
  intro budget
  have paid0 : Q P (value g180_0 n) :=
    cheap (x:=buyer180 n) low (g180_0_ticket n)
      (by unfold buyer180 g180_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g180_0 ⟨564148185571950661865,984770902183611232881⟩ ⟨188049395190650220629,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g180_1 n) :=
    cheap (x:=buyer180 n) low (g180_1_ticket n)
      (by unfold buyer180 g180_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g180_1 ⟨564148185571950661865,984770902183611232881⟩ ⟨257955274609945433,450283905890997363⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g180_2 n) :=
    cheap (x:=buyer180 n) low (g180_2_ticket n)
      (by unfold buyer180 g180_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g180_2 ⟨257955274609945433,450283905890997363⟩ ⟨773865823829836304,1350851717672992089⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g180_3 n) :=
    cheap (x:=buyer180 n) low (g180_3_ticket n)
      (by unfold buyer180 g180_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g180_3 ⟨773865823829836304,1350851717672992089⟩ ⟨28661697178882826,50031545098999707⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g180_4 n) :=
    cheap (x:=buyer180 n) low (g180_4_ticket n)
      (by unfold buyer180 g180_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g180_4 ⟨2321597471489508896,4052555153018976267⟩ ⟨28661697178882826,50031545098999707⟩
    82 82 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g180_5 n) :=
    cheap (x:=buyer180 n) low (g180_5_ticket n)
      (by unfold buyer180 g180_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g180_5 ⟨2321597471489508895,4052555153018976267⟩ ⟨2321597471489508896,4052555153018976267⟩
    83 83 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g180_6 n) :=
    cheap (x:=buyer180 n) low (g180_6_ticket n)
      (by unfold buyer180 g180_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g180_6 ⟨2321597471489508895,4052555153018976267⟩ ⟨5077333670147555953178,8862938119652501095929⟩
    90 90 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g180_7 n) :=
    cheap (x:=buyer180 n) low (g180_7_ticket n)
      (by unfold buyer180 g180_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g180_7 ⟨45696003031328003578577,79766443076872509863361⟩ ⟨5077333670147555953178,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g180_8 n) :=
    cheap (x:=buyer180 n) low (g180_8_ticket n)
      (by unfold buyer180 g180_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g180_8 ⟨45696003031328003578577,79766443076872509863361⟩ ⟨15232001010442667859527,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g180_9 n) :=
    cheap (x:=buyer180 n) low (g180_9_ticket n)
      (by unfold buyer180 g180_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g180_9 ⟨15232001010442667859527,26588814358957503287787⟩ ⟨62683131730216740212,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g180_10 n) :=
    cheap (x:=buyer180 n) low (g180_10_ticket n)
      (by unfold buyer180 g180_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g180_10 ⟨62683131730216740212,109418989131512359209⟩ ⟨1692444556715851985651,2954312706550833698643⟩
    85 85 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g180_11 n) :=
    cheap (x:=buyer180 n) low (g180_11_ticket n)
      (by unfold buyer180 g180_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g180_11 ⟨1692444556715851985651,2954312706550833698643⟩ ⟨15232001010442667870897,26588814358957503287787⟩
    89 89 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b180 ⟨15232001010442667870897,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b180) ⟨188049395190650220629,328256967394537077627⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b180 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer181 (n : ℕ) : ℕ := 89711715995682470290+149587343098087735296*n
private def b181 : Form := ⟨89711715995682470290,149587343098087735296⟩
private def g181_0 : Form := ⟨88090737601622379332407858,146884487083177444726800384⟩
private theorem g181_0_ticket (n : ℕ) : Ticket (value g181_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g181_1 : Form := ⟨22551228826015329109147781170,37602428693293425850060898304⟩
private theorem g181_1_ticket (n : ℕ) : Ticket (value g181_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g181_2 : Form := ⟨6020451347960879487587787058,10038636664090908488047263744⟩
private theorem g181_2_ticket (n : ℕ) : Ticket (value g181_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g181_3 : Form := ⟨20045536734235848097273088050,33424381060705267422276354048⟩
private theorem g181_3_ticket (n : ℕ) : Ticket (value g181_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g181_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1228:11. -/
theorem pay181 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer181 n)) : Q P (buyer181 n) := by
  apply transfer inv low (by constructor <;> unfold buyer181 <;> omega) (by unfold buyer181; omega)
  intro budget
  have paid0 : Q P (value g181_0 n) :=
    cheap (x:=buyer181 n) low (g181_0_ticket n)
      (by unfold buyer181 g181_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g181_0 ⟨2430430739759061482,4052555153018976267⟩ ⟨65621629973494660013,109418989131512359209⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g181_1 n) :=
    cheap (x:=buyer181 n) low (g181_1_ticket n)
      (by unfold buyer181 g181_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g181_1 ⟨2430430739759061482,4052555153018976267⟩ ⟨810143579919687161,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g181_2 n) :=
    cheap (x:=buyer181 n) low (g181_2_ticket n)
      (by unfold buyer181 g181_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g181_2 ⟨15946056083559202382612,26588814358957503287787⟩ ⟨810143579919687161,1350851717672992089⟩
    74 74 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g181_3 n) :=
    cheap (x:=buyer181 n) low (g181_3_ticket n)
      (by unfold buyer181 g181_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g181_3 ⟨15946056083559202382612,26588814358957503287787⟩ ⟨15946056083559202383023,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b181 ⟨15946056083559202383023,26588814358957503287787⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b181) ⟨65621629973494660013,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b181 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


abbrev buyer182 (n : ℕ) : ℕ := 90149960164915149202+149587343098087735296*n
private def b182 : Form := ⟨90149960164915149202,149587343098087735296⟩
private def g182_0 : Form := ⟨88521063247373875752505906,146884487083177444726800384⟩
private theorem g182_0_ticket (n : ℕ) : Ticket (value g182_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g182_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g182_1 : Form := ⟨9560274830716378581388136242,15863524604983164030494441472⟩
private theorem g182_1_ticket (n : ℕ) : Ticket (value g182_1 n) := by
  let donor := Row314JointCheap.book729_600[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_568[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g182_1) (g:=donor) (e:=origin)
    .of729_600 (List.getElem_mem (by decide +kernel))
    .of729_568 (List.getElem_mem (by decide +kernel))
    ⟨84420264479993701699,140079962809731907584⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g182_2 : Form := ⟨24199445665250833283991981874,40154546656363633952189054976⟩
private theorem g182_2_ticket (n : ℕ) : Ticket (value g182_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g182_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g182_3 : Form := ⟨53715892601665688160669831730,89131682828547379792736944128⟩
private theorem g182_3_ticket (n : ℕ) : Ticket (value g182_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g182_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1234:11. -/
theorem pay182 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer182 n)) : Q P (buyer182 n) := by
  apply transfer inv low (by constructor <;> unfold buyer182 <;> omega) (by unfold buyer182; omega)
  intro budget
  have paid0 : Q P (value g182_0 n) :=
    cheap (x:=buyer182 n) low (g182_0_ticket n)
      (by unfold buyer182 g182_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g182_0 ⟨197826580254647662877,328256967394537077627⟩ ⟨593479740763942988647,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g182_1 n) :=
    cheap (x:=buyer182 n) low (g182_1_ticket n)
      (by unfold buyer182 g182_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g182_1 ⟨197826580254647662877,328256967394537077627⟩ ⟨65942193418215887627,109418989131512359209⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g182_2 n) :=
    cheap (x:=buyer182 n) low (g182_2_ticket n)
      (by unfold buyer182 g182_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g182_2 ⟨144215577005638146235982,239299329230617529590083⟩ ⟨65942193418215887627,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g182_3 n) :=
    cheap (x:=buyer182 n) low (g182_3_ticket n)
      (by unfold buyer182 g182_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g182_3 ⟨1780439222291828965937,2954312706550833698643⟩ ⟨144215577005638146235982,239299329230617529590083⟩
    93 93 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b182 ⟨1780439222291828965937,2954312706550833698643⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b182) ⟨593479740763942988647,984770902183611232881⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b182 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer183 (n : ℕ) : ℕ := 106438035121396382098+149587343098087735296*n
private def b183 : Form := ⟨106438035121396382098,149587343098087735296⟩
private def g183_0 : Form := ⟨5016711987894615649575201586,7050455379992517346886418432⟩
private theorem g183_0_ticket (n : ℕ) : Ticket (value g183_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_1 : Form := ⟨47565861811148948380828715314,66848762121410534844552708096⟩
private theorem g183_1_ticket (n : ℕ) : Ticket (value g183_1 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_1) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_2 : Form := ⟨10033423975789231299084792370,14100910759985034693772836864⟩
private theorem g183_2_ticket (n : ℕ) : Ticket (value g183_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_3 : Form := ⟨23782930905574474190423211826,33424381060705267422276354048⟩
private theorem g183_3_ticket (n : ℕ) : Ticket (value g183_3 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_3) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_4 : Form := ⟨60200543854735387796811096370,84605464559910208162637021184⟩
private theorem g183_4_ticket (n : ℕ) : Ticket (value g183_4 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_4) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g183_5 : Form := ⟨11891465452787237095670417458,16712190530352633711138177024⟩
private theorem g183_5_ticket (n : ℕ) : Ticket (value g183_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g183_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1457:11. -/
theorem pay183 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer183 n)) : Q P (buyer183 n) := by
  apply transfer inv low (by constructor <;> unfold buyer183 <;> omega) (by unfold buyer183; omega)
  intro budget
  have paid0 : Q P (value g183_0 n) :=
    cheap (x:=buyer183 n) low (g183_0_ticket n)
      (by unfold buyer183 g183_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g183_0 ⟨25952156037896060215,36472996377170786403⟩ ⟨77856468113688180647,109418989131512359209⟩
    83 83 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g183_1 n) :=
    cheap (x:=buyer183 n) low (g183_1_ticket n)
      (by unfold buyer183 g183_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g183_1 ⟨25952156037896060215,36472996377170786403⟩ ⟨233569404341064541931,328256967394537077627⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g183_2 n) :=
    cheap (x:=buyer183 n) low (g183_2_ticket n)
      (by unfold buyer183 g183_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g183_2 ⟨41376119270806560409344773,58149737003040059690390169⟩ ⟨233569404341064541931,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g183_3 n) :=
    cheap (x:=buyer183 n) low (g183_3_ticket n)
      (by unfold buyer183 g183_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g183_3 ⟨25952156037896060216,36472996377170786403⟩ ⟨41376119270806560409344773,58149737003040059690390169⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g183_4 n) :=
    cheap (x:=buyer183 n) low (g183_4_ticket n)
      (by unfold buyer183 g183_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g183_4 ⟨25952156037896060216,36472996377170786403⟩ ⟨18919121751626227897099,26588814358957503287787⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g183_5 n) :=
    cheap (x:=buyer183 n) low (g183_5_ticket n)
      (by unfold buyer183 g183_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g183_5 ⟨18919121751626227897099,26588814358957503287787⟩ ⟨170272095764636051074192,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b183 ⟨170272095764636051074192,239299329230617529590083⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b183) ⟨77856468113688180647,109418989131512359209⟩
    48 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b183 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths22
