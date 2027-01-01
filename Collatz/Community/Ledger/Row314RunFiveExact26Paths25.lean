import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths25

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


abbrev buyer200 (n : ℕ) : ℕ := 6559035621861052512658+38294359833110460235776*n
private def b200 : Form := ⟨6559035621861052512658,38294359833110460235776⟩
private def g200_0 : Form := ⟨1854870353197843173538957664050,10829499463668506644817538711552⟩
private theorem g200_0_ticket (n : ℕ) : Ticket (value g200_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_1 : Form := ⟨1954102100488262767185082541362,11408855402054064613470328848384⟩
private theorem g200_1_ticket (n : ℕ) : Ticket (value g200_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_2 : Form := ⟨115929397074865198345237598770,676843716479281665301096169472⟩
private theorem g200_2_ticket (n : ℕ) : Ticket (value g200_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_3 : Form := ⟨2086729147347573570215288338738,12183186896627069975419731050496⟩
private theorem g200_3_ticket (n : ℕ) : Ticket (value g200_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_4 : Form := ⟨51524176477717865931241687858,300819429546347406800487186432⟩
private theorem g200_4_ticket (n : ℕ) : Ticket (value g200_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_5 : Form := ⟨115929397074865198345933162546,676843716479281665301096169472⟩
private theorem g200_5_ticket (n : ℕ) : Ticket (value g200_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_6 : Form := ⟨2198364863049295613083092307762,12834962327310822690154119954432⟩
private theorem g200_6_ticket (n : ℕ) : Ticket (value g200_6 n) := by
  let r := Row314JointInterior.b41472_6834[13]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_6) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g200_7 : Form := ⟨91598535960387317211792017458,534790096971284278756421664768⟩
private theorem g200_7_ticket (n : ℕ) : Ticket (value g200_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g200_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:44899:18. -/
theorem pay200 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer200 n)) : Q P (buyer200 n) := by
  apply transfer inv low (by constructor <;> unfold buyer200 <;> omega) (by unfold buyer200; omega)
  intro budget
  have paid0 : Q P (value g200_0 n) :=
    cheap (x:=buyer200 n) low (g200_0_ticket n)
      (by unfold buyer200 g200_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g200_0 ⟨13662349856492235654457,79766443076872509863361⟩ ⟨122961148708430120890117,717897987691852588770249⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g200_1 n) :=
    cheap (x:=buyer200 n) low (g200_1_ticket n)
      (by unfold buyer200 g200_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g200_1 ⟨13662349856492235654464,79766443076872509863361⟩ ⟨13662349856492235654457,79766443076872509863361⟩
    100 100 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g200_2 n) :=
    cheap (x:=buyer200 n) low (g200_2_ticket n)
      (by unfold buyer200 g200_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g200_2 ⟨13662349856492235654464,79766443076872509863361⟩ ⟨1518038872943581739375,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g200_3 n) :=
    cheap (x:=buyer200 n) low (g200_3_ticket n)
      (by unfold buyer200 g200_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g200_3 ⟨40987049569476706963061,239299329230617529590083⟩ ⟨1518038872943581739375,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g200_4 n) :=
    cheap (x:=buyer200 n) low (g200_4_ticket n)
      (by unfold buyer200 g200_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g200_4 ⟨56223661960873397756,328256967394537077627⟩ ⟨40987049569476706963061,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g200_5 n) :=
    cheap (x:=buyer200 n) low (g200_5_ticket n)
      (by unfold buyer200 g200_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g200_5 ⟨56223661960873397756,328256967394537077627⟩ ⟨1518038872943581739384,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g200_6 n) :=
    cheap (x:=buyer200 n) low (g200_6_ticket n)
      (by unfold buyer200 g200_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g200_6 ⟨122961148708430120890103,717897987691852588770249⟩ ⟨1518038872943581739384,8862938119652501095929⟩
    97 97 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g200_7 n) :=
    cheap (x:=buyer200 n) low (g200_7_ticket n)
      (by unfold buyer200 g200_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g200_7 ⟨122961148708430120890103,717897987691852588770249⟩ ⟨368883446125290362670340,2153693963075557766310747⟩
    94 94 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b200 ⟨368883446125290362670340,2153693963075557766310747⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b200) ⟨122961148708430120890117,717897987691852588770249⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b200 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer201 (n : ℕ) : ℕ := 8265266254073615743378+38294359833110460235776*n
private def b201 : Form := ⟨8265266254073615743378,38294359833110460235776⟩
private def g201_0 : Form := ⟨2462431229119822042565535425842,11408855402054064613470328848384⟩
private theorem g201_0_ticket (n : ℕ) : Ticket (value g201_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_1 : Form := ⟨146086618329130067465708802610,676843716479281665301096169472⟩
private theorem g201_1_ticket (n : ℕ) : Ticket (value g201_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_2 : Form := ⟨2629559129924341214383770007858,12183186896627069975419731050496⟩
private theorem g201_2_ticket (n : ℕ) : Ticket (value g201_2 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_3 : Form := ⟨64927385924057807762562222898,300819429546347406800487186432⟩
private theorem g201_3_ticket (n : ℕ) : Ticket (value g201_3 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_4 : Form := ⟨923411710919933265961611196210,4278320775770274230051373318144⟩
private theorem g201_4_ticket (n : ℕ) : Ticket (value g201_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_5 : Form := ⟨41086861405067831474983440178,190362295259797968365933297664⟩
private theorem g201_5_ticket (n : ℕ) : Ticket (value g201_5 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g201_5) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨362810041331077782974,1680959553716782891008⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g201_6 : Form := ⟨2218690515873662899649097486130,10279563944029090291760398073856⟩
private theorem g201_6_ticket (n : ℕ) : Ticket (value g201_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g201_7 : Form := ⟨4924862458239644085129409499698,22817710804108129226940657696768⟩
private theorem g201_7_ticket (n : ℕ) : Ticket (value g201_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g201_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:56579:18. -/
theorem pay201 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer201 n)) : Q P (buyer201 n) := by
  apply transfer inv low (by constructor <;> unfold buyer201 <;> omega) (by unfold buyer201; omega)
  intro budget
  have paid0 : Q P (value g201_0 n) :=
    cheap (x:=buyer201 n) low (g201_0_ticket n)
      (by unfold buyer201 g201_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g201_0 ⟨17216396697685896067076,79766443076872509863361⟩ ⟨637644322136514669151,2954312706550833698643⟩
    100 100 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g201_1 n) :=
    cheap (x:=buyer201 n) low (g201_1_ticket n)
      (by unfold buyer201 g201_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g201_1 ⟨17216396697685896067076,79766443076872509863361⟩ ⟨637644322136514669149,2954312706550833698643⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g201_2 n) :=
    cheap (x:=buyer201 n) low (g201_2_ticket n)
      (by unfold buyer201 g201_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g201_2 ⟨51649190093057688200906,239299329230617529590083⟩ ⟨637644322136514669149,2954312706550833698643⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g201_3 n) :=
    cheap (x:=buyer201 n) low (g201_3_ticket n)
      (by unfold buyer201 g201_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g201_3 ⟨23616456375426469228,109418989131512359209⟩ ⟨51649190093057688200906,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g201_4 n) :=
    cheap (x:=buyer201 n) low (g201_4_ticket n)
      (by unfold buyer201 g201_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g201_4 ⟨23616456375426469228,109418989131512359209⟩ ⟨1912932966409544007452,8862938119652501095929⟩
    97 97 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g201_5 n) :=
    cheap (x:=buyer201 n) low (g201_5_ticket n)
      (by unfold buyer201 g201_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g201_5 ⟨5738798899228632022355,26588814358957503287787⟩ ⟨1912932966409544007452,8862938119652501095929⟩
    83 83 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g201_6 n) :=
    cheap (x:=buyer201 n) low (g201_6_ticket n)
      (by unfold buyer201 g201_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g201_6 ⟨37652259577839054698668376,174449211009120179071170507⟩ ⟨5738798899228632022355,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g201_7 n) :=
    cheap (x:=buyer201 n) low (g201_7_ticket n)
      (by unfold buyer201 g201_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g201_7 ⟨1394528132512557581432681,6461081889226673298932241⟩ ⟨37652259577839054698668376,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b201 ⟨1394528132512557581432681,6461081889226673298932241⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b201) ⟨637644322136514669151,2954312706550833698643⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b201 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer202 (n : ℕ) : ℕ := 10597893885509421365650+38294359833110460235776*n
private def b202 : Form := ⟨10597893885509421365650,38294359833110460235776⟩
private def g202_0 : Form := ⟨10406403210960524249075061298,37602428693293425850060898304⟩
private theorem g202_0_ticket (n : ℕ) : Ticket (value g202_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_1 : Form := ⟨2664039222005894207763267061810,9626221745483117017615589965824⟩
private theorem g202_1_ticket (n : ℕ) : Ticket (value g202_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_2 : Form := ⟨3371674640351209856701109051698,12183186896627069975419731050496⟩
private theorem g202_2_ticket (n : ℕ) : Ticket (value g202_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_3 : Form := ⟨4736069728010478591580138779442,17113283103081096920205493272576⟩
private theorem g202_3_ticket (n : ℕ) : Ticket (value g202_3 n) := by
  let r := Row314JointInterior.b4608_1202[21]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_3) (r:=r) .b4608_1202Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_4 : Form := ⟨3793133970395111088788768688178,13706085258705453722347197431808⟩
private theorem g202_4_ticket (n : ℕ) : Ticket (value g202_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g202_5 : Form := ⟨148002179000327455986883364914,534790096971284278756421664768⟩
private theorem g202_5_ticket (n : ℕ) : Ticket (value g202_5 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g202_5) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:72547:18. -/
theorem pay202 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer202 n)) : Q P (buyer202 n) := by
  apply transfer inv low (by constructor <;> unfold buyer202 <;> omega) (by unfold buyer202; omega)
  intro budget
  have paid0 : Q P (value g202_0 n) :=
    cheap (x:=buyer202 n) low (g202_0_ticket n)
      (by unfold buyer202 g202_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g202_0 ⟨90844513990765980161,328256967394537077627⟩ ⟨66225650699268399537328,239299329230617529590083⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g202_1 n) :=
    cheap (x:=buyer202 n) low (g202_1_ticket n)
      (by unfold buyer202 g202_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g202_1 ⟨90844513990765980161,328256967394537077627⟩ ⟨272533541972297940485,984770902183611232881⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g202_2 n) :=
    cheap (x:=buyer202 n) low (g202_2_ticket n)
      (by unfold buyer202 g202_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g202_2 ⟨7358405633252044393040,26588814358957503287787⟩ ⟨272533541972297940485,984770902183611232881⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g202_3 n) :=
    cheap (x:=buyer202 n) low (g202_3_ticket n)
      (by unfold buyer202 g202_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g202_3 ⟨7358405633252044393040,26588814358957503287787⟩ ⟨7358405633252044393036,26588814358957503287787⟩
    99 99 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g202_4 n) :=
    cheap (x:=buyer202 n) low (g202_4_ticket n)
      (by unfold buyer202 g202_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g202_4 ⟨7358405633252044393036,26588814358957503287787⟩ ⟨22075216899756133179107,79766443076872509863361⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g202_5 n) :=
    cheap (x:=buyer202 n) low (g202_5_ticket n)
      (by unfold buyer202 g202_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g202_5 ⟨22075216899756133179107,79766443076872509863361⟩ ⟨5364277706640740362523335,19383245667680019896796723⟩
    94 94 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b202 ⟨5364277706640740362523335,19383245667680019896796723⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b202) ⟨66225650699268399537328,239299329230617529590083⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b202 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.trans (edge5)))))).symm.trans hi.symm)


abbrev buyer203 (n : ℕ) : ℕ := 11944179973392210983314+38294359833110460235776*n
private def b203 : Form := ⟨11944179973392210983314,38294359833110460235776⟩
private def g203_0 : Form := ⟨11728363594709121251616264754,37602428693293425850060898304⟩
private theorem g203_0_ticket (n : ℕ) : Ticket (value g203_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_1 : Form := ⟨3002461080245535040413815146546,9626221745483117017615589965824⟩
private theorem g203_1_ticket (n : ℕ) : Ticket (value g203_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_2 : Form := ⟨801560349425901505540237631794,2569890986007272572940099518464⟩
private theorem g203_2_ticket (n : ℕ) : Ticket (value g203_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_3 : Form := ⟨633331634114292547587348252466,2030531149437844995903288508416⟩
private theorem g203_3_ticket (n : ℕ) : Ticket (value g203_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_4 : Form := ⟨3607021572416556774931187711794,11564509437032726578230447833088⟩
private theorem g203_4_ticket (n : ℕ) : Ticket (value g203_4 n) := by
  let r := Row314JointInterior.b41472_34660[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_4) (r:=r) .b41472_34660Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_5 : Form := ⟨676316544828104395299597619762,2168345519443636233418208968704⟩
private theorem g203_5_ticket (n : ℕ) : Ticket (value g203_5 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_5) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_6 : Form := ⟨3851834071716313313854737853234,12349405341206334485639643267072⟩
private theorem g203_6_ticket (n : ℕ) : Ticket (value g203_6 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_6) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_7 : Form := ⟨380428056465808722356023478578,1219694354687045381297742544896⟩
private theorem g203_7_ticket (n : ℕ) : Ticket (value g203_7 n) := by
  let r := Row314JointInterior.b124416_46258[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_7) (r:=r) .b124416_46258Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_8 : Form := ⟨3206241397703606022160747056946,10279563944029090291760398073856⟩
private theorem g203_8_ticket (n : ℕ) : Ticket (value g203_8 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_8) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g203_9 : Form := ⟨7116944782804231206907033719346,22817710804108129226940657696768⟩
private theorem g203_9_ticket (n : ℕ) : Ticket (value g203_9 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g203_9) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:81763:18. -/
theorem pay203 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer203 n)) : Q P (buyer203 n) := by
  apply transfer inv low (by constructor <;> unfold buyer203 <;> omega) (by unfold buyer203; omega)
  intro budget
  have paid0 : Q P (value g203_0 n) :=
    cheap (x:=buyer203 n) low (g203_0_ticket n)
      (by unfold buyer203 g203_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g203_0 ⟨2764389546019714706000,8862938119652501095929⟩ ⟨24879505914177432353993,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g203_1 n) :=
    cheap (x:=buyer203 n) low (g203_1_ticket n)
      (by unfold buyer203 g203_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g203_1 ⟨2764389546019714706000,8862938119652501095929⟩ ⟨307154394002190522890,984770902183611232881⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g203_2 n) :=
    cheap (x:=buyer203 n) low (g203_2_ticket n)
      (by unfold buyer203 g203_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g203_2 ⟨18137159811435348186056765,58149737003040059690390169⟩ ⟨307154394002190522890,984770902183611232881⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g203_3 n) :=
    cheap (x:=buyer203 n) low (g203_3_ticket n)
      (by unfold buyer203 g203_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g203_3 ⟨307154394002190522889,984770902183611232881⟩ ⟨18137159811435348186056765,58149737003040059690390169⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g203_4 n) :=
    cheap (x:=buyer203 n) low (g203_4_ticket n)
      (by unfold buyer203 g203_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g203_4 ⟨307154394002190522889,984770902183611232881⟩ ⟨2015239979048372020673039,6461081889226673298932241⟩
    81 81 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g203_5 n) :=
    cheap (x:=buyer203 n) low (g203_5_ticket n)
      (by unfold buyer203 g203_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g203_5 ⟨2015239979048372020673039,6461081889226673298932241⟩ ⟨671746659682790673557696,2153693963075557766310747⟩
    77 77 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g203_6 n) :=
    cheap (x:=buyer203 n) low (g203_6_ticket n)
      (by unfold buyer203 g203_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g203_6 ⟨671746659682790673557696,2153693963075557766310747⟩ ⟨489703314908754401023548112,1570042899082081611640534563⟩
    70 70 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g203_7 n) :=
    cheap (x:=buyer203 n) low (g203_7_ticket n)
      (by unfold buyer203 g203_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g203_7 ⟨74638517742532297061966,239299329230617529590083⟩ ⟨489703314908754401023548112,1570042899082081611640534563⟩
    73 73 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g203_8 n) :=
    cheap (x:=buyer203 n) low (g203_8_ticket n)
      (by unfold buyer203 g203_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g203_8 ⟨54411479434306044558166814,174449211009120179071170507⟩ ⟨74638517742532297061966,239299329230617529590083⟩
    84 84 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g203_9 n) :=
    cheap (x:=buyer203 n) low (g203_9_ticket n)
      (by unfold buyer203 g203_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g203_9 ⟨223915553227596891185930,717897987691852588770249⟩ ⟨54411479434306044558166814,174449211009120179071170507⟩
    101 101 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b203 ⟨223915553227596891185930,717897987691852588770249⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b203) ⟨24879505914177432353993,79766443076872509863361⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b203 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm)))))))))).symm.trans hi.symm)


abbrev buyer204 (n : ℕ) : ℕ := 13290466061275000600978+38294359833110460235776*n
private def b204 : Form := ⟨13290466061275000600978,38294359833110460235776⟩
private def g204_0 : Form := ⟨13050323978457718254157468210,37602428693293425850060898304⟩
private theorem g204_0_ticket (n : ℕ) : Ticket (value g204_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_1 : Form := ⟨3340882938485175873064363231282,9626221745483117017615589965824⟩
private theorem g204_1_ticket (n : ℕ) : Ticket (value g204_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_2 : Form := ⟨891908079402719681932663005490,2569890986007272572940099518464⟩
private theorem g204_2_ticket (n : ℕ) : Ticket (value g204_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_3 : Form := ⟨704717494836716785724573239090,2030531149437844995903288508416⟩
private theorem g204_3_ticket (n : ℕ) : Ticket (value g204_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_4 : Form := ⟨3567632317610878727730448551730,10279563944029090291760398073856⟩
private theorem g204_4_ticket (n : ℕ) : Ticket (value g204_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g204_5 : Form := ⟨7919129928261157625041666216498,22817710804108129226940657696768⟩
private theorem g204_5_ticket (n : ℕ) : Ticket (value g204_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g204_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:90979:18. -/
theorem pay204 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer204 n)) : Q P (buyer204 n) := by
  apply transfer inv low (by constructor <;> unfold buyer204 <;> omega) (by unfold buyer204; omega)
  intro budget
  have paid0 : Q P (value g204_0 n) :=
    cheap (x:=buyer204 n) low (g204_0_ticket n)
      (by unfold buyer204 g204_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g204_0 ⟨341775246032083105295,984770902183611232881⟩ ⟨3075977214288747947653,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g204_1 n) :=
    cheap (x:=buyer204 n) low (g204_1_ticket n)
      (by unfold buyer204 g204_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g204_1 ⟨341775246032083105295,984770902183611232881⟩ ⟨113925082010694368432,328256967394537077627⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g204_2 n) :=
    cheap (x:=buyer204 n) low (g204_2_ticket n)
      (by unfold buyer204 g204_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g204_2 ⟨249154154357388583759840,717897987691852588770249⟩ ⟨113925082010694368432,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g204_3 n) :=
    cheap (x:=buyer204 n) low (g204_3_ticket n)
      (by unfold buyer204 g204_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g204_3 ⟨9227931642866243842958,26588814358957503287787⟩ ⟨249154154357388583759840,717897987691852588770249⟩
    88 88 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g204_4 n) :=
    cheap (x:=buyer204 n) low (g204_4_ticket n)
      (by unfold buyer204 g204_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g204_4 ⟨6727162167649491761515295,19383245667680019896796723⟩ ⟨9227931642866243842958,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g204_5 n) :=
    cheap (x:=buyer204 n) low (g204_5_ticket n)
      (by unfold buyer204 g204_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g204_5 ⟨2242387389216497253838955,6461081889226673298932241⟩ ⟨6727162167649491761515295,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b204 ⟨2242387389216497253838955,6461081889226673298932241⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b204) ⟨3075977214288747947653,8862938119652501095929⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b204 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer205 (n : ℕ) : ℕ := 13589640747471176071570+38294359833110460235776*n
private def b205 : Form := ⟨13589640747471176071570,38294359833110460235776⟩
private def g205_0 : Form := ⟨4048696646959126192314400728370,11408855402054064613470328848384⟩
private theorem g205_0_ticket (n : ℕ) : Ticket (value g205_0 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_1 : Form := ⟨240193673147233316584110723634,676843716479281665301096169472⟩
private theorem g205_1_ticket (n : ℕ) : Ticket (value g205_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_2 : Form := ⟨4323486116650199698515004586290,12183186896627069975419731050496⟩
private theorem g205_2_ticket (n : ℕ) : Ticket (value g205_2 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_2) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_3 : Form := ⟨106752743620992585148518632242,300819429546347406800487186432⟩
private theorem g205_3_ticket (n : ℕ) : Ticket (value g205_3 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_4 : Form := ⟨1518261242609672322117435684658,4278320775770274230051373318144⟩
private theorem g205_4_ticket (n : ℕ) : Ticket (value g205_4 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_4) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_5 : Form := ⟨126521770217472693509779869490,356526731314189519170947776512⟩
private theorem g205_5_ticket (n : ℕ) : Ticket (value g205_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g205_6 : Form := ⟨189782655326209040264728807474,534790096971284278756421664768⟩
private theorem g205_6_ticket (n : ℕ) : Ticket (value g205_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g205_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:93027:18. -/
theorem pay205 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer205 n)) : Q P (buyer205 n) := by
  apply transfer inv low (by constructor <;> unfold buyer205 <;> omega) (by unfold buyer205; omega)
  intro budget
  have paid0 : Q P (value g205_0 n) :=
    cheap (x:=buyer205 n) low (g205_0_ticket n)
      (by unfold buyer205 g205_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g205_0 ⟨1048406306116177704155,2954312706550833698643⟩ ⟨84920910795410394036554,239299329230617529590083⟩
    100 100 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g205_1 n) :=
    cheap (x:=buyer205 n) low (g205_1_ticket n)
      (by unfold buyer205 g205_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g205_1 ⟨1048406306116177704155,2954312706550833698643⟩ ⟨3145218918348533112455,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g205_2 n) :=
    cheap (x:=buyer205 n) low (g205_2_ticket n)
      (by unfold buyer205 g205_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g205_2 ⟨9435656755045599337360,26588814358957503287787⟩ ⟨3145218918348533112455,8862938119652501095929⟩
    89 89 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g205_3 n) :=
    cheap (x:=buyer205 n) low (g205_3_ticket n)
      (by unfold buyer205 g205_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g205_3 ⟨349468768705392568054,984770902183611232881⟩ ⟨9435656755045599337360,26588814358957503287787⟩
    90 90 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g205_4 n) :=
    cheap (x:=buyer205 n) low (g205_4_ticket n)
      (by unfold buyer205 g205_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g205_4 ⟨349468768705392568054,984770902183611232881⟩ ⟨3145218918348533112464,8862938119652501095929⟩
    97 97 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g205_5 n) :=
    cheap (x:=buyer205 n) low (g205_5_ticket n)
      (by unfold buyer205 g205_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g205_5 ⟨9435656755045599337394,26588814358957503287787⟩ ⟨3145218918348533112464,8862938119652501095929⟩
    95 95 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g205_6 n) :=
    cheap (x:=buyer205 n) low (g205_6_ticket n)
      (by unfold buyer205 g205_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g205_6 ⟨9435656755045599337394,26588814358957503287787⟩ ⟨2292864591476080638986860,6461081889226673298932241⟩
    94 94 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b205 ⟨2292864591476080638986860,6461081889226673298932241⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b205) ⟨84920910795410394036554,239299329230617529590083⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b205 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer206 (n : ℕ) : ℕ := 22864056019552615659922+38294359833110460235776*n
private def b206 : Form := ⟨22864056019552615659922,38294359833110460235776⟩
private def g206_0 : Form := ⟨6465868171712949518402675318578,10829499463668506644817538711552⟩
private theorem g206_0_ticket (n : ℕ) : Ticket (value g206_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g206_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g206_1 : Form := ⟨1915812791618651709156345079090,3208740581827705672538529988608⟩
private theorem g206_1_ticket (n : ℕ) : Ticket (value g206_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g206_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g206_2 : Form := ⟨6904713716570420213255155311922,11564509437032726578230447833088⟩
private theorem g206_2_ticket (n : ℕ) : Ticket (value g206_2 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g206_2) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g206_3 : Form := ⟨22989753499423820509876090343986,38504886981932468070462359863296⟩
private theorem g206_3_ticket (n : ℕ) : Ticket (value g206_3 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g206_3) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:156515:18. -/
theorem pay206 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer206 n)) : Q P (buyer206 n) := by
  apply transfer inv low (by constructor <;> unfold buyer206 <;> omega) (by unfold buyer206; omega)
  intro budget
  have paid0 : Q P (value g206_0 n) :=
    cheap (x:=buyer206 n) low (g206_0_ticket n)
      (by unfold buyer206 g206_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g206_0 ⟨47625405697816858994717,79766443076872509863361⟩ ⟨15875135232605619664906,26588814358957503287787⟩
    92 92 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g206_1 n) :=
    cheap (x:=buyer206 n) low (g206_1_ticket n)
      (by unfold buyer206 g206_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g206_1 ⟨1763903914733957740546,2954312706550833698643⟩ ⟨47625405697816858994717,79766443076872509863361⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g206_2 n) :=
    cheap (x:=buyer206 n) low (g206_2_ticket n)
      (by unfold buyer206 g206_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g206_2 ⟨142876217093450576984147,239299329230617529590083⟩ ⟨1763903914733957740546,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g206_3 n) :=
    cheap (x:=buyer206 n) low (g206_3_ticket n)
      (by unfold buyer206 g206_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g206_3 ⟨428628651280351730952446,717897987691852588770249⟩ ⟨142876217093450576984147,239299329230617529590083⟩
    97 97 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b206 ⟨428628651280351730952446,717897987691852588770249⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b206) ⟨15875135232605619664906,26588814358957503287787⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b206 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer207 (n : ℕ) : ℕ := 23911167421239229806994+38294359833110460235776*n
private def b207 : Form := ⟨23911167421239229806994,38294359833110460235776⟩
private def g207_0 : Form := ⟨23479122561363316829760295474,37602428693293425850060898304⟩
private theorem g207_0_ticket (n : ℕ) : Ticket (value g207_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_1 : Form := ⟨1502663843927252277104817562930,2406555436370779254403897491456⟩
private theorem g207_1_ticket (n : ℕ) : Ticket (value g207_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_2 : Form := ⟨8558140173616928984448444961330,13706085258705453722347197431808⟩
private theorem g207_2_ticket (n : ℕ) : Ticket (value g207_2 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_2) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_3 : Form := ⟨6418605130212696738335871455026,10279563944029090291760398073856⟩
private theorem g207_3_ticket (n : ℕ) : Ticket (value g207_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g207_4 : Form := ⟨14247479409088021590325989249586,22817710804108129226940657696768⟩
private theorem g207_4_ticket (n : ℕ) : Ticket (value g207_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g207_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:163683:18. -/
theorem pay207 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer207 n)) : Q P (buyer207 n) := by
  apply transfer inv low (by constructor <;> unfold buyer207 <;> omega) (by unfold buyer207; omega)
  intro budget
  have paid0 : Q P (value g207_0 n) :=
    cheap (x:=buyer207 n) low (g207_0_ticket n)
      (by unfold buyer207 g207_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g207_0 ⟨5534057708411121298478,8862938119652501095929⟩ ⟨1344776023143902475529910,2153693963075557766310747⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g207_1 n) :=
    cheap (x:=buyer207 n) low (g207_1_ticket n)
      (by unfold buyer207 g207_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g207_1 ⟨5534057708411121298478,8862938119652501095929⟩ ⟨149419558127100275058872,239299329230617529590083⟩
    93 93 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g207_2 n) :=
    cheap (x:=buyer207 n) low (g207_2_ticket n)
      (by unfold buyer207 g207_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g207_2 ⟨16602173125233363895430,26588814358957503287787⟩ ⟨149419558127100275058872,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g207_3 n) :=
    cheap (x:=buyer207 n) low (g207_3_ticket n)
      (by unfold buyer207 g207_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g207_3 ⟨12102984208295122279767511,19383245667680019896796723⟩ ⟨16602173125233363895430,26588814358957503287787⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g207_4 n) :=
    cheap (x:=buyer207 n) low (g207_4_ticket n)
      (by unfold buyer207 g207_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g207_4 ⟨4034328069431707426589692,6461081889226673298932241⟩ ⟨12102984208295122279767511,19383245667680019896796723⟩
    101 101 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b207 ⟨4034328069431707426589692,6461081889226673298932241⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b207) ⟨1344776023143902475529910,2153693963075557766310747⟩
    56 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b207 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths25
