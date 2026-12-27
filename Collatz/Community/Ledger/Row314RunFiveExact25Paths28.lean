import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths28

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


abbrev buyer224 (n : ℕ) : ℕ := 99060924939312953746+598349372392350941184*n
private def b224 : Form := ⟨99060924939312953746,598349372392350941184⟩
private def g224_0 : Form := ⟨97271018044320969627832882,587537948332709778907201536⟩
private theorem g224_0_ticket (n : ℕ) : Ticket (value g224_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_1 : Form := ⟨24901380619346168224776587314,150409714773173703400243593216⟩
private theorem g224_1_ticket (n : ℕ) : Ticket (value g224_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_2 : Form := ⟨56028106393528878505472668210,338421858239640832650548084736⟩
private theorem g224_2_ticket (n : ℕ) : Ticket (value g224_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_3 : Form := ⟨11218274110349822139794341426,67760797482613632294319030272⟩
private theorem g224_3_ticket (n : ℕ) : Ticket (value g224_3 n) := by
  let donor := Row314JointCheap.book729_76[15]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g224_3) (g:=donor) (e:=origin)
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨198121849878625907540,1196698744784701882368⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g224_4 : Form := ⟨56028106393528878505831207474,338421858239640832650548084736⟩
private theorem g224_4_ticket (n : ℕ) : Ticket (value g224_4 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_4) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_5 : Form := ⟨26591464557866245072159493938,160618186625454535808756219904⟩
private theorem g224_5_ticket (n : ℕ) : Ticket (value g224_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g224_6 : Form := ⟨59025494801413139495979356722,356526731314189519170947776512⟩
private theorem g224_6_ticket (n : ℕ) : Ticket (value g224_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g224_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1356:13. -/
theorem pay224 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer224 n)) : Q P (buyer224 n) := by
  apply transfer inv low (by constructor <;> unfold buyer224 <;> omega) (by unfold buyer224; omega)
  intro budget
  have paid0 : Q P (value g224_0 n) :=
    cheap (x:=buyer224 n) low (g224_0_ticket n)
      (by unfold buyer224 g224_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g224_0 ⟨2012786577617060624,12157665459056928801⟩ ⟨489107138360945731627,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g224_1 n) :=
    cheap (x:=buyer224 n) low (g224_1_ticket n)
      (by unfold buyer224 g224_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g224_1 ⟨2012786577617060624,12157665459056928801⟩ ⟨670928859205686875,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g224_2 n) :=
    cheap (x:=buyer224 n) low (g224_2_ticket n)
      (by unfold buyer224 g224_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g224_2 ⟨163035712786981910537,984770902183611232881⟩ ⟨670928859205686875,4052555153018976267⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g224_3 n) :=
    cheap (x:=buyer224 n) low (g224_3_ticket n)
      (by unfold buyer224 g224_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g224_3 ⟨163035712786981910537,984770902183611232881⟩ ⟨1467321415082837194828,8862938119652501095929⟩
    72 72 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g224_4 n) :=
    cheap (x:=buyer224 n) low (g224_4_ticket n)
      (by unfold buyer224 g224_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g224_4 ⟨1467321415082837194841,8862938119652501095929⟩ ⟨1467321415082837194828,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g224_5 n) :=
    cheap (x:=buyer224 n) low (g224_5_ticket n)
      (by unfold buyer224 g224_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g224_5 ⟨3209031934786164945093209,19383245667680019896796723⟩ ⟨1467321415082837194841,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g224_6 n) :=
    cheap (x:=buyer224 n) low (g224_6_ticket n)
      (by unfold buyer224 g224_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g224_6 ⟨39617678207236604261645,239299329230617529590083⟩ ⟨3209031934786164945093209,19383245667680019896796723⟩
    95 95 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b224 ⟨39617678207236604261645,239299329230617529590083⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b224) ⟨489107138360945731627,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b224 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer225 (n : ℕ) : ℕ := 108410133882943437202+598349372392350941184*n
private def b225 : Form := ⟨108410133882943437202,598349372392350941184⟩
private def g225_0 : Form := ⟨30657973964261633258838073138,169210929119820416325274042368⟩
private theorem g225_0_ticket (n : ℕ) : Ticket (value g225_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g225_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g225_1 : Form := ⟨61315947928523266517705236786,338421858239640832650548084736⟩
private theorem g225_1_ticket (n : ℕ) : Ticket (value g225_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g225_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g225_2 : Form := ⟨3832246745532704157357956914,21151366139977552040659255296⟩
private theorem g225_2_ticket (n : ℕ) : Ticket (value g225_2 n) := by
  let r := Row314JointInterior.b41472_6834[15]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g225_2) (r:=r) .b41472_6834Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:1484:13. -/
theorem pay225 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer225 n)) : Q P (buyer225 n) := by
  apply transfer inv low (by constructor <;> unfold buyer225 <;> omega) (by unfold buyer225; omega)
  intro budget
  have paid0 : Q P (value g225_0 n) :=
    cheap (x:=buyer225 n) low (g225_0_ticket n)
      (by unfold buyer225 g225_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g225_0 ⟨6608250301244475410,36472996377170786403⟩ ⟨535268274400802508169,2954312706550833698643⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g225_1 n) :=
    cheap (x:=buyer225 n) low (g225_1_ticket n)
      (by unfold buyer225 g225_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g225_1 ⟨6608250301244475410,36472996377170786403⟩ ⟨14452243408821667720475,79766443076872509863361⟩
    87 87 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g225_2 n) :=
    cheap (x:=buyer225 n) low (g225_2_ticket n)
      (by unfold buyer225 g225_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g225_2 ⟨535268274400802508167,2954312706550833698643⟩ ⟨14452243408821667720475,79766443076872509863361⟩
    83 83 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b225 ⟨535268274400802508167,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b225) ⟨535268274400802508169,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b225 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer226 (n : ℕ) : ℕ := 202924793047457855890+598349372392350941184*n
private def b226 : Form := ⟨202924793047457855890,598349372392350941184⟩
private def g226_0 : Form := ⟨199258196087425621191070258,587537948332709778907201536⟩
private theorem g226_0_ticket (n : ℕ) : Ticket (value g226_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g226_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g226_1 : Form := ⟨4539350779616664932759767090,13384848885454544650729684992⟩
private theorem g226_1_ticket (n : ℕ) : Ticket (value g226_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g226_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g226_2 : Form := ⟨129119311064651802531833631538,380724590519595936731866595328⟩
private theorem g226_2_ticket (n : ℕ) : Ticket (value g226_2 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g226_2) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨4560658174608435543619,13447676429734263128064⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g226_3 : Form := ⟨114772720946357157806255936050,338421858239640832650548084736⟩
private theorem g226_3_ticket (n : ℕ) : Ticket (value g226_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g226_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g226_4 : Form := ⟨54472209355399979193259511602,160618186625454535808756219904⟩
private theorem g226_4_ticket (n : ℕ) : Ticket (value g226_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g226_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g226_5 : Form := ⟨120912825359125236207537918514,356526731314189519170947776512⟩
private theorem g226_5_ticket (n : ℕ) : Ticket (value g226_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g226_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:2778:13. -/
theorem pay226 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer226 n)) : Q P (buyer226 n) := by
  apply transfer inv low (by constructor <;> unfold buyer226 <;> omega) (by unfold buyer226; omega)
  intro budget
  have paid0 : Q P (value g226_0 n) :=
    cheap (x:=buyer226 n) low (g226_0_ticket n)
      (by unfold buyer226 g226_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g226_0 ⟨37108463298286281797,109418989131512359209⟩ ⟨333976169684576536172,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g226_1 n) :=
    cheap (x:=buyer226 n) low (g226_1_ticket n)
      (by unfold buyer226 g226_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g226_1 ⟨37108463298286281797,109418989131512359209⟩ ⟨81156209233352098288166,239299329230617529590083⟩
    76 76 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g226_2 n) :=
    cheap (x:=buyer226 n) low (g226_2_ticket n)
      (by unfold buyer226 g226_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g226_2 ⟨81156209233352098288166,239299329230617529590083⟩ ⟨333976169684576536166,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g226_3 n) :=
    cheap (x:=buyer226 n) low (g226_3_ticket n)
      (by unfold buyer226 g226_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g226_3 ⟨333976169684576536168,984770902183611232881⟩ ⟨333976169684576536166,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g226_4 n) :=
    cheap (x:=buyer226 n) low (g226_4_ticket n)
      (by unfold buyer226 g226_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g226_4 ⟨6573652947901519961358455,19383245667680019896796723⟩ ⟨333976169684576536168,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g226_5 n) :=
    cheap (x:=buyer226 n) low (g226_5_ticket n)
      (by unfold buyer226 g226_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g226_5 ⟨243468627700056294868820,717897987691852588770249⟩ ⟨6573652947901519961358455,19383245667680019896796723⟩
    95 95 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b226 ⟨243468627700056294868820,717897987691852588770249⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b226) ⟨333976169684576536172,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b226 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer227 (n : ℕ) : ℕ := 249670837765610273170+598349372392350941184*n
private def b227 : Form := ⟨249670837765610273170,598349372392350941184⟩
private def g227_0 : Form := ⟨245159598300918572668195378,587537948332709778907201536⟩
private theorem g227_0_ticket (n : ℕ) : Ticket (value g227_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g227_1 : Form := ⟨62760857165035154603109386290,150409714773173703400243593216⟩
private theorem g227_1_ticket (n : ℕ) : Ticket (value g227_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g227_2 : Form := ⟨141211928621329097856407456050,338421858239640832650548084736⟩
private theorem g227_2_ticket (n : ℕ) : Ticket (value g227_2 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_2) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g227_3 : Form := ⟨67020505185513614803318591282,160618186625454535808756219904⟩
private theorem g227_3_ticket (n : ℕ) : Ticket (value g227_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g227_4 : Form := ⟨148766476243046292392768213554,356526731314189519170947776512⟩
private theorem g227_4_ticket (n : ℕ) : Ticket (value g227_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g227_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3418:13. -/
theorem pay227 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer227 n)) : Q P (buyer227 n) := by
  apply transfer inv low (by constructor <;> unfold buyer227 <;> omega) (by unfold buyer227; omega)
  intro budget
  have paid0 : Q P (value g227_0 n) :=
    cheap (x:=buyer227 n) low (g227_0_ticket n)
      (by unfold buyer227 g227_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g227_0 ⟨45656821824185684861,109418989131512359209⟩ ⟨1232734189253013491221,2954312706550833698643⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g227_1 n) :=
    cheap (x:=buyer227 n) low (g227_1_ticket n)
      (by unfold buyer227 g227_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g227_1 ⟨45656821824185684861,109418989131512359209⟩ ⟨1690993400895766106,4052555153018976267⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g227_2 n) :=
    cheap (x:=buyer227 n) low (g227_2_ticket n)
      (by unfold buyer227 g227_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g227_2 ⟨1690993400895766106,4052555153018976267⟩ ⟨136970465472557054579,328256967394537077627⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g227_3 n) :=
    cheap (x:=buyer227 n) low (g227_3_ticket n)
      (by unfold buyer227 g227_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g227_3 ⟨898663223965446835088411,2153693963075557766310747⟩ ⟨136970465472557054579,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g227_4 n) :=
    cheap (x:=buyer227 n) low (g227_4_ticket n)
      (by unfold buyer227 g227_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g227_4 ⟨33283823109831364262944,79766443076872509863361⟩ ⟨898663223965446835088411,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b227 ⟨33283823109831364262944,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b227) ⟨1232734189253013491221,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b227 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer228 (n : ℕ) : ℕ := 277718464596501723538+598349372392350941184*n
private def b228 : Form := ⟨277718464596501723538,598349372392350941184⟩
private def g228_0 : Form := ⟨272700439629014343554470450,587537948332709778907201536⟩
private theorem g228_0_ticket (n : ℕ) : Ticket (value g228_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g228_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g228_1 : Form := ⟨31027250020012298644800800818,66848762121410534844552708096⟩
private theorem g228_1_ticket (n : ℕ) : Ticket (value g228_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g228_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3802:13. -/
theorem pay228 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer228 n)) : Q P (buyer228 n) := by
  apply transfer inv low (by constructor <;> unfold buyer228 <;> omega) (by unfold buyer228; omega)
  intro budget
  have paid0 : Q P (value g228_0 n) :=
    cheap (x:=buyer228 n) low (g228_0_ticket n)
      (by unfold buyer228 g228_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g228_0 ⟨457072532457527940281,984770902183611232881⟩ ⟨4113652792117751462537,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g228_1 n) :=
    cheap (x:=buyer228 n) low (g228_1_ticket n)
      (by unfold buyer228 g228_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g228_1 ⟨457072532457527940281,984770902183611232881⟩ ⟨37022875129059763162789,79766443076872509863361⟩
    91 91 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b228 ⟨37022875129059763162789,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b228) ⟨4113652792117751462537,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b228 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1)).symm.trans hi.symm)


abbrev buyer229 (n : ℕ) : ℕ := 286483347981155301778+598349372392350941184*n
private def b229 : Form := ⟨286483347981155301778,598349372392350941184⟩
private def g229_0 : Form := ⟨281306952544044271956431410,587537948332709778907201536⟩
private theorem g229_0_ticket (n : ℕ) : Ticket (value g229_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g229_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g229_1 : Form := ⟨96019439801700444827919618610,200546286364231604533658124288⟩
private theorem g229_1_ticket (n : ℕ) : Ticket (value g229_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g229_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g229_2 : Form := ⟨16003239966950074137970108210,33424381060705267422276354048⟩
private theorem g229_2_ticket (n : ℕ) : Ticket (value g229_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g229_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g229_3 : Form := ⟨40508201166342375161736836146,84605464559910208162637021184⟩
private theorem g229_3_ticket (n : ℕ) : Ticket (value g229_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g229_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g229_4 : Form := ⟨8001619983475037068985054002,16712190530352633711138177024⟩
private theorem g229_4_ticket (n : ℕ) : Ticket (value g229_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g229_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:3922:13. -/
theorem pay229 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer229 n)) : Q P (buyer229 n) := by
  apply transfer inv low (by constructor <;> unfold buyer229 <;> omega) (by unfold buyer229; omega)
  intro budget
  have paid0 : Q P (value g229_0 n) :=
    cheap (x:=buyer229 n) low (g229_0_ticket n)
      (by unfold buyer229 g229_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g229_0 ⟨52388654163331464773,109418989131512359209⟩ ⟨4243480987229848646558,8862938119652501095929⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g229_1 n) :=
    cheap (x:=buyer229 n) low (g229_1_ticket n)
      (by unfold buyer229 g229_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g229_1 ⟨1414493662409949548837,2954312706550833698643⟩ ⟨52388654163331464773,109418989131512359209⟩
    91 91 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g229_2 n) :=
    cheap (x:=buyer229 n) low (g229_2_ticket n)
      (by unfold buyer229 g229_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g229_2 ⟨1414493662409949548837,2954312706550833698643⟩ ⟨3093497639690559663299755,6461081889226673298932241⟩
    90 90 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g229_3 n) :=
    cheap (x:=buyer229 n) low (g229_3_ticket n)
      (by unfold buyer229 g229_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g229_3 ⟨3093497639690559663299755,6461081889226673298932241⟩ ⟨9280492919071678989899266,19383245667680019896796723⟩
    85 85 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g229_4 n) :=
    cheap (x:=buyer229 n) low (g229_4_ticket n)
      (by unfold buyer229 g229_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g229_4 ⟨343721959965617740370914,717897987691852588770249⟩ ⟨9280492919071678989899266,19383245667680019896796723⟩
    89 89 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b229 ⟨343721959965617740370914,717897987691852588770249⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b229) ⟨4243480987229848646558,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b229 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer230 (n : ℕ) : ℕ := 295248231365808880018+598349372392350941184*n
private def b230 : Form := ⟨295248231365808880018,598349372392350941184⟩
private def g230_0 : Form := ⟨83495078052213369704156798770,169210929119820416325274042368⟩
private theorem g230_0_ticket (n : ℕ) : Ticket (value g230_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g230_1 : Form := ⟨166990156104426739408342688050,338421858239640832650548084736⟩
private theorem g230_1_ticket (n : ℕ) : Ticket (value g230_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g230_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4042:13. -/
theorem pay230 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer230 n)) : Q P (buyer230 n) := by
  apply transfer inv low (by constructor <;> unfold buyer230 <;> omega) (by unfold buyer230; omega)
  intro budget
  have paid0 : Q P (value g230_0 n) :=
    cheap (x:=buyer230 n) low (g230_0_ticket n)
      (by unfold buyer230 g230_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g230_0 ⟨161974414160812808540,328256967394537077627⟩ ⟨4373309182341945830579,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g230_1 n) :=
    cheap (x:=buyer230 n) low (g230_1_ticket n)
      (by unfold buyer230 g230_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g230_1 ⟨161974414160812808540,328256967394537077627⟩ ⟨1457769727447315276859,2954312706550833698643⟩
    87 87 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b230 ⟨1457769727447315276859,2954312706550833698643⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b230) ⟨4373309182341945830579,8862938119652501095929⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b230 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1)).symm.trans hi.symm)


abbrev buyer231 (n : ℕ) : ℕ := 323441939586444556690+598349372392350941184*n
private def b231 : Form := ⟨323441939586444556690,598349372392350941184⟩
private def g231_0 : Form := ⟨317597748669087136718033458,587537948332709778907201536⟩
private theorem g231_0_ticket (n : ℕ) : Ticket (value g231_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g231_1 : Form := ⟨81305023659286306999867934770,150409714773173703400243593216⟩
private theorem g231_1_ticket (n : ℕ) : Ticket (value g231_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g231_2 : Form := ⟨182936303233394190749428199986,338421858239640832650548084736⟩
private theorem g231_2_ticket (n : ℕ) : Ticket (value g231_2 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_2) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g231_3 : Form := ⟨86823284542411696000443076402,160618186625454535808756219904⟩
private theorem g231_3_ticket (n : ℕ) : Ticket (value g231_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g231_4 : Form := ⟨192723019044234209185084772914,356526731314189519170947776512⟩
private theorem g231_4_ticket (n : ℕ) : Ticket (value g231_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g231_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:4428:13. -/
theorem pay231 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer231 n)) : Q P (buyer231 n) := by
  apply transfer inv low (by constructor <;> unfold buyer231 <;> omega) (by unfold buyer231; omega)
  intro budget
  have paid0 : Q P (value g231_0 n) :=
    cheap (x:=buyer231 n) low (g231_0_ticket n)
      (by unfold buyer231 g231_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g231_0 ⟨59147200122870680320,109418989131512359209⟩ ⟨532324801105836122873,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g231_1 n) :=
    cheap (x:=buyer231 n) low (g231_1_ticket n)
      (by unfold buyer231 g231_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g231_1 ⟨59147200122870680320,109418989131512359209⟩ ⟨730212347195934325,1350851717672992089⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g231_2 n) :=
    cheap (x:=buyer231 n) low (g231_2_ticket n)
      (by unfold buyer231 g231_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g231_2 ⟨177441600368612040956,328256967394537077627⟩ ⟨730212347195934325,1350851717672992089⟩
    87 87 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g231_3 n) :=
    cheap (x:=buyer231 n) low (g231_3_ticket n)
      (by unfold buyer231 g231_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g231_3 ⟨1164194340018463600710220,2153693963075557766310747⟩ ⟨177441600368612040956,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g231_4 n) :=
    cheap (x:=buyer231 n) low (g231_4_ticket n)
      (by unfold buyer231 g231_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g231_4 ⟨43118308889572725952642,79766443076872509863361⟩ ⟨1164194340018463600710220,2153693963075557766310747⟩
    95 95 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b231 ⟨43118308889572725952642,79766443076872509863361⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b231) ⟨532324801105836122873,984770902183611232881⟩
    50 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b231 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths28
