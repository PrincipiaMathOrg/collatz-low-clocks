import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths12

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


abbrev buyer96 (n : ℕ) : ℕ := 477667366808911477138+1196698744784701882368*n
private def b96 : Form := ⟨477667366808911477138,1196698744784701882368⟩
private def g96_0 : Form := ⟨469036515503134585224204850,1175075896665419557814403072⟩
private theorem g96_0_ticket (n : ℕ) : Ticket (value g96_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_1 : Form := ⟨72125357301939047195103498802,180695459953636352784850747392⟩
private theorem g96_1_ticket (n : ℕ) : Ticket (value g96_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_2 : Form := ⟨270165032929805521089341461042,676843716479281665301096169472⟩
private theorem g96_2_ticket (n : ℕ) : Ticket (value g96_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_3 : Form := ⟨128222857425669417235817680690,321236373250909071617512439808⟩
private theorem g96_3_ticket (n : ℕ) : Ticket (value g96_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g96_4 : Form := ⟨284618306296420631271200035378,713053462628379038341895553024⟩
private theorem g96_4_ticket (n : ℕ) : Ticket (value g96_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g96_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3269:13. -/
theorem pay96 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer96 n)) : Q P (buyer96 n) := by
  apply transfer inv low (by constructor <;> unfold buyer96 <;> omega) (by unfold buyer96; omega)
  intro budget
  have paid0 : Q P (value g96_0 n) :=
    cheap (x:=buyer96 n) low (g96_0_ticket n)
      (by unfold buyer96 g96_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g96_0 ⟨131025157279860527279,328256967394537077627⟩ ⟨3537679246556234236522,8862938119652501095929⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g96_1 n) :=
    cheap (x:=buyer96 n) low (g96_1_ticket n)
      (by unfold buyer96 g96_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g96_1 ⟨3537679246556234236499,8862938119652501095929⟩ ⟨131025157279860527279,328256967394537077627⟩
    75 75 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g96_2 n) :=
    cheap (x:=buyer96 n) low (g96_2_ticket n)
      (by unfold buyer96 g96_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g96_2 ⟨131025157279860527278,328256967394537077627⟩ ⟨3537679246556234236499,8862938119652501095929⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g96_3 n) :=
    cheap (x:=buyer96 n) low (g96_3_ticket n)
      (by unfold buyer96 g96_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g96_3 ⟨859656056913164919469193,2153693963075557766310747⟩ ⟨131025157279860527278,328256967394537077627⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g96_4 n) :=
    cheap (x:=buyer96 n) low (g96_4_ticket n)
      (by unfold buyer96 g96_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g96_4 ⟨10613037739668702709565,26588814358957503287787⟩ ⟨859656056913164919469193,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b96 ⟨10613037739668702709565,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b96) ⟨3537679246556234236522,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b96 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer97 (n : ℕ) : ℕ := 538145062163021166994+1196698744784701882368*n
private def b97 : Form := ⟨538145062163021166994,1196698744784701882368⟩
private def g97_0 : Form := ⟨528421454616841091197735474,1175075896665419557814403072⟩
private theorem g97_0_ticket (n : ℕ) : Ticket (value g97_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_1 : Form := ⟨135275892381911319346671650866,300819429546347406800487186432⟩
private theorem g97_1_ticket (n : ℕ) : Ticket (value g97_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_2 : Form := ⟨36114303788969733326633771314,80309093312727267904378109952⟩
private theorem g97_2_ticket (n : ℕ) : Ticket (value g97_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_3 : Form := ⟨28534758549309418924747671346,63454098419932656121977765888⟩
private theorem g97_3_ticket (n : ℕ) : Ticket (value g97_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_4 : Form := ⟨2675133613997758024191479602,5948821726868686511435415552⟩
private theorem g97_4_ticket (n : ℕ) : Ticket (value g97_4 n) := by
  let donor := Row314JointCheap.book729_114[0]'(by decide +kernel)
  let origin := Row314FootRank.b81_28[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g97_4) (g:=donor) (e:=origin)
    .of729_114 (List.getElem_mem (by decide +kernel))
    .of81_28 (List.getElem_mem (by decide +kernel))
    ⟨23622279820599008702,52529986053649465344⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g97_5 : Form := ⟨144457215155878933306331615026,321236373250909071617512439808⟩
private theorem g97_5_ticket (n : ℕ) : Ticket (value g97_5 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_5) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g97_6 : Form := ⟨320653967127493497710841729586,713053462628379038341895553024⟩
private theorem g97_6_ticket (n : ℕ) : Ticket (value g97_6 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g97_6) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3683:13. -/
theorem pay97 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer97 n)) : Q P (buyer97 n) := by
  apply transfer inv low (by constructor <;> unfold buyer97 <;> omega) (by unfold buyer97; omega)
  intro budget
  have paid0 : Q P (value g97_0 n) :=
    cheap (x:=buyer97 n) low (g97_0_ticket n)
      (by unfold buyer97 g97_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g97_0 ⟨1328528839897656507131,2954312706550833698643⟩ ⟨11956759559078908564198,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g97_1 n) :=
    cheap (x:=buyer97 n) low (g97_1_ticket n)
      (by unfold buyer97 g97_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g97_1 ⟨1328528839897656507131,2954312706550833698643⟩ ⟨147614315544184056353,328256967394537077627⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g97_2 n) :=
    cheap (x:=buyer97 n) low (g97_2_ticket n)
      (by unfold buyer97 g97_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g97_2 ⟨968497524285391593695744,2153693963075557766310747⟩ ⟨147614315544184056353,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g97_3 n) :=
    cheap (x:=buyer97 n) low (g97_3_ticket n)
      (by unfold buyer97 g97_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g97_3 ⟨442842946632552169043,984770902183611232881⟩ ⟨968497524285391593695744,2153693963075557766310747⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g97_4 n) :=
    cheap (x:=buyer97 n) low (g97_4_ticket n)
      (by unfold buyer97 g97_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g97_4 ⟨1328528839897656507127,2954312706550833698643⟩ ⟨442842946632552169043,984770902183611232881⟩
    78 78 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g97_5 n) :=
    cheap (x:=buyer97 n) low (g97_5_ticket n)
      (by unfold buyer97 g97_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g97_5 ⟨322832508095130531231457,717897987691852588770249⟩ ⟨1328528839897656507127,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g97_6 n) :=
    cheap (x:=buyer97 n) low (g97_6_ticket n)
      (by unfold buyer97 g97_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g97_6 ⟨107610836031710177077768,239299329230617529590083⟩ ⟨322832508095130531231457,717897987691852588770249⟩
    96 96 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b97 ⟨107610836031710177077768,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b97) ⟨11956759559078908564198,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b97 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer98 (n : ℕ) : ℕ := 553045363916932250002+1196698744784701882368*n
private def b98 : Form := ⟨553045363916932250002,1196698744784701882368⟩
private def g98_0 : Form := ⟨543052526572391969481069106,1175075896665419557814403072⟩
private theorem g98_0_ticket (n : ℕ) : Ticket (value g98_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g98_1 : Form := ⟨556085787210129376751867695666,1203277718185389627201948745728⟩
private theorem g98_1_ticket (n : ℕ) : Ticket (value g98_1 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g98_1) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:3785:13. -/
theorem pay98 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer98 n)) : Q P (buyer98 n) := by
  apply transfer inv low (by constructor <;> unfold buyer98 <;> omega) (by unfold buyer98; omega)
  intro budget
  have paid0 : Q P (value g98_0 n) :=
    cheap (x:=buyer98 n) low (g98_0_ticket n)
      (by unfold buyer98 g98_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g98_0 ⟨455104498393139125313,984770902183611232881⟩ ⟨151701499464379708438,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g98_1 n) :=
    cheap (x:=buyer98 n) low (g98_1_ticket n)
      (by unfold buyer98 g98_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g98_1 ⟨36863464369844269150361,79766443076872509863361⟩ ⟨455104498393139125313,984770902183611232881⟩
    92 92 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b98 ⟨36863464369844269150361,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b98) ⟨151701499464379708438,328256967394537077627⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b98 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm)).symm.trans hi.symm)


abbrev buyer99 (n : ℕ) : ℕ := 725129241035630836114+1196698744784701882368*n
private def b99 : Form := ⟨725129241035630836114,1196698744784701882368⟩
private def g99_0 : Form := ⟨205063794279594114367535750962,338421858239640832650548084736⟩
private theorem g99_0_ticket (n : ℕ) : Ticket (value g99_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_1 : Form := ⟨216034285331588861226712130866,356526731314189519170947776512⟩
private theorem g99_1_ticket (n : ℕ) : Ticket (value g99_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_2 : Form := ⟨12816487142474632147023729202,21151366139977552040659255296⟩
private theorem g99_2_ticket (n : ℕ) : Ticket (value g99_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_3 : Form := ⟨230696768564543378647438686514,380724590519595936731866595328⟩
private theorem g99_3_ticket (n : ℕ) : Ticket (value g99_3 n) := by
  let r := Row314JointInterior.b124416_31410[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_3) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_4 : Form := ⟨5696216507766503176479968050,9400607173323356462515224576⟩
private theorem g99_4_ticket (n : ℕ) : Ticket (value g99_4 n) := by
  let r := Row314JointInterior.b124416_31410[10]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_4) (r:=r) .b124416_31410Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_5 : Form := ⟨81012856999345822959552460594,133697524242821069689105416192⟩
private theorem g99_5_ticket (n : ℕ) : Ticket (value g99_5 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_5) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_6 : Form := ⟨6751071416612151913289600818,11141460353568422474092118016⟩
private theorem g99_6_ticket (n : ℕ) : Ticket (value g99_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_7 : Form := ⟨194650398476333475746567933746,321236373250909071617512439808⟩
private theorem g99_7_ticket (n : ℕ) : Ticket (value g99_7 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_7) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g99_8 : Form := ⟨432068570663177722451762909746,713053462628379038341895553024⟩
private theorem g99_8_ticket (n : ℕ) : Ticket (value g99_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g99_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:4963:13. -/
theorem pay99 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer99 n)) : Q P (buyer99 n) := by
  apply transfer inv low (by constructor <;> unfold buyer99 <;> omega) (by unfold buyer99; omega)
  intro budget
  have paid0 : Q P (value g99_0 n) :=
    cheap (x:=buyer99 n) low (g99_0_ticket n)
      (by unfold buyer99 g99_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g99_0 ⟨16111261802666018452913,26588814358957503287787⟩ ⟨596713400098741424182,984770902183611232881⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g99_1 n) :=
    cheap (x:=buyer99 n) low (g99_1_ticket n)
      (by unfold buyer99 g99_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g99_1 ⟨1790140200296224272547,2954312706550833698643⟩ ⟨16111261802666018452913,26588814358957503287787⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g99_2 n) :=
    cheap (x:=buyer99 n) low (g99_2_ticket n)
      (by unfold buyer99 g99_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g99_2 ⟨1790140200296224272547,2954312706550833698643⟩ ⟨596713400098741424146,984770902183611232881⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g99_3 n) :=
    cheap (x:=buyer99 n) low (g99_3_ticket n)
      (by unfold buyer99 g99_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g99_3 ⟨596713400098741424141,984770902183611232881⟩ ⟨596713400098741424146,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g99_4 n) :=
    cheap (x:=buyer99 n) low (g99_4_ticket n)
      (by unfold buyer99 g99_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g99_4 ⟨22100496299953386083,36472996377170786403⟩ ⟨596713400098741424141,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g99_5 n) :=
    cheap (x:=buyer99 n) low (g99_5_ticket n)
      (by unfold buyer99 g99_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g99_5 ⟨22100496299953386083,36472996377170786403⟩ ⟨1790140200296224272536,2954312706550833698643⟩
    92 92 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g99_6 n) :=
    cheap (x:=buyer99 n) low (g99_6_ticket n)
      (by unfold buyer99 g99_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g99_6 ⟨596713400098741424180,984770902183611232881⟩ ⟨1790140200296224272536,2954312706550833698643⟩
    90 90 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g99_7 n) :=
    cheap (x:=buyer99 n) low (g99_7_ticket n)
      (by unfold buyer99 g99_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g99_7 ⟨3915036618047842484041274,6461081889226673298932241⟩ ⟨596713400098741424180,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g99_8 n) :=
    cheap (x:=buyer99 n) low (g99_8_ticket n)
      (by unfold buyer99 g99_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g99_8 ⟨145001356223994166076219,239299329230617529590083⟩ ⟨3915036618047842484041274,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid8
  have lo := Row314DyadicAnchor.contact inv b99 ⟨145001356223994166076219,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b99) ⟨596713400098741424182,984770902183611232881⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b99 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.trans (edge6.symm.trans (edge7.symm.trans (edge8.symm))))))))).symm.trans hi.symm)


abbrev buyer100 (n : ℕ) : ℕ := 737107914994657393042+1196698744784701882368*n
private def b100 : Form := ⟨737107914994657393042,1196698744784701882368⟩
private def g100_0 : Form := ⟨208451317762949894186547584818,338421858239640832650548084736⟩
private theorem g100_0_ticket (n : ℕ) : Ticket (value g100_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_1 : Form := ⟨219603034351091246550444762418,356526731314189519170947776512⟩
private theorem g100_1_ticket (n : ℕ) : Ticket (value g100_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_2 : Form := ⟨2318741007220313611756745266,3764488749034090683017723904⟩
private theorem g100_2_ticket (n : ℕ) : Ticket (value g100_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_3 : Form := ⟨458022915006481701087752242,743602715858585813929426944⟩
private theorem g100_3_ticket (n : ℕ) : Ticket (value g100_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_4 : Form := ⟨197865899282800094871645572914,321236373250909071617512439808⟩
private theorem g100_4_ticket (n : ℕ) : Ticket (value g100_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g100_5 : Form := ⟨439206068702182493099228172850,713053462628379038341895553024⟩
private theorem g100_5_ticket (n : ℕ) : Ticket (value g100_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g100_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5045:13. -/
theorem pay100 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer100 n)) : Q P (buyer100 n) := by
  apply transfer inv low (by constructor <;> unfold buyer100 <;> omega) (by unfold buyer100; omega)
  intro budget
  have paid0 : Q P (value g100_0 n) :=
    cheap (x:=buyer100 n) low (g100_0_ticket n)
      (by unfold buyer100 g100_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g100_0 ⟨5459136534215272560053,8862938119652501095929⟩ ⟨5459136534215272560055,8862938119652501095929⟩
    87 87 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g100_1 n) :=
    cheap (x:=buyer100 n) low (g100_1_ticket n)
      (by unfold buyer100 g100_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g100_1 ⟨202190242007973057781,328256967394537077627⟩ ⟨5459136534215272560053,8862938119652501095929⟩
    95 95 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g100_2 n) :=
    cheap (x:=buyer100 n) low (g100_2_ticket n)
      (by unfold buyer100 g100_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g100_2 ⟨11939131600328801088681302,19383245667680019896796723⟩ ⟨202190242007973057781,328256967394537077627⟩
    71 71 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g100_3 n) :=
    cheap (x:=buyer100 n) low (g100_3_ticket n)
      (by unfold buyer100 g100_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g100_3 ⟨1819712178071757520013,2954312706550833698643⟩ ⟨11939131600328801088681302,19383245667680019896796723⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g100_4 n) :=
    cheap (x:=buyer100 n) low (g100_4_ticket n)
      (by unfold buyer100 g100_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g100_4 ⟨3979710533442933696262031,6461081889226673298932241⟩ ⟨1819712178071757520013,2954312706550833698643⟩
    79 79 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g100_5 n) :=
    cheap (x:=buyer100 n) low (g100_5_ticket n)
      (by unfold buyer100 g100_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g100_5 ⟨147396686423812359121433,239299329230617529590083⟩ ⟨3979710533442933696262031,6461081889226673298932241⟩
    96 96 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b100 ⟨147396686423812359121433,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b100) ⟨5459136534215272560055,8862938119652501095929⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b100 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer101 (n : ℕ) : ℕ := 809272121528305187218+1196698744784701882368*n
private def b101 : Form := ⟨809272121528305187218,1196698744784701882368⟩
private def g101_0 : Form := ⟨794649587455100209765061170,1175075896665419557814403072⟩
private theorem g101_0_ticket (n : ℕ) : Ticket (value g101_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_1 : Form := ⟨217237330970538019844674277170,321236373250909071617512439808⟩
private theorem g101_1_ticket (n : ℕ) : Ticket (value g101_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g101_2 : Form := ⟨482205142254235623585177440818,713053462628379038341895553024⟩
private theorem g101_2_ticket (n : ℕ) : Ticket (value g101_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g101_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5539:13. -/
theorem pay101 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer101 n)) : Q P (buyer101 n) := by
  apply transfer inv low (by constructor <;> unfold buyer101 <;> omega) (by unfold buyer101; omega)
  intro budget
  have paid0 : Q P (value g101_0 n) :=
    cheap (x:=buyer101 n) low (g101_0_ticket n)
      (by unfold buyer101 g101_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g101_0 ⟨665955104158526588993,984770902183611232881⟩ ⟨53942363436840653708513,79766443076872509863361⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g101_1 n) :=
    cheap (x:=buyer101 n) low (g101_1_ticket n)
      (by unfold buyer101 g101_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g101_1 ⟨1456443812794697650124149,2153693963075557766310747⟩ ⟨665955104158526588993,984770902183611232881⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g101_2 n) :=
    cheap (x:=buyer101 n) low (g101_2_ticket n)
      (by unfold buyer101 g101_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g101_2 ⟨53942363436840653708507,79766443076872509863361⟩ ⟨1456443812794697650124149,2153693963075557766310747⟩
    96 96 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b101 ⟨53942363436840653708507,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b101) ⟨53942363436840653708513,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b101 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer102 (n : ℕ) : ℕ := 837319748359196637586+1196698744784701882368*n
private def b102 : Form := ⟨837319748359196637586,1196698744784701882368⟩
private def g102_0 : Form := ⟨822190428783195980651336242,1175075896665419557814403072⟩
private theorem g102_0_ticket (n : ℕ) : Ticket (value g102_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g102_1 : Form := ⟨11693374987138787280412608562,16712190530352633711138177024⟩
private theorem g102_1_ticket (n : ℕ) : Ticket (value g102_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g102_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5731:13. -/
theorem pay102 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer102 n)) : Q P (buyer102 n) := by
  apply transfer inv low (by constructor <;> unfold buyer102 <;> omega) (by unfold buyer102; omega)
  intro budget
  have paid0 : Q P (value g102_0 n) :=
    cheap (x:=buyer102 n) low (g102_0_ticket n)
      (by unfold buyer102 g102_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g102_0 ⟨689035672178454977264,984770902183611232881⟩ ⟨18603963148818284386145,26588814358957503287787⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g102_1 n) :=
    cheap (x:=buyer102 n) low (g102_1_ticket n)
      (by unfold buyer102 g102_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g102_1 ⟨689035672178454977264,984770902183611232881⟩ ⟨167435668339364559475289,239299329230617529590083⟩
    89 89 0 0 n (by decide +kernel) paid1
  have lo := Row314DyadicAnchor.contact inv b102 ⟨167435668339364559475289,239299329230617529590083⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b102) ⟨18603963148818284386145,26588814358957503287787⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b102 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1)).symm.trans hi.symm)


abbrev buyer103 (n : ℕ) : ℕ := 852220050113107720594+1196698744784701882368*n
private def b103 : Form := ⟨852220050113107720594,1196698744784701882368⟩
private def g103_0 : Form := ⟨836821500738746858934669874,1175075896665419557814403072⟩
private theorem g103_0_ticket (n : ℕ) : Ticket (value g103_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_1 : Form := ⟨321339456283678793830968889906,451229144319521110200730779648⟩
private theorem g103_1_ticket (n : ℕ) : Ticket (value g103_1 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_1) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_2 : Form := ⟨482009184425518190746569314866,676843716479281665301096169472⟩
private theorem g103_2_ticket (n : ℕ) : Ticket (value g103_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_3 : Form := ⟨228766077764454922561416056626,321236373250909071617512439808⟩
private theorem g103_3_ticket (n : ℕ) : Ticket (value g103_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g103_4 : Form := ⟨507795684003838093955357774386,713053462628379038341895553024⟩
private theorem g103_4_ticket (n : ℕ) : Ticket (value g103_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g103_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:5833:13. -/
theorem pay103 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer103 n)) : Q P (buyer103 n) := by
  apply transfer inv low (by constructor <;> unfold buyer103 <;> omega) (by unfold buyer103; omega)
  intro budget
  have paid0 : Q P (value g103_0 n) :=
    cheap (x:=buyer103 n) low (g103_0_ticket n)
      (by unfold buyer103 g103_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g103_0 ⟨701297223939041933533,984770902183611232881⟩ ⟨233765741313013977845,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g103_1 n) :=
    cheap (x:=buyer103 n) low (g103_1_ticket n)
      (by unfold buyer103 g103_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g103_1 ⟨701297223939041933531,984770902183611232881⟩ ⟨701297223939041933533,984770902183611232881⟩
    89 89 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g103_2 n) :=
    cheap (x:=buyer103 n) low (g103_2_ticket n)
      (by unfold buyer103 g103_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g103_2 ⟨18935025046354132205339,26588814358957503287787⟩ ⟨701297223939041933531,984770902183611232881⟩
    88 88 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g103_3 n) :=
    cheap (x:=buyer103 n) low (g103_3_ticket n)
      (by unfold buyer103 g103_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g103_3 ⟨13803633258792162377686937,19383245667680019896796723⟩ ⟨18935025046354132205339,26588814358957503287787⟩
    79 79 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g103_4 n) :=
    cheap (x:=buyer103 n) low (g103_4_ticket n)
      (by unfold buyer103 g103_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g103_4 ⟨56805075139062396616201,79766443076872509863361⟩ ⟨13803633258792162377686937,19383245667680019896796723⟩
    96 96 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b103 ⟨56805075139062396616201,79766443076872509863361⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b103) ⟨233765741313013977845,328256967394537077627⟩
    51 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b103 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths12
