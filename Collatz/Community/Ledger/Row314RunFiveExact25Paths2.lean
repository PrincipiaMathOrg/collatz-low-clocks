import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact25Paths2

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


abbrev buyer16 (n : ℕ) : ℕ := 3742818131205290386+4674604471815241728*n
private def b16 : Form := ⟨3742818131205290386,4674604471815241728⟩
private def g16_0 : Form := ⟨3675190093370498256507442,4590140221349295147712512⟩
private theorem g16_0_ticket (n : ℕ) : Ticket (value g16_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_1 : Form := ⟨940848663902847553717274674,1175075896665419557814403072⟩
private theorem g16_1_ticket (n : ℕ) : Ticket (value g16_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_2 : Form := ⟨251176272943789990306718002,313707395752840890251476992⟩
private theorem g16_2_ticket (n : ℕ) : Ticket (value g16_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_3 : Form := ⟨198460265042006905921357618,247867571952861937976475648⟩
private theorem g16_3_ticket (n : ℕ) : Ticket (value g16_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_4 : Form := ⟨1672619846938395651607401010,2089023816294079213892272128⟩
private theorem g16_4_ticket (n : ℕ) : Ticket (value g16_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_5 : Form := ⟨836309923469197825325285170,1044511908147039606946136064⟩
private theorem g16_5_ticket (n : ℕ) : Ticket (value g16_5 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_5) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_6 : Form := ⟨352818248963567832559104562,440653461249532334180401152⟩
private theorem g16_6_ticket (n : ℕ) : Ticket (value g16_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_7 : Form := ⟨1672619846938395650632862002,2089023816294079213892272128⟩
private theorem g16_7_ticket (n : ℕ) : Ticket (value g16_7 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_7) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_8 : Form := ⟨313616221300949184185930290,391691965555139852604801024⟩
private theorem g16_8_ticket (n : ℕ) : Ticket (value g16_8 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_8) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_9 : Form := ⟨148845198781505179195950898,185900678964646453482356736⟩
private theorem g16_9_ticket (n : ℕ) : Ticket (value g16_9 n) := by
  let r := Row314JointInterior.b41472_19684[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_9) (r:=r) .b41472_19684Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_10 : Form := ⟨2116909493781406997656969522,2643920767497194005082406912⟩
private theorem g16_10_ticket (n : ℕ) : Ticket (value g16_10 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_10) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_11 : Form := ⟨418154961734598913121454130,522255954073519803473068032⟩
private theorem g16_11_ticket (n : ℕ) : Ticket (value g16_11 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_11) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:51:6. -/
theorem pay16 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer16 n)) : Q P (buyer16 n) := by
  apply transfer inv low (by constructor <;> unfold buyer16 <;> omega) (by unfold buyer16; omega)
  intro budget
  have paid0 : Q P (value g16_0 n) :=
    cheap (x:=buyer16 n) low (g16_0_ticket n)
      (by unfold buyer16 g16_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g16_0 ⟨1081587187100119003,1350851717672992089⟩ ⟨87608562155109639323,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g16_1 n) :=
    cheap (x:=buyer16 n) low (g16_1_ticket n)
      (by unfold buyer16 g16_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g16_1 ⟨1081587187100119003,1350851717672992089⟩ ⟨40058784707411815,50031545098999707⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g16_2 n) :=
    cheap (x:=buyer16 n) low (g16_2_ticket n)
      (by unfold buyer16 g16_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g16_2 ⟨7096293534563880780505,8862938119652501095929⟩ ⟨40058784707411815,50031545098999707⟩
    69 69 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g16_3 n) :=
    cheap (x:=buyer16 n) low (g16_3_ticket n)
      (by unfold buyer16 g16_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g16_3 ⟨9734284683901071031,12157665459056928801⟩ ⟨7096293534563880780505,8862938119652501095929⟩
    75 75 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g16_4 n) :=
    cheap (x:=buyer16 n) low (g16_4_ticket n)
      (by unfold buyer16 g16_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g16_4 ⟨9734284683901071031,12157665459056928801⟩ ⟨87608562155109639269,109418989131512359209⟩
    86 86 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g16_5 n) :=
    cheap (x:=buyer16 n) low (g16_5_ticket n)
      (by unfold buyer16 g16_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g16_5 ⟨87608562155109639269,109418989131512359209⟩ ⟨574799776299674342910785,717897987691852588770249⟩
    85 85 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g16_6 n) :=
    cheap (x:=buyer16 n) low (g16_6_ticket n)
      (by unfold buyer16 g16_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g16_6 ⟨574799776299674342910785,717897987691852588770249⟩ ⟨29202854051703213074,36472996377170786403⟩
    79 79 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g16_7 n) :=
    cheap (x:=buyer16 n) low (g16_7_ticket n)
      (by unfold buyer16 g16_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g16_7 ⟨1081587187100119004,1350851717672992089⟩ ⟨29202854051703213074,36472996377170786403⟩
    86 86 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g16_8 n) :=
    cheap (x:=buyer16 n) low (g16_8_ticket n)
      (by unfold buyer16 g16_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g16_8 ⟨3244761561300357005,4052555153018976267⟩ ⟨1081587187100119004,1350851717672992089⟩
    82 82 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g16_9 n) :=
    cheap (x:=buyer16 n) low (g16_9_ticket n)
      (by unfold buyer16 g16_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g16_9 ⟨3244761561300357014,4052555153018976267⟩ ⟨3244761561300357005,4052555153018976267⟩
    73 73 0 0 n (by decide +kernel) paid9
  have paid10 : Q P (value g16_10 n) :=
    cheap (x:=buyer16 n) low (g16_10_ticket n)
      (by unfold buyer16 g16_10 value; norm_num <;> omega) budget
  have edge10 := Row314DyadicAnchor.align inv g16_10 ⟨3244761561300357014,4052555153018976267⟩ ⟨788477059395986753834,984770902183611232881⟩
    80 80 0 0 n (by decide +kernel) paid10
  have paid11 : Q P (value g16_11 n) :=
    cheap (x:=buyer16 n) low (g16_11_ticket n)
      (by unfold buyer16 g16_11 value; norm_num <;> omega) budget
  have edge11 := Row314DyadicAnchor.align inv g16_11 ⟨788477059395986753834,984770902183611232881⟩ ⟨2365431178187960261630,2954312706550833698643⟩
    84 84 0 0 n (by decide +kernel) paid11
  have lo := Row314DyadicAnchor.contact inv b16 ⟨2365431178187960261630,2954312706550833698643⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b16) ⟨87608562155109639323,109418989131512359209⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b16 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.symm.trans (edge9.symm.trans (edge10.trans (edge11)))))))))))).symm.trans hi.symm)


abbrev buyer17 (n : ℕ) : ℕ := 4254102995310082450+4674604471815241728*n
private def b17 : Form := ⟨4254102995310082450,4674604471815241728⟩
private def g17_0 : Form := ⟨4177236680080577413288498,4590140221349295147712512⟩
private theorem g17_0_ticket (n : ℕ) : Ticket (value g17_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_1 : Form := ⟨1069372590100627817853225010,1175075896665419557814403072⟩
private theorem g17_1_ticket (n : ℕ) : Ticket (value g17_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_2 : Form := ⟨475276706711390141154883378,522255954073519803473068032⟩
private theorem g17_2_ticket (n : ℕ) : Ticket (value g17_2 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_2) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_3 : Form := ⟨39606392225949178423136050,43521329506126650289422336⟩
private theorem g17_3_ticket (n : ℕ) : Ticket (value g17_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_4 : Form := ⟨237638353355695070626866994,261127977036759901736534016⟩
private theorem g17_4_ticket (n : ℕ) : Ticket (value g17_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_5 : Form := ⟨601522081931603147524256818,660980191874298501270601728⟩
private theorem g17_5_ticket (n : ℕ) : Ticket (value g17_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_6 : Form := ⟨118819176677847535313433394,130563988518379950868267008⟩
private theorem g17_6_ticket (n : ℕ) : Ticket (value g17_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:58:6. -/
theorem pay17 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer17 n)) : Q P (buyer17 n) := by
  apply transfer inv low (by constructor <;> unfold buyer17 <;> omega) (by unfold buyer17; omega)
  intro budget
  have paid0 : Q P (value g17_0 n) :=
    cheap (x:=buyer17 n) low (g17_0_ticket n)
      (by unfold buyer17 g17_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g17_0 ⟨11064029343485422616,12157665459056928801⟩ ⟨99576264091368803609,109418989131512359209⟩
    74 74 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g17_1 n) :=
    cheap (x:=buyer17 n) low (g17_1_ticket n)
      (by unfold buyer17 g17_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g17_1 ⟨11064029343485422616,12157665459056928801⟩ ⟨1229336593720602515,1350851717672992089⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g17_2 n) :=
    cheap (x:=buyer17 n) low (g17_2_ticket n)
      (by unfold buyer17 g17_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g17_2 ⟨1229336593720602515,1350851717672992089⟩ ⟨11064029343485422612,12157665459056928801⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g17_3 n) :=
    cheap (x:=buyer17 n) low (g17_3_ticket n)
      (by unfold buyer17 g17_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g17_3 ⟨3688009781161807538,4052555153018976267⟩ ⟨11064029343485422612,12157665459056928801⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g17_4 n) :=
    cheap (x:=buyer17 n) low (g17_4_ticket n)
      (by unfold buyer17 g17_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g17_4 ⟨3688009781161807538,4052555153018976267⟩ ⟨653319868703470719926057,717897987691852588770249⟩
    83 83 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g17_5 n) :=
    cheap (x:=buyer17 n) low (g17_5_ticket n)
      (by unfold buyer17 g17_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g17_5 ⟨653319868703470719926057,717897987691852588770249⟩ ⟨217773289567823573308684,239299329230617529590083⟩
    78 78 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g17_6 n) :=
    cheap (x:=buyer17 n) low (g17_6_ticket n)
      (by unfold buyer17 g17_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g17_6 ⟨896186376822319232473,984770902183611232881⟩ ⟨217773289567823573308684,239299329230617529590083⟩
    82 82 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b17 ⟨896186376822319232473,984770902183611232881⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b17) ⟨99576264091368803609,109418989131512359209⟩
    43 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b17 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer18 (n : ℕ) : ℕ := 967271726064990610+9349208943630483456*n
private def b18 : Form := ⟨967271726064990610,9349208943630483456⟩
private def g18_0 : Form := ⟨648392934020679178711649074,6267071448882237641676816384⟩
private theorem g18_0_ticket (n : ℕ) : Ticket (value g18_0 n) := by
  let r := Row314JointInterior.b41472_28338[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_0) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_1 : Form := ⟨324196467010339589355824434,3133535724441118820838408192⟩
private theorem g18_1_ticket (n : ℕ) : Ticket (value g18_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_2 : Form := ⟨547081538079948057139290418,5287841534994388010164813824⟩
private theorem g18_2_ticket (n : ℕ) : Ticket (value g18_2 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_2) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_3 : Form := ⟨108065489003446529809319986,1044511908147039606946136064⟩
private theorem g18_3_ticket (n : ℕ) : Ticket (value g18_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:13:7. -/
theorem pay18 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer18 n)) : Q P (buyer18 n) := by
  apply transfer inv low (by constructor <;> unfold buyer18 <;> omega) (by unfold buyer18; omega)
  intro budget
  have paid0 : Q P (value g18_0 n) :=
    cheap (x:=buyer18 n) low (g18_0_ticket n)
      (by unfold buyer18 g18_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g18_0 ⟨1257835408793009780,12157665459056928801⟩ ⟨916962013010104129174,8862938119652501095929⟩
    86 86 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g18_1 n) :=
    cheap (x:=buyer18 n) low (g18_1_ticket n)
      (by unfold buyer18 g18_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g18_1 ⟨916962013010104129174,8862938119652501095929⟩ ⟨419278469597669927,4052555153018976267⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g18_2 n) :=
    cheap (x:=buyer18 n) low (g18_2_ticket n)
      (by unfold buyer18 g18_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g18_2 ⟨419278469597669927,4052555153018976267⟩ ⟨101884668112233792155,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g18_3 n) :=
    cheap (x:=buyer18 n) low (g18_3_ticket n)
      (by unfold buyer18 g18_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g18_3 ⟨101884668112233792155,984770902183611232881⟩ ⟨2750886039030312388769,26588814358957503287787⟩
    85 85 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b18 ⟨2750886039030312388769,26588814358957503287787⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b18) ⟨1257835408793009780,12157665459056928801⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b18 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.trans (edge1.trans (edge2.trans (edge3)))).symm.trans hi.symm)


abbrev buyer19 (n : ℕ) : ℕ := 1113353115809216914+9349208943630483456*n
private def b19 : Form := ⟨1113353115809216914,9349208943630483456⟩
private def g19_0 : Form := ⟨1093236218861519735919154,9180280442698590295425024⟩
private theorem g19_0_ticket (n : ℕ) : Ticket (value g19_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_1 : Form := ⟨279868472028549052446672946,2350151793330839115628806144⟩
private theorem g19_1_ticket (n : ℕ) : Ticket (value g19_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_2 : Form := ⟨74715862832816989540262194,627414791505681780502953984⟩
private theorem g19_2_ticket (n : ℕ) : Ticket (value g19_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_3 : Form := ⟨59034755818522065809590066,495735143905723875952951296⟩
private theorem g19_3_ticket (n : ℕ) : Ticket (value g19_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_4 : Form := ⟨19678251939507355053590578,165245047968574625317650432⟩
private theorem g19_4_ticket (n : ℕ) : Ticket (value g19_4 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_4) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_5 : Form := ⟨629704062064235369798115634,5287841534994388010164813824⟩
private theorem g19_5_ticket (n : ℕ) : Ticket (value g19_5 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_5) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_6 : Form := ⟨124385987568244023667853362,1044511908147039606946136064⟩
private theorem g19_6_ticket (n : ℕ) : Ticket (value g19_6 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_6) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:15:7. -/
theorem pay19 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer19 n)) : Q P (buyer19 n) := by
  apply transfer inv low (by constructor <;> unfold buyer19 <;> omega) (by unfold buyer19; omega)
  intro budget
  have paid0 : Q P (value g19_0 n) :=
    cheap (x:=buyer19 n) low (g19_0_ticket n)
      (by unfold buyer19 g19_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g19_0 ⟨13030190384316968596,109418989131512359209⟩ ⟨13030190384316968636,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g19_1 n) :=
    cheap (x:=buyer19 n) low (g19_1_ticket n)
      (by unfold buyer19 g19_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g19_1 ⟨13030190384316968596,109418989131512359209⟩ ⟨5958020294612240,50031545098999707⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g19_2 n) :=
    cheap (x:=buyer19 n) low (g19_2_ticket n)
      (by unfold buyer19 g19_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g19_2 ⟨117271713458852717447,984770902183611232881⟩ ⟨5958020294612240,50031545098999707⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g19_3 n) :=
    cheap (x:=buyer19 n) low (g19_3_ticket n)
      (by unfold buyer19 g19_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g19_3 ⟨482599643863591430,4052555153018976267⟩ ⟨117271713458852717447,984770902183611232881⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g19_4 n) :=
    cheap (x:=buyer19 n) low (g19_4_ticket n)
      (by unfold buyer19 g19_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g19_4 ⟨482599643863591430,4052555153018976267⟩ ⟨53622182651510159,450283905890997363⟩
    76 76 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g19_5 n) :=
    cheap (x:=buyer19 n) low (g19_5_ticket n)
      (by unfold buyer19 g19_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g19_5 ⟨53622182651510159,450283905890997363⟩ ⟨13030190384316968630,109418989131512359209⟩
    81 81 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g19_6 n) :=
    cheap (x:=buyer19 n) low (g19_6_ticket n)
      (by unfold buyer19 g19_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g19_6 ⟨13030190384316968630,109418989131512359209⟩ ⟨39090571152950905897,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b19 ⟨39090571152950905897,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b19) ⟨13030190384316968636,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b19 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6))))))).symm.trans hi.symm)


abbrev buyer20 (n : ℕ) : ℕ := 1259434505553443218+9349208943630483456*n
private def b20 : Form := ⟨1259434505553443218,9349208943630483456⟩
private def g20_0 : Form := ⟨59360548837376890045688626,440653461249532334180401152⟩
private theorem g20_0_ticket (n : ℕ) : Ticket (value g20_0 n) := by
  let r := Row314JointInterior.b41472_13490[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_0) (r:=r) .b41472_13490Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_1 : Form := ⟨11725540511086793081474866,87042659012253300578844672⟩
private theorem g20_1_ticket (n : ℕ) : Ticket (value g20_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_2 : Form := ⟨93804324088694344390019890,696341272098026404630757376⟩
private theorem g20_2_ticket (n : ℕ) : Ticket (value g20_2 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_2) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_3 : Form := ⟨105529864599781137489629746,783383931110279705209602048⟩
private theorem g20_3_ticket (n : ℕ) : Ticket (value g20_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_4 : Form := ⟨782585360649011730329650,5809396217645201671323648⟩
private theorem g20_4_ticket (n : ℕ) : Ticket (value g20_4 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_4) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_5 : Form := ⟨3961838388285621884793394,29410068351828833461075968⟩
private theorem g20_5_ticket (n : ℕ) : Ticket (value g20_5 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_5) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_6 : Form := ⟨712326586048522682456940850,5287841534994388010164813824⟩
private theorem g20_6_ticket (n : ℕ) : Ticket (value g20_6 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_6) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_7 : Form := ⟨140706486133041517526386738,1044511908147039606946136064⟩
private theorem g20_7_ticket (n : ℕ) : Ticket (value g20_7 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_7) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:17:7. -/
theorem pay20 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer20 n)) : Q P (buyer20 n) := by
  apply transfer inv low (by constructor <;> unfold buyer20 <;> omega) (by unfold buyer20; omega)
  intro budget
  have paid0 : Q P (value g20_0 n) :=
    cheap (x:=buyer20 n) low (g20_0_ticket n)
      (by unfold buyer20 g20_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g20_0 ⟨1637762454388538801,12157665459056928801⟩ ⟨545920818129512935,4052555153018976267⟩
    79 79 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g20_1 n) :=
    cheap (x:=buyer20 n) low (g20_1_ticket n)
      (by unfold buyer20 g20_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g20_1 ⟨545920818129512936,4052555153018976267⟩ ⟨1637762454388538801,12157665459056928801⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g20_2 n) :=
    cheap (x:=buyer20 n) low (g20_2_ticket n)
      (by unfold buyer20 g20_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g20_2 ⟨181973606043170978,1350851717672992089⟩ ⟨545920818129512936,4052555153018976267⟩
    86 86 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g20_3 n) :=
    cheap (x:=buyer20 n) low (g20_3_ticket n)
      (by unfold buyer20 g20_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g20_3 ⟨1637762454388538795,12157665459056928801⟩ ⟨181973606043170978,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g20_4 n) :=
    cheap (x:=buyer20 n) low (g20_4_ticket n)
      (by unfold buyer20 g20_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g20_4 ⟨1637762454388538795,12157665459056928801⟩ ⟨3581786487747734339375,26588814358957503287787⟩
    68 68 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g20_5 n) :=
    cheap (x:=buyer20 n) low (g20_5_ticket n)
      (by unfold buyer20 g20_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g20_5 ⟨3581786487747734339375,26588814358957503287787⟩ ⟨1637762454388538806,12157665459056928801⟩
    64 64 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g20_6 n) :=
    cheap (x:=buyer20 n) low (g20_6_ticket n)
      (by unfold buyer20 g20_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g20_6 ⟨1637762454388538806,12157665459056928801⟩ ⟨44219586268490547728,328256967394537077627⟩
    81 81 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g20_7 n) :=
    cheap (x:=buyer20 n) low (g20_7_ticket n)
      (by unfold buyer20 g20_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g20_7 ⟨44219586268490547728,328256967394537077627⟩ ⟨1193928829249244788838,8862938119652501095929⟩
    85 85 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b20 ⟨1193928829249244788838,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b20) ⟨545920818129512935,4052555153018976267⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b20 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))).symm.trans hi.symm)


abbrev buyer21 (n : ℕ) : ℕ := 1332475200425556370+9349208943630483456*n
private def b21 : Form := ⟨1332475200425556370,9349208943630483456⟩
private def g21_0 : Form := ⟨1308399041737267945968178,9180280442698590295425024⟩
private theorem g21_0_ticket (n : ℕ) : Ticket (value g21_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_1 : Form := ⟨29806965669577135394785330,209138263835227260167651328⟩
private theorem g21_1_ticket (n : ℕ) : Ticket (value g21_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_2 : Form := ⟨847842579045749629007483698,5948821726868686511435415552⟩
private theorem g21_2_ticket (n : ℕ) : Ticket (value g21_2 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_328[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g21_2) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_328 (List.getElem_mem (by decide +kernel))
    ⟨29946877481169157699,210119944214597861376⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g21_3 : Form := ⟨905386582213405487649837874,6352574763995028027592409088⟩
private theorem g21_3_ticket (n : ℕ) : Ticket (value g21_3 n) := by
  let donor := Row314JointCheap.book729_413[0]'(by decide +kernel)
  let origin := Row314FootRank.b729_383[0]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g21_3) (g:=donor) (e:=origin)
    .of729_413 (List.getElem_mem (by decide +kernel))
    .of729_383 (List.getElem_mem (by decide +kernel))
    ⟨31979404810213353462,224381014647131602944⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g21_4 : Form := ⟨74433367707720132041533234,522255954073519803473068032⟩
private theorem g21_4_ticket (n : ℕ) : Ticket (value g21_4 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_5 : Form := ⟨188409462010166584230130738,1321960383748597002541203456⟩
private theorem g21_5_ticket (n : ℕ) : Ticket (value g21_5 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_5) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_6 : Form := ⟨37216683853860066020766514,261127977036759901736534016⟩
private theorem g21_6_ticket (n : ℕ) : Ticket (value g21_6 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_6) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:18:7. -/
theorem pay21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer21 n)) : Q P (buyer21 n) := by
  apply transfer inv low (by constructor <;> unfold buyer21 <;> omega) (by unfold buyer21; omega)
  intro budget
  have paid0 : Q P (value g21_0 n) :=
    cheap (x:=buyer21 n) low (g21_0_ticket n)
      (by unfold buyer21 g21_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g21_0 ⟨5198232647362263173,36472996377170786403⟩ ⟨5198232647362263184,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g21_1 n) :=
    cheap (x:=buyer21 n) low (g21_1_ticket n)
      (by unfold buyer21 g21_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g21_1 ⟨5198232647362263173,36472996377170786403⟩ ⟨140352281478781105582,984770902183611232881⟩
    70 70 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g21_2 n) :=
    cheap (x:=buyer21 n) low (g21_2_ticket n)
      (by unfold buyer21 g21_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g21_2 ⟨140352281478781105582,984770902183611232881⟩ ⟨46784093826260368529,328256967394537077627⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g21_3 n) :=
    cheap (x:=buyer21 n) low (g21_3_ticket n)
      (by unfold buyer21 g21_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g21_3 ⟨46784093826260368529,328256967394537077627⟩ ⟨15594697942086789512,109418989131512359209⟩
    67 67 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g21_4 n) :=
    cheap (x:=buyer21 n) low (g21_4_ticket n)
      (by unfold buyer21 g21_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g21_4 ⟨15594697942086789512,109418989131512359209⟩ ⟨306950439594094277916977,2153693963075557766310747⟩
    84 84 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g21_5 n) :=
    cheap (x:=buyer21 n) low (g21_5_ticket n)
      (by unfold buyer21 g21_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g21_5 ⟨306950439594094277916977,2153693963075557766310747⟩ ⟨34105604399343808657442,239299329230617529590083⟩
    79 79 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g21_6 n) :=
    cheap (x:=buyer21 n) low (g21_6_ticket n)
      (by unfold buyer21 g21_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g21_6 ⟨1263170533309029953651,8862938119652501095929⟩ ⟨34105604399343808657442,239299329230617529590083⟩
    83 83 0 0 n (by decide +kernel) paid6
  have lo := Row314DyadicAnchor.contact inv b21 ⟨1263170533309029953651,8862938119652501095929⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b21) ⟨5198232647362263184,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b21 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.symm))))))).symm.trans hi.symm)


abbrev buyer22 (n : ℕ) : ℕ := 1405515895297669522+9349208943630483456*n
private def b22 : Form := ⟨1405515895297669522,9349208943630483456⟩
private def g22_0 : Form := ⟨1380119982695850682651186,9180280442698590295425024⟩
private theorem g22_0_ticket (n : ℕ) : Ticket (value g22_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_1 : Form := ⟨353310715570137774810073138,2350151793330839115628806144⟩
private theorem g22_1_ticket (n : ℕ) : Ticket (value g22_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_2 : Form := ⟨94322575067369545180979506,627414791505681780502953984⟩
private theorem g22_2_ticket (n : ℕ) : Ticket (value g22_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_3 : Form := ⟨74526479065575936933119794,495735143905723875952951296⟩
private theorem g22_3_ticket (n : ℕ) : Ticket (value g22_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_4 : Form := ⟨628107938791356044661264946,4178047632588158427784544256⟩
private theorem g22_4_ticket (n : ℕ) : Ticket (value g22_4 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_4) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_5 : Form := ⟨314053969395678021852217138,2089023816294079213892272128⟩
private theorem g22_5_ticket (n : ℕ) : Ticket (value g22_5 n) := by
  let r := Row314JointInterior.b4608_2738[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_5) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_6 : Form := ⟨132491518338801665468903986,881306922499064668360802304⟩
private theorem g22_6_ticket (n : ℕ) : Ticket (value g22_6 n) := by
  let r := Row314JointInterior.b4608_2738[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_6) (r:=r) .b4608_2738Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_7 : Form := ⟨628107938791356043686725938,4178047632588158427784544256⟩
private theorem g22_7_ticket (n : ℕ) : Ticket (value g22_7 n) := by
  let r := Row314JointInterior.b41472_100[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_7) (r:=r) .b41472_100Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_8 : Form := ⟨794949110032809995115766066,5287841534994388010164813824⟩
private theorem g22_8_ticket (n : ℕ) : Ticket (value g22_8 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_8) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_9 : Form := ⟨157026984697839011384920114,1044511908147039606946136064⟩
private theorem g22_9_ticket (n : ℕ) : Ticket (value g22_9 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_9) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:19:7. -/
theorem pay22 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer22 n)) : Q P (buyer22 n) := by
  apply transfer inv low (by constructor <;> unfold buyer22 <;> omega) (by unfold buyer22; omega)
  intro budget
  have paid0 : Q P (value g22_0 n) :=
    cheap (x:=buyer22 n) low (g22_0_ticket n)
      (by unfold buyer22 g22_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g22_0 ⟨609241992395434438,4052555153018976267⟩ ⟨5483177931558909953,36472996377170786403⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g22_1 n) :=
    cheap (x:=buyer22 n) low (g22_1_ticket n)
      (by unfold buyer22 g22_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g22_1 ⟨609241992395434438,4052555153018976267⟩ ⟨67693554710603828,450283905890997363⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g22_2 n) :=
    cheap (x:=buyer22 n) low (g22_2_ticket n)
      (by unfold buyer22 g22_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g22_2 ⟨3997236712106445348811,26588814358957503287787⟩ ⟨67693554710603828,450283905890997363⟩
    70 70 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g22_3 n) :=
    cheap (x:=buyer22 n) low (g22_3_ticket n)
      (by unfold buyer22 g22_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g22_3 ⟨5483177931558909946,36472996377170786403⟩ ⟨3997236712106445348811,26588814358957503287787⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g22_4 n) :=
    cheap (x:=buyer22 n) low (g22_4_ticket n)
      (by unfold buyer22 g22_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g22_4 ⟨5483177931558909946,36472996377170786403⟩ ⟨5483177931558909944,36472996377170786403⟩
    87 87 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g22_5 n) :=
    cheap (x:=buyer22 n) low (g22_5_ticket n)
      (by unfold buyer22 g22_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g22_5 ⟨5483177931558909944,36472996377170786403⟩ ⟨35975130408958008087610,239299329230617529590083⟩
    86 86 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g22_6 n) :=
    cheap (x:=buyer22 n) low (g22_6_ticket n)
      (by unfold buyer22 g22_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g22_6 ⟨35975130408958008087610,239299329230617529590083⟩ ⟨16449533794676729809,109418989131512359209⟩
    80 80 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g22_7 n) :=
    cheap (x:=buyer22 n) low (g22_7_ticket n)
      (by unfold buyer22 g22_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g22_7 ⟨203080664131811480,1350851717672992089⟩ ⟨16449533794676729809,109418989131512359209⟩
    87 87 0 0 n (by decide +kernel) paid7
  have paid8 : Q P (value g22_8 n) :=
    cheap (x:=buyer22 n) low (g22_8_ticket n)
      (by unfold buyer22 g22_8 value; norm_num <;> omega) budget
  have edge8 := Row314DyadicAnchor.align inv g22_8 ⟨203080664131811480,1350851717672992089⟩ ⟨148045804152090568697,984770902183611232881⟩
    81 81 0 0 n (by decide +kernel) paid8
  have paid9 : Q P (value g22_9 n) :=
    cheap (x:=buyer22 n) low (g22_9_ticket n)
      (by unfold buyer22 g22_9 value; norm_num <;> omega) budget
  have edge9 := Row314DyadicAnchor.align inv g22_9 ⟨148045804152090568697,984770902183611232881⟩ ⟨148045804152090568718,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid9
  have lo := Row314DyadicAnchor.contact inv b22 ⟨148045804152090568718,984770902183611232881⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b22) ⟨5483177931558909953,36472996377170786403⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b22 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.trans (edge6.trans (edge7.symm.trans (edge8.trans (edge9)))))))))).symm.trans hi.symm)


abbrev buyer23 (n : ℕ) : ℕ := 1770719369658235282+9349208943630483456*n
private def b23 : Form := ⟨1770719369658235282,9349208943630483456⟩
private def g23_0 : Form := ⟨1738724687488764366066226,9180280442698590295425024⟩
private theorem g23_0_ticket (n : ℕ) : Ticket (value g23_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_1 : Form := ⟨445113519997123677764323378,2350151793330839115628806144⟩
private theorem g23_1_ticket (n : ℕ) : Ticket (value g23_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_2 : Form := ⟨563346798746359655394648370,2974410863434343255717707776⟩
private theorem g23_2_ticket (n : ℕ) : Ticket (value g23_2 n) := by
  let r := Row314JointInterior.b124416_106674[4]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_2) (r:=r) .b124416_106674Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_3 : Form := ⟨24728528888729093244323890,130563988518379950868267008⟩
private theorem g23_3_ticket (n : ℕ) : Ticket (value g23_3 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_3) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 25-exact:24:7. -/
theorem pay23 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer23 n)) : Q P (buyer23 n) := by
  apply transfer inv low (by constructor <;> unfold buyer23 <;> omega) (by unfold buyer23; omega)
  intro budget
  have paid0 : Q P (value g23_0 n) :=
    cheap (x:=buyer23 n) low (g23_0_ticket n)
      (by unfold buyer23 g23_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g23_0 ⟨2302634784180714596,12157665459056928801⟩ ⟨20723713057626431390,109418989131512359209⟩
    75 75 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g23_1 n) :=
    cheap (x:=buyer23 n) low (g23_1_ticket n)
      (by unfold buyer23 g23_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g23_1 ⟨2302634784180714596,12157665459056928801⟩ ⟨255848309353412734,1350851717672992089⟩
    83 83 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g23_2 n) :=
    cheap (x:=buyer23 n) low (g23_2_ticket n)
      (by unfold buyer23 g23_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g23_2 ⟨6907904352542143793,36472996377170786403⟩ ⟨255848309353412734,1350851717672992089⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g23_3 n) :=
    cheap (x:=buyer23 n) low (g23_3_ticket n)
      (by unfold buyer23 g23_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g23_3 ⟨6907904352542143793,36472996377170786403⟩ ⟨62171139172879294168,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b23 ⟨62171139172879294168,328256967394537077627⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b23) ⟨20723713057626431390,109418989131512359209⟩
    44 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b23 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3)))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact25Paths2
