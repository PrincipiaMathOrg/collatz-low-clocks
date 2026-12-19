import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact24Paths0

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


abbrev buyer0 (n : ℕ) : ℕ := 36002866445547922+73040694872113152*n
private def b0 : Form := ⟨36002866445547922,73040694872113152⟩
private def g0_0 : Form := ⟨10181473840058219455094578,20655630996071828164706304⟩
private theorem g0_0_ticket (n : ℕ) : Ticket (value g0_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_1 : Form := ⟨20362947680116438939279666,41311261992143656329412608⟩
private theorem g0_1_ticket (n : ℕ) : Ticket (value g0_1 n) := by
  let r := Row314JointInterior.b41472_26596[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_1) (r:=r) .b41472_26596Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g0_2 : Form := ⟨4022310652862506461169714,8160249282398746929266688⟩
private theorem g0_2_ticket (n : ℕ) : Ticket (value g0_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g0_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:0:1. -/
theorem pay0 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer0 n)) : Q P (buyer0 n) := by
  apply transfer inv low (by constructor <;> unfold buyer0 <;> omega) (by unfold buyer0; omega)
  intro budget
  have paid0 : Q P (value g0_0 n) :=
    cheap (x:=buyer0 n) low (g0_0_ticket n)
      (by unfold buyer0 g0_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g0_0 ⟨221951767501089244,450283905890997363⟩ ⟨221951767501089245,450283905890997363⟩
    73 73 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g0_1 n) :=
    cheap (x:=buyer0 n) low (g0_1_ticket n)
      (by unfold buyer0 g0_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g0_1 ⟨221951767501089244,450283905890997363⟩ ⟨1997565907509803195,4052555153018976267⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g0_2 n) :=
    cheap (x:=buyer0 n) low (g0_2_ticket n)
      (by unfold buyer0 g0_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g0_2 ⟨1997565907509803195,4052555153018976267⟩ ⟨17978093167588228865,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b0 ⟨17978093167588228865,36472996377170786403⟩
    37 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b0) ⟨221951767501089245,450283905890997363⟩
    37 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b0 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2))).symm.trans hi.symm)


abbrev buyer1 (n : ℕ) : ℕ := 291645298497943954+292162779488452608*n
private def b1 : Form := ⟨291645298497943954,292162779488452608⟩
private def g1_0 : Form := ⟨286375633077463948235314,286883763834330946732032⟩
private theorem g1_0_ticket (n : ℕ) : Ticket (value g1_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_1 : Form := ⟨164952364652619234383008306,165245047968574625317650432⟩
private theorem g1_1_ticket (n : ℕ) : Ticket (value g1_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_2 : Form := ⟨78287938692551706999508786,78426848938210222562869248⟩
private theorem g1_2_ticket (n : ℕ) : Ticket (value g1_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g1_3 : Form := ⟨173776976753376642108002866,174085318024506601157689344⟩
private theorem g1_3_ticket (n : ℕ) : Ticket (value g1_3 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g1_3) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:7:3. -/
theorem pay1 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer1 n)) : Q P (buyer1 n) := by
  apply transfer inv low (by constructor <;> unfold buyer1 <;> omega) (by unfold buyer1; omega)
  intro budget
  have paid0 : Q P (value g1_0 n) :=
    cheap (x:=buyer1 n) low (g1_0_ticket n)
      (by unfold buyer1 g1_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g1_0 ⟨4045377235769054990,4052555153018976267⟩ ⟨12136131707307165107,12157665459056928801⟩
    70 70 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g1_1 n) :=
    cheap (x:=buyer1 n) low (g1_1_ticket n)
      (by unfold buyer1 g1_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g1_1 ⟨1348459078589684999,1350851717672992089⟩ ⟨4045377235769054990,4052555153018976267⟩
    76 76 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g1_2 n) :=
    cheap (x:=buyer1 n) low (g1_2_ticket n)
      (by unfold buyer1 g1_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g1_2 ⟨327675556097293454419,328256967394537077627⟩ ⟨1348459078589684999,1350851717672992089⟩
    67 67 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g1_3 n) :=
    cheap (x:=buyer1 n) low (g1_3_ticket n)
      (by unfold buyer1 g1_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g1_3 ⟨36408395121921495319,36472996377170786403⟩ ⟨327675556097293454419,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid3
  have lo := Row314DyadicAnchor.contact inv b1 ⟨36408395121921495319,36472996377170786403⟩
    39 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b1) ⟨12136131707307165107,12157665459056928801⟩
    39 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b1 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm)))).symm.trans hi.symm)


abbrev buyer2 (n : ℕ) : ℕ := 218604603625830802+584325558976905216*n
private def b2 : Form := ⟨218604603625830802,584325558976905216⟩
private def g2_0 : Form := ⟨214654692118881211552306,573767527668661893464064⟩
private theorem g2_0_ticket (n : ℕ) : Ticket (value g2_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_1 : Form := ⟨54951601182433590208759858,146884487083177444726800384⟩
private theorem g2_1_ticket (n : ℕ) : Ticket (value g2_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_2 : Form := ⟨13737900295608397555027762,36721121770794361181700096⟩
private theorem g2_2_ticket (n : ℕ) : Ticket (value g2_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_3 : Form := ⟨123641102660475578053595698,330490095937149250635300864⟩
private theorem g2_3_ticket (n : ℕ) : Ticket (value g2_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_4 : Form := ⟨58681226457999151358791474,156853697876420445125738496⟩
private theorem g2_4_ticket (n : ℕ) : Ticket (value g2_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g2_5 : Form := ⟨130255647247249991818580530,348170636049013202315378688⟩
private theorem g2_5_ticket (n : ℕ) : Ticket (value g2_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g2_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:5:4. -/
theorem pay2 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer2 n)) : Q P (buyer2 n) := by
  apply transfer inv low (by constructor <;> unfold buyer2 <;> omega) (by unfold buyer2; omega)
  intro budget
  have paid0 : Q P (value g2_0 n) :=
    cheap (x:=buyer2 n) low (g2_0_ticket n)
      (by unfold buyer2 g2_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g2_0 ⟨168457691528572829,450283905890997363⟩ ⟨4548357671271466454,12157665459056928801⟩
    71 71 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g2_1 n) :=
    cheap (x:=buyer2 n) low (g2_1_ticket n)
      (by unfold buyer2 g2_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g2_1 ⟨168457691528572829,450283905890997363⟩ ⟨18717521280952537,50031545098999707⟩
    79 79 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g2_2 n) :=
    cheap (x:=buyer2 n) low (g2_2_ticket n)
      (by unfold buyer2 g2_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g2_2 ⟨4548357671271466385,12157665459056928801⟩ ⟨18717521280952537,50031545098999707⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g2_3 n) :=
    cheap (x:=buyer2 n) low (g2_3_ticket n)
      (by unfold buyer2 g2_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g2_3 ⟨505373074585718489,1350851717672992089⟩ ⟨4548357671271466385,12157665459056928801⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g2_4 n) :=
    cheap (x:=buyer2 n) low (g2_4_ticket n)
      (by unfold buyer2 g2_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g2_4 ⟨40935219041443197502,109418989131512359209⟩ ⟨505373074585718489,1350851717672992089⟩
    68 68 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g2_5 n) :=
    cheap (x:=buyer2 n) low (g2_5_ticket n)
      (by unfold buyer2 g2_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g2_5 ⟨4548357671271466453,12157665459056928801⟩ ⟨40935219041443197502,109418989131512359209⟩
    85 85 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b2 ⟨4548357671271466453,12157665459056928801⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b2) ⟨4548357671271466454,12157665459056928801⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b2 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer3 (n : ℕ) : ℕ := 437726688242170258+584325558976905216*n
private def b3 : Form := ⟨437726688242170258,584325558976905216⟩
private def g3_0 : Form := ⟨429817514994629421601330,573767527668661893464064⟩
private theorem g3_0_ticket (n : ℕ) : Ticket (value g3_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_1 : Form := ⟨391229453648444913844261426,522255954073519803473068032⟩
private theorem g3_1_ticket (n : ℕ) : Ticket (value g3_1 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_1) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_2 : Form := ⟨247574888636906547041833522,330490095937149250635300864⟩
private theorem g3_2_ticket (n : ℕ) : Ticket (value g3_2 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_2) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_3 : Form := ⟨117501363161656818280943410,156853697876420445125738496⟩
private theorem g3_3_ticket (n : ℕ) : Ticket (value g3_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g3_4 : Form := ⟨260819635765629942686847538,348170636049013202315378688⟩
private theorem g3_4_ticket (n : ℕ) : Ticket (value g3_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g3_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:11:4. -/
theorem pay3 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer3 n)) : Q P (buyer3 n) := by
  apply transfer inv low (by constructor <;> unfold buyer3 <;> omega) (by unfold buyer3; omega)
  intro budget
  have paid0 : Q P (value g3_0 n) :=
    cheap (x:=buyer3 n) low (g3_0_ticket n)
      (by unfold buyer3 g3_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g3_0 ⟨3035827406139271562,4052555153018976267⟩ ⟨9107482218417814754,12157665459056928801⟩
    71 71 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g3_1 n) :=
    cheap (x:=buyer3 n) low (g3_1_ticket n)
      (by unfold buyer3 g3_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g3_1 ⟨3035827406139271562,4052555153018976267⟩ ⟨27322446655253444057,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g3_2 n) :=
    cheap (x:=buyer3 n) low (g3_2_ticket n)
      (by unfold buyer3 g3_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g3_2 ⟨1011942468713090522,1350851717672992089⟩ ⟨27322446655253444057,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g3_3 n) :=
    cheap (x:=buyer3 n) low (g3_3_ticket n)
      (by unfold buyer3 g3_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g3_3 ⟨737706059691842989849,984770902183611232881⟩ ⟨1011942468713090522,1350851717672992089⟩
    68 68 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g3_4 n) :=
    cheap (x:=buyer3 n) low (g3_4_ticket n)
      (by unfold buyer3 g3_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g3_4 ⟨81967339965760332781,109418989131512359209⟩ ⟨737706059691842989849,984770902183611232881⟩
    85 85 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b3 ⟨81967339965760332781,109418989131512359209⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b3) ⟨9107482218417814754,12157665459056928801⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b3 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer4 (n : ℕ) : ℕ := 510767383114283410+584325558976905216*n
private def b4 : Form := ⟨510767383114283410,584325558976905216⟩
private def g4_0 : Form := ⟨501538455953212158284338,573767527668661893464064⟩
private theorem g4_0_ticket (n : ℕ) : Ticket (value g4_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_1 : Form := ⟨171191792965363083485418034,195845982777569926302400512⟩
private theorem g4_1_ticket (n : ℕ) : Ticket (value g4_1 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_1) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_2 : Form := ⟨456511447907634889278394930,522255954073519803473068032⟩
private theorem g4_2_ticket (n : ℕ) : Ticket (value g4_2 n) := by
  let r := Row314JointInterior.b41472_33508[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_2) (r:=r) .b41472_33508Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_3 : Form := ⟨288886150629050203371246130,330490095937149250635300864⟩
private theorem g4_3_ticket (n : ℕ) : Ticket (value g4_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_4 : Form := ⟨137108075396209373921660722,156853697876420445125738496⟩
private theorem g4_4_ticket (n : ℕ) : Ticket (value g4_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g4_5 : Form := ⟨304340965271756592976269874,348170636049013202315378688⟩
private theorem g4_5_ticket (n : ℕ) : Ticket (value g4_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g4_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:13:4. -/
theorem pay4 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer4 n)) : Q P (buyer4 n) := by
  apply transfer inv low (by constructor <;> unfold buyer4 <;> omega) (by unfold buyer4; omega)
  intro budget
  have paid0 : Q P (value g4_0 n) :=
    cheap (x:=buyer4 n) low (g4_0_ticket n)
      (by unfold buyer4 g4_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g4_0 ⟨1180798933422214532,1350851717672992089⟩ ⟨3542396800266643618,4052555153018976267⟩
    71 71 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g4_1 n) :=
    cheap (x:=buyer4 n) low (g4_1_ticket n)
      (by unfold buyer4 g4_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g4_1 ⟨1180798933422214532,1350851717672992089⟩ ⟨10627190400799930787,12157665459056928801⟩
    81 81 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g4_2 n) :=
    cheap (x:=buyer4 n) low (g4_2_ticket n)
      (by unfold buyer4 g4_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g4_2 ⟨10627190400799930787,12157665459056928801⟩ ⟨31881571202399792357,36472996377170786403⟩
    84 84 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g4_3 n) :=
    cheap (x:=buyer4 n) low (g4_3_ticket n)
      (by unfold buyer4 g4_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g4_3 ⟨393599644474071511,450283905890997363⟩ ⟨31881571202399792357,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g4_4 n) :=
    cheap (x:=buyer4 n) low (g4_4_ticket n)
      (by unfold buyer4 g4_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g4_4 ⟨286934140821598131320,328256967394537077627⟩ ⟨393599644474071511,450283905890997363⟩
    68 68 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g4_5 n) :=
    cheap (x:=buyer4 n) low (g4_5_ticket n)
      (by unfold buyer4 g4_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g4_5 ⟨31881571202399792561,36472996377170786403⟩ ⟨286934140821598131320,328256967394537077627⟩
    85 85 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b4 ⟨31881571202399792561,36472996377170786403⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b4) ⟨3542396800266643618,4052555153018976267⟩
    40 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b4 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer5 (n : ℕ) : ℕ := 72523213881604498+1168651117953810432*n
private def b5 : Form := ⟨72523213881604498,1168651117953810432⟩
private def g5_0 : Form := ⟨71212810201715738186290,1147535055337323786928128⟩
private theorem g5_0_ticket (n : ℕ) : Ticket (value g5_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_1 : Form := ⟨2700811764687293183899954,43521329506126650289422336⟩
private theorem g5_1_ticket (n : ℕ) : Ticket (value g5_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g5_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨71547078150836445,1152921504606846976⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g5_2 : Form := ⟨4051217647030939776608050,65281994259189975434133504⟩
private theorem g5_2_ticket (n : ℕ) : Ticket (value g5_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_3 : Form := ⟨10254644669047066309538866,165245047968574625317650432⟩
private theorem g5_3_ticket (n : ℕ) : Ticket (value g5_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g5_4 : Form := ⟨2025608823515469888303922,32640997129594987717066752⟩
private theorem g5_4_ticket (n : ℕ) : Ticket (value g5_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g5_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:1:5. -/
theorem pay5 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer5 n)) : Q P (buyer5 n) := by
  apply transfer inv low (by constructor <;> unfold buyer5 <;> omega) (by unfold buyer5; omega)
  intro budget
  have paid0 : Q P (value g5_0 n) :=
    cheap (x:=buyer5 n) low (g5_0_ticket n)
      (by unfold buyer5 g5_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g5_0 ⟨251490217751205698,4052555153018976267⟩ ⟨251490217751205709,4052555153018976267⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g5_1 n) :=
    cheap (x:=buyer5 n) low (g5_1_ticket n)
      (by unfold buyer5 g5_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g5_1 ⟨251490217751205698,4052555153018976267⟩ ⟨2263411959760851269,36472996377170786403⟩
    82 82 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g5_2 n) :=
    cheap (x:=buyer5 n) low (g5_2_ticket n)
      (by unfold buyer5 g5_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g5_2 ⟨2263411959760851269,36472996377170786403⟩ ⟨1650027318665660574470,26588814358957503287787⟩
    81 81 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g5_3 n) :=
    cheap (x:=buyer5 n) low (g5_3_ticket n)
      (by unfold buyer5 g5_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g5_3 ⟨1650027318665660574470,26588814358957503287787⟩ ⟨4950081955996981723406,79766443076872509863361⟩
    76 76 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g5_4 n) :=
    cheap (x:=buyer5 n) low (g5_4_ticket n)
      (by unfold buyer5 g5_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g5_4 ⟨6790235879282554138,109418989131512359209⟩ ⟨4950081955996981723406,79766443076872509863361⟩
    80 80 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b5 ⟨6790235879282554138,109418989131512359209⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b5) ⟨251490217751205709,4052555153018976267⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b5 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer6 (n : ℕ) : ℕ := 364685993370057106+1168651117953810432*n
private def b6 : Form := ⟨364685993370057106,1168651117953810432⟩
private def g6_0 : Form := ⟨358096574036046684918322,1147535055337323786928128⟩
private theorem g6_0_ticket (n : ℕ) : Ticket (value g6_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_1 : Form := ⟨91672722953227951390459954,293768974166354889453600768⟩
private theorem g6_1_ticket (n : ℕ) : Ticket (value g6_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_2 : Form := ⟨22918180738306987850452786,73442243541588722363400192⟩
private theorem g6_2_ticket (n : ℕ) : Ticket (value g6_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_3 : Form := ⟨206263626644762890712420914,660980191874298501270601728⟩
private theorem g6_3_ticket (n : ℕ) : Ticket (value g6_3 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_3) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_4 : Form := ⟨97894650927104262640226098,313707395752840890251476992⟩
private theorem g6_4_ticket (n : ℕ) : Ticket (value g6_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g6_5 : Form := ⟨217298306259503292397425202,696341272098026404630757376⟩
private theorem g6_5_ticket (n : ℕ) : Ticket (value g6_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g6_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:9:5. -/
theorem pay6 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer6 n)) : Q P (buyer6 n) := by
  apply transfer inv low (by constructor <;> unfold buyer6 <;> omega) (by unfold buyer6; omega)
  intro budget
  have paid0 : Q P (value g6_0 n) :=
    cheap (x:=buyer6 n) low (g6_0_ticket n)
      (by unfold buyer6 g6_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g6_0 ⟨3793887018017849294,12157665459056928801⟩ ⟨1264629006005949776,4052555153018976267⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g6_1 n) :=
    cheap (x:=buyer6 n) low (g6_1_ticket n)
      (by unfold buyer6 g6_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g6_1 ⟨3793887018017849294,12157665459056928801⟩ ⟨15612703777851232,50031545098999707⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g6_2 n) :=
    cheap (x:=buyer6 n) low (g6_2_ticket n)
      (by unfold buyer6 g6_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g6_2 ⟨11381661054053547878,36472996377170786403⟩ ⟨15612703777851232,50031545098999707⟩
    78 78 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g6_3 n) :=
    cheap (x:=buyer6 n) low (g6_3_ticket n)
      (by unfold buyer6 g6_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g6_3 ⟨46838111333553695,150094635296999121⟩ ⟨11381661054053547878,36472996377170786403⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g6_4 n) :=
    cheap (x:=buyer6 n) low (g6_4_ticket n)
      (by unfold buyer6 g6_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g6_4 ⟨307304848459445792870,984770902183611232881⟩ ⟨46838111333553695,150094635296999121⟩
    69 69 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g6_5 n) :=
    cheap (x:=buyer6 n) low (g6_5_ticket n)
      (by unfold buyer6 g6_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g6_5 ⟨11381661054053547980,36472996377170786403⟩ ⟨307304848459445792870,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b6 ⟨11381661054053547980,36472996377170786403⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b6) ⟨1264629006005949776,4052555153018976267⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b6 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


abbrev buyer7 (n : ℕ) : ℕ := 656848772858509714+1168651117953810432*n
private def b7 : Form := ⟨656848772858509714,1168651117953810432⟩
private def g7_0 : Form := ⟨644980337870377631650354,1147535055337323786928128⟩
private theorem g7_0_ticket (n : ℕ) : Ticket (value g7_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_1 : Form := ⟨859973783827170174990130,1530046740449765049237504⟩
private theorem g7_1_ticket (n : ℕ) : Ticket (value g7_1 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_1) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_2 : Form := ⟨61918112435556252570232114,110163365312383083545100288⟩
private theorem g7_2_ticket (n : ℕ) : Ticket (value g7_2 n) := by
  let donor := Row314JointCheap.book729_13[0]'(by decide +kernel)
  let origin := Row314FootRank.b243_212[29]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g7_2) (g:=donor) (e:=origin)
    .of729_13 (List.getElem_mem (by decide +kernel))
    .of243_212 (List.getElem_mem (by decide +kernel))
    ⟨102516863802334090,182395784908505088⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g7_3 : Form := ⟨73384429553251854888498994,130563988518379950868267008⟩
private theorem g7_3_ticket (n : ℕ) : Ticket (value g7_3 n) := by
  let r := Row314JointInterior.b124416_60594[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_3) (r:=r) .b124416_60594Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_4 : Form := ⟨176321499865314485203095346,313707395752840890251476992⟩
private theorem g7_4_ticket (n : ℕ) : Ticket (value g7_4 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_4) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g7_5 : Form := ⟨391383624284009893555114546,696341272098026404630757376⟩
private theorem g7_5_ticket (n : ℕ) : Ticket (value g7_5 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g7_5) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 24-exact:17:5. -/
theorem pay7 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer7 n)) : Q P (buyer7 n) := by
  apply transfer inv low (by constructor <;> unfold buyer7 <;> omega) (by unfold buyer7; omega)
  intro budget
  have paid0 : Q P (value g7_0 n) :=
    cheap (x:=buyer7 n) low (g7_0_ticket n)
      (by unfold buyer7 g7_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g7_0 ⟨759255931420231277,1350851717672992089⟩ ⟨6833303382782081528,12157665459056928801⟩
    72 72 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g7_1 n) :=
    cheap (x:=buyer7 n) low (g7_1_ticket n)
      (by unfold buyer7 g7_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g7_1 ⟨759255931420231277,1350851717672992089⟩ ⟨6833303382782081485,12157665459056928801⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g7_2 n) :=
    cheap (x:=buyer7 n) low (g7_2_ticket n)
      (by unfold buyer7 g7_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g7_2 ⟨6833303382782081485,12157665459056928801⟩ ⟨20499910148346244445,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g7_3 n) :=
    cheap (x:=buyer7 n) low (g7_3_ticket n)
      (by unfold buyer7 g7_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g7_3 ⟨253085310473410426,450283905890997363⟩ ⟨20499910148346244445,36472996377170786403⟩
    82 82 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g7_4 n) :=
    cheap (x:=buyer7 n) low (g7_4_ticket n)
      (by unfold buyer7 g7_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g7_4 ⟨553497574005348601090,984770902183611232881⟩ ⟨253085310473410426,450283905890997363⟩
    69 69 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g7_5 n) :=
    cheap (x:=buyer7 n) low (g7_5_ticket n)
      (by unfold buyer7 g7_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g7_5 ⟨184499191335116201228,328256967394537077627⟩ ⟨553497574005348601090,984770902183611232881⟩
    86 86 0 0 n (by decide +kernel) paid5
  have lo := Row314DyadicAnchor.contact inv b7 ⟨184499191335116201228,328256967394537077627⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b7) ⟨6833303382782081528,12157665459056928801⟩
    41 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b7 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm)))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact24Paths0
