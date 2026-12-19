import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFiveExact26Paths2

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


abbrev buyer16 (n : ℕ) : ℕ := 12544221863294925202+18698417887260966912*n
private def b16 : Form := ⟨12544221863294925202,18698417887260966912⟩
private def g16_0 : Form := ⟨12317563478879718026809906,18360560885397180590850048⟩
private theorem g16_0_ticket (n : ℕ) : Ticket (value g16_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_1 : Form := ⟨3367313916038742915729837874,5019318332045454244023631872⟩
private theorem g16_1_ticket (n : ℕ) : Ticket (value g16_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g16_2 : Form := ⟨7474480001406122228158599730,11141460353568422474092118016⟩
private theorem g16_2_ticket (n : ℕ) : Ticket (value g16_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g16_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:85:7. -/
theorem pay16 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer16 n)) : Q P (buyer16 n) := by
  apply transfer inv low (by constructor <;> unfold buyer16 <;> omega) (by unfold buyer16; omega)
  intro budget
  have paid0 : Q P (value g16_0 n) :=
    cheap (x:=buyer16 n) low (g16_0_ticket n)
      (by unfold buyer16 g16_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g16_0 ⟨8156222295257923697,12157665459056928801⟩ ⟨73406000657321313286,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g16_1 n) :=
    cheap (x:=buyer16 n) low (g16_1_ticket n)
      (by unfold buyer16 g16_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g16_1 ⟨160538923437561712116494,239299329230617529590083⟩ ⟨8156222295257923697,12157665459056928801⟩
    73 73 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g16_2 n) :=
    cheap (x:=buyer16 n) low (g16_2_ticket n)
      (by unfold buyer16 g16_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g16_2 ⟨1981962017747675458715,2954312706550833698643⟩ ⟨160538923437561712116494,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b16 ⟨1981962017747675458715,2954312706550833698643⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b16) ⟨73406000657321313286,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b16 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer17 (n : ℕ) : ℕ := 14881524099202546066+18698417887260966912*n
private def b17 : Form := ⟨14881524099202546066,18698417887260966912⟩
private def g17_0 : Form := ⟨14612633589554365600666162,18360560885397180590850048⟩
private theorem g17_0_ticket (n : ℕ) : Ticket (value g17_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_1 : Form := ⟨3740834198925917593821906994,4700303586661678231257612288⟩
private theorem g17_1_ticket (n : ℕ) : Ticket (value g17_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_2 : Form := ⟨935208549731479398458314546,1175075896665419557814403072⟩
private theorem g17_2_ticket (n : ℕ) : Ticket (value g17_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_3 : Form := ⟨561758724498434722914460978,705841640443892003065823232⟩
private theorem g17_3_ticket (n : ℕ) : Ticket (value g17_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_4 : Form := ⟨3036922386740851314090947122,3815848665762760518405193728⟩
private theorem g17_4_ticket (n : ℕ) : Ticket (value g17_4 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_5 : Form := ⟨3199391485619991507848899378,4019988717840603673710821376⟩
private theorem g17_5_ticket (n : ℕ) : Ticket (value g17_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_6 : Form := ⟨3994728707544424696232791858,5019318332045454244023631872⟩
private theorem g17_6_ticket (n : ℕ) : Ticket (value g17_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g17_7 : Form := ⟨8867162545602175037420114482,11141460353568422474092118016⟩
private theorem g17_7_ticket (n : ℕ) : Ticket (value g17_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g17_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:101:7. -/
theorem pay17 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer17 n)) : Q P (buyer17 n) := by
  apply transfer inv low (by constructor <;> unfold buyer17 <;> omega) (by unfold buyer17; omega)
  intro budget
  have paid0 : Q P (value g17_0 n) :=
    cheap (x:=buyer17 n) low (g17_0_ticket n)
      (by unfold buyer17 g17_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g17_0 ⟨3225310159213346599,4052555153018976267⟩ ⟨87083374298760358187,109418989131512359209⟩
    76 76 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g17_1 n) :=
    cheap (x:=buyer17 n) low (g17_1_ticket n)
      (by unfold buyer17 g17_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g17_1 ⟨3225310159213346599,4052555153018976267⟩ ⟨3225310159213346600,4052555153018976267⟩
    84 84 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g17_2 n) :=
    cheap (x:=buyer17 n) low (g17_2_ticket n)
      (by unfold buyer17 g17_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g17_2 ⟨29027791432920119390,36472996377170786403⟩ ⟨3225310159213346600,4052555153018976267⟩
    82 82 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g17_3 n) :=
    cheap (x:=buyer17 n) low (g17_3_ticket n)
      (by unfold buyer17 g17_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g17_3 ⟨63483779863796301105848,79766443076872509863361⟩ ⟨29027791432920119390,36472996377170786403⟩
    67 67 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g17_4 n) :=
    cheap (x:=buyer17 n) low (g17_4_ticket n)
      (by unfold buyer17 g17_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g17_4 ⟨571354018774166709952609,717897987691852588770249⟩ ⟨63483779863796301105848,79766443076872509863361⟩
    52 52 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g17_5 n) :=
    cheap (x:=buyer17 n) low (g17_5_ticket n)
      (by unfold buyer17 g17_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g17_5 ⟨87083374298760358172,109418989131512359209⟩ ⟨571354018774166709952609,717897987691852588770249⟩
    60 60 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g17_6 n) :=
    cheap (x:=buyer17 n) low (g17_6_ticket n)
      (by unfold buyer17 g17_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g17_6 ⟨190451339591388903315254,239299329230617529590083⟩ ⟨87083374298760358172,109418989131512359209⟩
    73 73 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g17_7 n) :=
    cheap (x:=buyer17 n) low (g17_7_ticket n)
      (by unfold buyer17 g17_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g17_7 ⟨783750368688843223682,984770902183611232881⟩ ⟨190451339591388903315254,239299329230617529590083⟩
    90 90 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b17 ⟨783750368688843223682,984770902183611232881⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b17) ⟨87083374298760358187,109418989131512359209⟩
    45 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b17 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer18 (n : ℕ) : ℕ := 5532315155572062610+37396835774521933824*n
private def b18 : Form := ⟨5532315155572062610,37396835774521933824⟩
private def g18_0 : Form := ⟨5432353146855775305241138,36721121770794361181700096⟩
private theorem g18_0_ticket (n : ℕ) : Ticket (value g18_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_1 : Form := ⟨10312982927234010935709490,69712754611742420055883776⟩
private theorem g18_1_ticket (n : ℕ) : Ticket (value g18_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g18_2 : Form := ⟨77260133644171026601478194,522255954073519803473068032⟩
private theorem g18_2_ticket (n : ℕ) : Ticket (value g18_2 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g18_2) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:37:8. -/
theorem pay18 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer18 n)) : Q P (buyer18 n) := by
  apply transfer inv low (by constructor <;> unfold buyer18 <;> omega) (by unfold buyer18; omega)
  intro budget
  have paid0 : Q P (value g18_0 n) :=
    cheap (x:=buyer18 n) low (g18_0_ticket n)
      (by unfold buyer18 g18_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g18_0 ⟨5395646622167363096,36472996377170786403⟩ ⟨48560819599506267874,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g18_1 n) :=
    cheap (x:=buyer18 n) low (g18_1_ticket n)
      (by unfold buyer18 g18_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g18_1 ⟨48560819599506267866,328256967394537077627⟩ ⟨5395646622167363096,36472996377170786403⟩
    70 70 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g18_2 n) :=
    cheap (x:=buyer18 n) low (g18_2_ticket n)
      (by unfold buyer18 g18_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g18_2 ⟨48560819599506267866,328256967394537077627⟩ ⟨145682458798518803621,984770902183611232881⟩
    84 84 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b18 ⟨145682458798518803621,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b18) ⟨48560819599506267874,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b18 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2))).symm.trans hi.symm)


abbrev buyer19 (n : ℕ) : ℕ := 10206919627387304338+37396835774521933824*n
private def b19 : Form := ⟨10206919627387304338,37396835774521933824⟩
private def g19_0 : Form := ⟨10022493368205070452953650,36721121770794361181700096⟩
private theorem g19_0_ticket (n : ℕ) : Ticket (value g19_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_1 : Form := ⟨2565758302260498036007503922,9400607173323356462515224576⟩
private theorem g19_1_ticket (n : ℕ) : Ticket (value g19_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_2 : Form := ⟨641439575565124509004713778,2350151793330839115628806144⟩
private theorem g19_2_ticket (n : ℕ) : Ticket (value g19_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_3 : Form := ⟨385298314387461722148005170,1411683280887784006131646464⟩
private theorem g19_3_ticket (n : ℕ) : Ticket (value g19_3 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_3) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_4 : Form := ⟨2082960220300161184489648690,7631697331525521036810387456⟩
private theorem g19_4_ticket (n : ℕ) : Ticket (value g19_4 n) := by
  let r := Row314JointInterior.b41472_41138[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_4) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_5 : Form := ⟨2194394306159840589421194034,8039977435681207347421642752⟩
private theorem g19_5_ticket (n : ℕ) : Ticket (value g19_5 n) := by
  let r := Row314JointInterior.b41472_41138[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_5) (r:=r) .b41472_41138Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_6 : Form := ⟨2739899124533061135226883890,10038636664090908488047263744⟩
private theorem g19_6_ticket (n : ℕ) : Ticket (value g19_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g19_7 : Form := ⟨6081797457210069418897084978,22282920707136844948184236032⟩
private theorem g19_7_ticket (n : ℕ) : Ticket (value g19_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g19_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:69:8. -/
theorem pay19 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer19 n)) : Q P (buyer19 n) := by
  apply transfer inv low (by constructor <;> unfold buyer19 <;> omega) (by unfold buyer19; omega)
  intro budget
  have paid0 : Q P (value g19_0 n) :=
    cheap (x:=buyer19 n) low (g19_0_ticket n)
      (by unfold buyer19 g19_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g19_0 ⟨9954771169313711396,36472996377170786403⟩ ⟨268778821571470207732,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g19_1 n) :=
    cheap (x:=buyer19 n) low (g19_1_ticket n)
      (by unfold buyer19 g19_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g19_1 ⟨9954771169313711396,36472996377170786403⟩ ⟨3318257056437903800,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g19_2 n) :=
    cheap (x:=buyer19 n) low (g19_2_ticket n)
      (by unfold buyer19 g19_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g19_2 ⟨29864313507941134184,109418989131512359209⟩ ⟨3318257056437903800,12157665459056928801⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g19_3 n) :=
    cheap (x:=buyer19 n) low (g19_3_ticket n)
      (by unfold buyer19 g19_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g19_3 ⟨7257028182429695606668,26588814358957503287787⟩ ⟨29864313507941134184,109418989131512359209⟩
    68 68 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g19_4 n) :=
    cheap (x:=buyer19 n) low (g19_4_ticket n)
      (by unfold buyer19 g19_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g19_4 ⟨587819282776805344140071,2153693963075557766310747⟩ ⟨7257028182429695606668,26588814358957503287787⟩
    53 53 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g19_5 n) :=
    cheap (x:=buyer19 n) low (g19_5_ticket n)
      (by unfold buyer19 g19_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g19_5 ⟨9954771169313711395,36472996377170786403⟩ ⟨587819282776805344140071,2153693963075557766310747⟩
    61 61 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g19_6 n) :=
    cheap (x:=buyer19 n) low (g19_6_ticket n)
      (by unfold buyer19 g19_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g19_6 ⟨195939760925601781376600,717897987691852588770249⟩ ⟨9954771169313711395,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g19_7 n) :=
    cheap (x:=buyer19 n) low (g19_7_ticket n)
      (by unfold buyer19 g19_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g19_7 ⟨2419009394143231869578,8862938119652501095929⟩ ⟨195939760925601781376600,717897987691852588770249⟩
    91 91 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b19 ⟨2419009394143231869578,8862938119652501095929⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b19) ⟨268778821571470207732,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b19 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer20 (n : ℕ) : ℕ := 13128547422271830418+37396835774521933824*n
private def b20 : Form := ⟨13128547422271830418,37396835774521933824⟩
private def g20_0 : Form := ⟨3712703329885933417978699570,10575683069988776020329627648⟩
private theorem g20_0_ticket (n : ℕ) : Ticket (value g20_0 n) := by
  let r := Row314JointInterior.b124416_33970[3]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_0) (r:=r) .b124416_33970Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_1 : Form := ⟨3911325318727567716067665202,11141460353568422474092118016⟩
private theorem g20_1_ticket (n : ℕ) : Ticket (value g20_1 n) := by
  let r := Row314JointInterior.b41472_28338[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_1) (r:=r) .b41472_28338Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_2 : Form := ⟨41298839225568320614674994,117640273407315333844303872⟩
private theorem g20_2_ticket (n : ℕ) : Ticket (value g20_2 n) := by
  let r := Row314JointInterior.b13824_4274[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_2) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_3 : Form := ⟨8157795402581396664627250,23237584870580806685294592⟩
private theorem g20_3_ticket (n : ℕ) : Ticket (value g20_3 n) := by
  let r := Row314JointInterior.b13824_4274[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_3) (r:=r) .b13824_4274Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_4 : Form := ⟨977831329681891928393911090,2785365088392105618523029504⟩
private theorem g20_4_ticket (n : ℕ) : Ticket (value g20_4 n) := by
  let r := Row314JointInterior.b41472_17586[8]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_4) (r:=r) .b41472_17586Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_5 : Form := ⟨7425406659771866834277274162,21151366139977552040659255296⟩
private theorem g20_5_ticket (n : ℕ) : Ticket (value g20_5 n) := by
  let r := Row314JointInterior.b41472_23140[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_5) (r:=r) .b41472_23140Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_6 : Form := ⟨3524167613915163360855576370,10038636664090908488047263744⟩
private theorem g20_6_ticket (n : ℕ) : Ticket (value g20_6 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_6) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g20_7 : Form := ⟨7822650637455135430473978418,22282920707136844948184236032⟩
private theorem g20_7_ticket (n : ℕ) : Ticket (value g20_7 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g20_7) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:89:8. -/
theorem pay20 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer20 n)) : Q P (buyer20 n) := by
  apply transfer inv low (by constructor <;> unfold buyer20 <;> omega) (by unfold buyer20; omega)
  intro budget
  have paid0 : Q P (value g20_0 n) :=
    cheap (x:=buyer20 n) low (g20_0_ticket n)
      (by unfold buyer20 g20_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g20_0 ⟨12804224011280179085,36472996377170786403⟩ ⟨115238016101521611767,328256967394537077627⟩
    82 82 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g20_1 n) :=
    cheap (x:=buyer20 n) low (g20_1_ticket n)
      (by unfold buyer20 g20_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g20_1 ⟨4268074670426726362,12157665459056928801⟩ ⟨12804224011280179085,36472996377170786403⟩
    90 90 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g20_2 n) :=
    cheap (x:=buyer20 n) low (g20_2_ticket n)
      (by unfold buyer20 g20_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g20_2 ⟨3111426434741083515434,8862938119652501095929⟩ ⟨4268074670426726362,12157665459056928801⟩
    66 66 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g20_3 n) :=
    cheap (x:=buyer20 n) low (g20_3_ticket n)
      (by unfold buyer20 g20_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g20_3 ⟨474230518936302929,1350851717672992089⟩ ⟨3111426434741083515434,8862938119652501095929⟩
    70 70 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g20_4 n) :=
    cheap (x:=buyer20 n) low (g20_4_ticket n)
      (by unfold buyer20 g20_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g20_4 ⟨474230518936302929,1350851717672992089⟩ ⟨12804224011280179082,36472996377170786403⟩
    88 88 0 0 n (by decide +kernel) paid4
  have paid5 : Q P (value g20_5 n) :=
    cheap (x:=buyer20 n) low (g20_5_ticket n)
      (by unfold buyer20 g20_5 value; norm_num <;> omega) budget
  have edge5 := Row314DyadicAnchor.align inv g20_5 ⟨115238016101521611742,328256967394537077627⟩ ⟨12804224011280179082,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid5
  have paid6 : Q P (value g20_6 n) :=
    cheap (x:=buyer20 n) low (g20_6_ticket n)
      (by unfold buyer20 g20_6 value; norm_num <;> omega) budget
  have edge6 := Row314DyadicAnchor.align inv g20_6 ⟨84008513738009254958092,239299329230617529590083⟩ ⟨115238016101521611742,328256967394537077627⟩
    74 74 0 0 n (by decide +kernel) paid6
  have paid7 : Q P (value g20_7 n) :=
    cheap (x:=buyer20 n) low (g20_7_ticket n)
      (by unfold buyer20 g20_7 value; norm_num <;> omega) budget
  have edge7 := Row314DyadicAnchor.align inv g20_7 ⟨9334279304223250553086,26588814358957503287787⟩ ⟨84008513738009254958092,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid7
  have lo := Row314DyadicAnchor.contact inv b20 ⟨9334279304223250553086,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b20) ⟨115238016101521611767,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b20 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm.trans (edge3.symm.trans (edge4.trans (edge5.symm.trans (edge6.symm.trans (edge7.symm)))))))).symm.trans hi.symm)


abbrev buyer21 (n : ℕ) : ℕ := 17218826335110166930+37396835774521933824*n
private def b21 : Form := ⟨17218826335110166930,37396835774521933824⟩
private def g21_0 : Form := ⟨16907703700229013174522418,36721121770794361181700096⟩
private theorem g21_0_ticket (n : ℕ) : Ticket (value g21_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_1 : Form := ⟨4622143499050106476735745842,10038636664090908488047263744⟩
private theorem g21_1_ticket (n : ℕ) : Ticket (value g21_1 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_1) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g21_2 : Form := ⟨10259845089798227846681629234,22282920707136844948184236032⟩
private theorem g21_2_ticket (n : ℕ) : Ticket (value g21_2 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g21_2) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:117:8. -/
theorem pay21 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer21 n)) : Q P (buyer21 n) := by
  apply transfer inv low (by constructor <;> unfold buyer21 <;> omega) (by unfold buyer21; omega)
  intro budget
  have paid0 : Q P (value g21_0 n) :=
    cheap (x:=buyer21 n) low (g21_0_ticket n)
      (by unfold buyer21 g21_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g21_0 ⟨16793457990033233846,36472996377170786403⟩ ⟨16793457990033233848,36472996377170786403⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g21_1 n) :=
    cheap (x:=buyer21 n) low (g21_1_ticket n)
      (by unfold buyer21 g21_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g21_1 ⟨110181877872608047257008,239299329230617529590083⟩ ⟨16793457990033233846,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g21_2 n) :=
    cheap (x:=buyer21 n) low (g21_2_ticket n)
      (by unfold buyer21 g21_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g21_2 ⟨12242430874734227475191,26588814358957503287787⟩ ⟨110181877872608047257008,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid2
  have lo := Row314DyadicAnchor.contact inv b21 ⟨12242430874734227475191,26588814358957503287787⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b21) ⟨16793457990033233848,36472996377170786403⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b21 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.symm.trans (edge2.symm))).symm.trans hi.symm)


abbrev buyer22 (n : ℕ) : ℕ := 19263965791529335186+37396835774521933824*n
private def b22 : Form := ⟨19263965791529335186,37396835774521933824⟩
private def g22_0 : Form := ⟨18915890047069329801646642,36721121770794361181700096⟩
private theorem g22_0_ticket (n : ℕ) : Ticket (value g22_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_1 : Form := ⟨4842467852049748429272909874,9400607173323356462515224576⟩
private theorem g22_1_ticket (n : ℕ) : Ticket (value g22_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_2 : Form := ⟨1292782860404394508719825202,2509659166022727122011815936⟩
private theorem g22_2_ticket (n : ℕ) : Ticket (value g22_2 n) := by
  let r := Row314JointInterior.b41472_40420[6]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_2) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_3 : Form := ⟨1021458062541743809358874418,1982940575622895503811805184⟩
private theorem g22_3_ticket (n : ℕ) : Ticket (value g22_3 n) := by
  let r := Row314JointInterior.b41472_40420[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_3) (r:=r) .b41472_40420Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g22_4 : Form := ⟨269025991780541579430086962,522255954073519803473068032⟩
private theorem g22_4_ticket (n : ℕ) : Ticket (value g22_4 n) := by
  let r := Row314JointInterior.b41472_10468[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g22_4) (r:=r) .b41472_10468Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:131:8. -/
theorem pay22 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer22 n)) : Q P (buyer22 n) := by
  apply transfer inv low (by constructor <;> unfold buyer22 <;> omega) (by unfold buyer22; omega)
  intro budget
  have paid0 : Q P (value g22_0 n) :=
    cheap (x:=buyer22 n) low (g22_0_ticket n)
      (by unfold buyer22 g22_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g22_0 ⟨18788074979409761228,36472996377170786403⟩ ⟨169092674814687851065,328256967394537077627⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g22_1 n) :=
    cheap (x:=buyer22 n) low (g22_1_ticket n)
      (by unfold buyer22 g22_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g22_1 ⟨18788074979409761228,36472996377170786403⟩ ⟨6262691659803253745,12157665459056928801⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g22_2 n) :=
    cheap (x:=buyer22 n) low (g22_2_ticket n)
      (by unfold buyer22 g22_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g22_2 ⟨4565502219996571978198,8862938119652501095929⟩ ⟨6262691659803253745,12157665459056928801⟩
    72 72 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g22_3 n) :=
    cheap (x:=buyer22 n) low (g22_3_ticket n)
      (by unfold buyer22 g22_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g22_3 ⟨169092674814687851051,328256967394537077627⟩ ⟨4565502219996571978198,8862938119652501095929⟩
    78 78 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g22_4 n) :=
    cheap (x:=buyer22 n) low (g22_4_ticket n)
      (by unfold buyer22 g22_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g22_4 ⟨41089519979969147808713,79766443076872509863361⟩ ⟨169092674814687851051,328256967394537077627⟩
    84 84 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b22 ⟨41089519979969147808713,79766443076872509863361⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b22) ⟨169092674814687851065,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b22 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


abbrev buyer23 (n : ℕ) : ℕ := 24230733042833029522+37396835774521933824*n
private def b23 : Form := ⟨24230733042833029522,37396835774521933824⟩
private def g23_0 : Form := ⟨23792914032252955896091186,36721121770794361181700096⟩
private theorem g23_0_ticket (n : ℕ) : Ticket (value g23_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_1 : Form := ⟨6090985992256756709450713138,9400607173323356462515224576⟩
private theorem g23_1_ticket (n : ℕ) : Ticket (value g23_1 n) := by
  let r := Row314JointInterior.b41472_22194[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_1) (r:=r) .b41472_22194Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_2 : Form := ⟨1522746498064189177365516082,2350151793330839115628806144⟩
private theorem g23_2_ticket (n : ℕ) : Ticket (value g23_2 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_2) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_3 : Form := ⟨6504387873567151818244607794,10038636664090908488047263744⟩
private theorem g23_3_ticket (n : ℕ) : Ticket (value g23_3 n) := by
  let r := Row314JointInterior.b41472_37042[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_3) (r:=r) .b41472_37042Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g23_4 : Form := ⟨14437892722386386274466173490,22282920707136844948184236032⟩
private theorem g23_4_ticket (n : ℕ) : Ticket (value g23_4 n) := by
  let r := Row314JointInterior.b41472_12772[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g23_4) (r:=r) .b41472_12772Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 26-exact:165:8. -/
theorem pay23 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer23 n)) : Q P (buyer23 n) := by
  apply transfer inv low (by constructor <;> unfold buyer23 <;> omega) (by unfold buyer23; omega)
  intro budget
  have paid0 : Q P (value g23_0 n) :=
    cheap (x:=buyer23 n) low (g23_0_ticket n)
      (by unfold buyer23 g23_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g23_0 ⟨7877381603584252099,12157665459056928801⟩ ⟨638067909890324420063,984770902183611232881⟩
    77 77 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g23_1 n) :=
    cheap (x:=buyer23 n) low (g23_1_ticket n)
      (by unfold buyer23 g23_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g23_1 ⟨7877381603584252099,12157665459056928801⟩ ⟨23632144810752756302,36472996377170786403⟩
    85 85 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g23_2 n) :=
    cheap (x:=buyer23 n) low (g23_2_ticket n)
      (by unfold buyer23 g23_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g23_2 ⟨23632144810752756296,36472996377170786403⟩ ⟨23632144810752756302,36472996377170786403⟩
    83 83 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g23_3 n) :=
    cheap (x:=buyer23 n) low (g23_3_ticket n)
      (by unfold buyer23 g23_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g23_3 ⟨155050502103348834055148,239299329230617529590083⟩ ⟨23632144810752756296,36472996377170786403⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g23_4 n) :=
    cheap (x:=buyer23 n) low (g23_4_ticket n)
      (by unfold buyer23 g23_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g23_4 ⟨212689303296774806687,328256967394537077627⟩ ⟨155050502103348834055148,239299329230617529590083⟩
    91 91 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b23 ⟨212689303296774806687,328256967394537077627⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b23) ⟨638067909890324420063,984770902183611232881⟩
    46 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b23 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.symm.trans (edge3.symm.trans (edge4.symm))))).symm.trans hi.symm)


end CollatzConjecture.Row314RunFiveExact26Paths2
