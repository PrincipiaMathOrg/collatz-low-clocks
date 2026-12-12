-- Middle-rank port of the three-Floor-gate H1 payment (part lean-cd1e79bec60a).
-- Rank-independent arithmetic: Row314AssignedThreeFloor (kelvinleung). Independent adapter
-- (caller Shield witness, fees, exclusions): kelvinleung, note n-eed38f96c5. Middle port added here.

import Collatz.Community.Ledger.Row314AssignedThreeFloor
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314ThreeFloorAtMiddle
open ThreeHeightSixGateCertificates (Form Gate Avoids value)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314AssignedThreeFloor (caller first second third index)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors weight)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private avoids_at mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

private def callerSource (z : ℕ) : ℕ := 5805969723717807538+(2^556*3^8)*z
private def callerGate : Gate := ⟨⟨48668050,26873856⟩,12,false⟩

private theorem book_mem : callerGate ∈ Row314FootRank.b729_591 :=
  List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩

private theorem caller_phase (z : ℕ) : value caller z%576=82 :=
  mod_val caller z _ _ (by decide) (by decide +kernel)

private theorem caller_source_cheap (z : ℕ) : CheapSix (callerSource z) := by
  apply Or.inl
  let g : Row314FootOne.Ticket := ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩
  have mem : g ∈ Row314IndependentOwnOne.replace243_119 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have phase : callerSource z%4608=946 :=
    mod_val ⟨5805969723717807538,2^556*3^8⟩ z _ _ (by decide) (by decide +kernel)
  refine ⟨phase,_,.breplace243_119,g,mem,4374916904565+(2^542*3^4)*z,?_⟩
  change 5805969723717807538+(2^556*3^8)*z=1977778+1327104*(4374916904565+(2^542*3^4)*z)
  norm_num
  omega

private theorem caller_old_shield (z : ℕ) : Row314RebookedFootprints.Shield (value caller z) := by
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  have different : Row314RebookCompSix.seeds Row314FootRank.b729_591 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  exact ⟨caller_phase z,_,.of729_591,different,callerGate,book_mem,
    mod_val caller z _ _ (by decide) (by decide +kernel)⟩

theorem caller_shield (z : ℕ) : Shield (value caller z) := by
  apply Row314CarrySixShield.Shield.seed (caller_old_shield z)
  refine Or.inr ⟨callerSource z,caller_source_cheap z,⟨6083506,3359232⟩,_,.b729_591,
    callerGate,book_mem,1728362233901+2^547*z,?_⟩
  constructor
  · change 5805969723717807538+(2^556*3^8)*z = 6083506+3359232*(1728362233901+2^547*z)
    norm_num
    omega
  · change 46447757789742460306+(2^559*3^8)*z = 48668050+26873856*(1728362233901+2^547*z)
    norm_num
    omega

theorem caller_weight (L z : ℕ) : weight L (value caller z)=2^30*value caller z := by
  have live := (Row314AssignedThreeFloor.forms_live z).1
  have row := caller_phase z
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
    (Row314TariffBottom.ceiling Row314FootRank.high) (value caller z) = _
  rw [ThreeRow314Price.at_open314 live (by omega : value caller z%288=82),
    Row314TwoFamilyPrice.off_six grade (by omega : value caller z%4608≠946),
    Row314FlexiblePrice.at_low grade row (caller_shield z)]
  rfl

private theorem first_donor (z : ℕ) : LowDonors (value first z) := by
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [Row314AssignedThreeFloor.first_gate]
  exact Row314DirectSupport.Donors.gate6 _

private theorem first_phase (z : ℕ) : value first z%2304=2098 :=
  mod_val first z _ _ (by decide) (by decide +kernel)

private theorem first_low (z : ℕ) : ¬Row314OwnThreeFourFive.Raised (value first z) := by
  have a : value first z%4608=4402 := mod_val first z _ _ (by decide) (by decide +kernel)
  have b : value first z%9216=9010 := mod_val first z _ _ (by decide) (by decide +kernel)
  have c : value first z%9437184=6607666 := mod_val first z _ _ (by decide) (by decide +kernel)
  have d := first_phase z
  rintro (x|x|x|x) <;> omega

private theorem second_donor (z : ℕ) : LowDonors (value second z) := by
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [Row314AssignedThreeFloor.second_gate]
  exact Row314DirectSupport.Donors.gate3 _

private theorem second_phase (z : ℕ) : value second z%2304=2098 :=
  mod_val second z _ _ (by decide) (by decide +kernel)

private theorem second_low (z : ℕ) : ¬Row314OwnThreeFourFive.Raised (value second z) := by
  have a : value second z%4608=4402 := mod_val second z _ _ (by decide) (by decide +kernel)
  have b : value second z%9216=9010 := mod_val second z _ _ (by decide) (by decide +kernel)
  have c : value second z%9437184=8266546 := mod_val second z _ _ (by decide) (by decide +kernel)
  have d := second_phase z
  rintro (x|x|x|x) <;> omega

private theorem third_donor (z : ℕ) : LowDonors (value third z) := by
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [Row314AssignedThreeFloor.third_gate]
  exact Row314DirectSupport.Donors.gate1 _

private theorem third_phase (z : ℕ) : value third z%2304=2098 :=
  mod_val third z _ _ (by decide) (by decide +kernel)

private theorem third_low (z : ℕ) : ¬Row314OwnThreeFourFive.Raised (value third z) := by
  have a : value third z%4608=4402 := mod_val third z _ _ (by decide) (by decide +kernel)
  have b : value third z%9216=9010 := mod_val third z _ _ (by decide) (by decide +kernel)
  have c : value third z%9437184=6607666 := mod_val third z _ _ (by decide) (by decide +kernel)
  have d := third_phase z
  rintro (x|x|x|x) <;> omega

private theorem floor_weight {L b : ℕ} (live : Live b) (five : b%2304=2098)
    (low : ¬Row314OwnThreeFourFive.Raised b) (donor : LowDonors b) : weight L b=b := by
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
    (Row314TariffBottom.ceiling Row314FootRank.high) b = _
  rw [ThreeRow314Price.at_open314 live (by omega : b%288=82),
    Row314TwoFamilyPrice.off_six grade (by omega : b%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : b%576≠82),
    Row314StratifiedPrice.of_A grade five low donor, Nat.one_mul]

theorem family_paid {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Row314TariffBottom.Goal (weight L) P (index z) := by
  intro below
  change TriplingAgreementBelowWith (weight L) P (82+288*index z) at below
  change Q P (82+288*index z)
  rw [← Row314AssignedThreeFloor.caller_index] at below ⊢
  have f := Row314AssignedThreeFloor.forms_live z
  have lower : value caller z≤weight L (value caller z) := by
    rw [caller_weight]
    exact Nat.le_mul_of_pos_left _ (by decide)
  exact Row314AssignedThreeFloor.three_helpers inv z lower
    (floor_weight f.2.1 (first_phase z) (first_low z) (first_donor z)).le
    (floor_weight f.2.2.1 (second_phase z) (second_low z) (second_donor z)).le
    (floor_weight f.2.2.2 (third_phase z) (third_low z) (third_donor z)).le below

private def cheapCells : List (ℕ × ℕ) := [
  (246,486), (26,1458), (96,1458), (134,1458), (152,1458), (174,1458),
  (180,1458), (228,1458), (262,1458), (340,1458), (370,1458), (424,1458),
  (436,1458), (440,1458), (444,1458), (512,1458), (518,1458), (714,1458),
  (826,1458), (1096,1458), (1200,1458), (1306,1458), (1312,1458),
]

private def spliceCells : List (ℕ × ℕ) := [
  (220,1458), (7338,13122), (12122,39366), (19090,39366), (22678,39366), (38766,39366),
  (3814,118098), (22080,118098), (26566,118098), (34684,118098), (56766,118098), (61992,118098),
  (69116,118098), (70858,118098), (79724,118098), (98630,118098), (99766,118098), (100326,118098),
  (2640,354294), (53022,354294), (62598,354294), (63450,354294), (72316,354294), (72736,354294),
  (81182,354294), (90900,354294), (154240,354294), (180422,354294), (181690,354294), (181900,354294),
  (190130,354294), (190970,354294), (237432,354294), (250748,354294), (279772,354294), (285418,354294),
  (322308,354294), (25542,1062882), (79630,1062882), (116332,1062882), (120014,1062882), (140502,1062882),
  (213624,1062882), (265260,1062882), (278128,1062882), (304414,1062882), (388702,1062882), (468608,1062882),
  (486048,1062882), (494796,1062882), (517030,1062882), (575882,1062882), (576784,1062882), (602688,1062882),
  (695602,1062882), (745846,1062882), (751862,1062882), (844772,1062882), (939648,1062882), (939944,1062882),
  (973780,1062882), (1017588,1062882), (117514,3188646), (139408,3188646), (251234,3188646), (273454,3188646),
  (360934,3188646), (381436,3188646), (432930,3188646), (459406,3188646), (480674,3188646), (503146,3188646),
  (507108,3188646), (613654,3188646), (629506,3188646), (811456,3188646), (1083884,3188646), (1234386,3188646),
  (1259848,3188646), (1874338,3188646), (2051996,3188646), (2173116,3188646), (2206714,3188646), (2322730,3188646),
  (2363876,3188646), (2369154,3188646), (2376998,3188646), (2458944,3188646), (2538836,3188646), (2549734,3188646),
  (2822104,3188646), (2943000,3188646), (3033790,3188646), (3044276,3188646), (3185264,3188646), (114622,9565938),
  (250236,9565938), (335930,9565938), (490644,9565938), (581434,9565938), (853804,9565938), (1216964,9565938),
  (1889218,9565938), (1942974,9565938), (2125668,9565938), (2314602,9565938), (2395466,9565938), (2405392,9565938),
  (2409372,9565938), (2500162,9565938), (2677762,9565938), (2772532,9565938), (3040922,9565938), (3135692,9565938),
  (3438882,9565938), (3524576,9565938), (3679290,9565938), (3770080,9565938), (4042450,9565938), (4405610,9565938),
  (4540746,9565938), (4850206,9565938), (4894478,9565938), (5072218,9565938), (5532550,9565938), (6047434,9565938),
  (6101634,9565938), (6232854,9565938), (6321724,9565938), (6611934,9565938), (7064766,9565938), (7106882,9565938),
  (7155556,9565938), (7172492,9565938), (7225288,9565938), (7362032,9565938), (7427926,9565938), (7791086,9565938),
  (8502960,9565938), (8721196,9565938), (9397020,9565938), (3354156,28697814), (3733842,28697814), (6164396,28697814),
  (6472818,28697814), (9251600,28697814), (10152952,28697814), (13228892,28697814), (13646414,28697814), (15488924,28697814),
  (16765076,28697814), (19957008,28697814), (21305590,28697814), (22576822,28697814), (22849192,28697814), (23730058,28697814),
  (24837838,28697814), (25496182,28697814), (25695484,28697814), (25967854,28697814), (26061190,28697814), (1329230,86093442),
  (6548796,86093442), (6710472,86093442), (10259638,86093442), (11831110,86093442), (13315046,86093442), (15964232,86093442),
  (26205508,86093442), (32692174,86093442), (45700544,86093442), (48432600,86093442), (54630952,86093442), (56781714,86093442),
  (62080086,86093442), (67927636,86093442),
]

private def part0Cells : List (ℕ × ℕ) := [
  (1202,4608), (2738,4608), (178,13824), (10930,13824), (12466,13824), (11442,13824),
  (12978,13824), (4274,13824), (8882,13824), (18610,41472), (9394,41472), (23218,41472),
  (37042,41472), (1714,41472), (15538,41472), (17074,41472), (7858,41472), (21682,41472),
  (35506,41472), (28338,41472), (16050,41472), (29874,41472), (6834,41472), (3762,41472),
  (17586,41472), (22194,41472), (13490,41472), (41138,41472), (46258,124416), (73906,124416),
  (115378,124416), (6322,124416), (89266,124416), (20146,124416), (103090,124416),
]

private def part1Cells : List (ℕ × ℕ) := [
  (33970,124416), (44722,124416), (86194,124416), (113842,124416), (42162,124416), (60594,124416),
  (32946,124416), (9906,124416), (51378,124416), (23730,124416), (65202,124416), (106674,124416),
  (37554,124416), (79026,124416), (20658,124416), (103602,124416), (75954,124416), (31410,124416),
  (114354,124416), (8370,124416), (49842,124416), (77490,124416), (27314,124416), (100,41472),
  (9316,41472), (23140,41472), (2404,41472), (30052,41472), (34660,41472), (19684,41472),
  (33508,41472), (10468,41472), (31204,41472), (12772,41472), (26596,41472),
]

private def part2Cells : List (ℕ × ℕ) := [
  (40420,41472),
]

private def avoidsCell (cell : ℕ × ℕ) : Bool :=
  decide (cell.1<cell.2 ∧ Avoids 161276936769939098 (2^554*3^6) cell.2 cell.1)

private theorem excludesMod {cells : List (ℕ × ℕ)} (ok : cells.all avoidsCell=true)
    {z : ℕ} (hit : cells.any (fun cell => decide (index z%cell.2=cell.1))=true) : False := by
  obtain ⟨cell,mem,eq⟩ := List.any_eq_true.mp hit
  have cap : cell.1<cell.2 ∧ Avoids 161276936769939098 (2^554*3^6) cell.2 cell.1 :=
    of_decide_eq_true (List.all_eq_true.mp ok cell mem)
  exact avoids_at cap.2 z (of_decide_eq_true eq)

private theorem excludesAffine {cells : List (ℕ × ℕ)} (ok : cells.all avoidsCell=true)
    {z t : ℕ} (hit : cells.any (fun cell => decide (index z=cell.1+cell.2*t))=true) : False := by
  obtain ⟨cell,mem,eq⟩ := List.any_eq_true.mp hit
  have cap : cell.1<cell.2 ∧ Avoids 161276936769939098 (2^554*3^6) cell.2 cell.1 :=
    of_decide_eq_true (List.all_eq_true.mp ok cell mem)
  have equality : index z=cell.1+cell.2*t := of_decide_eq_true eq
  apply avoids_at cap.2 z
  change index z%cell.2=cell.1
  rw [equality,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cap.1]

theorem not_checked {X : ℕ → Prop} (z : ℕ) : ¬ Row314GradedCriterion.Checked X (index z) := by
  rintro (cheap|splice|inside|⟨v,phase,_⟩)
  · obtain ⟨t,hit⟩ := cheap
    apply excludesAffine (cells:=cheapCells) (by decide +kernel) (z:=z) (t:=t)
    simpa only [cheapCells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
      Bool.false_eq_true,or_false] using hit
  · obtain ⟨t,hit⟩ := splice
    apply excludesAffine (cells:=spliceCells) (by decide +kernel) (z:=z) (t:=t)
    simpa only [spliceCells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
      Bool.false_eq_true,or_false] using hit
  · rcases inside with p0|p1|p2
    · unfold Row314JointInterior.Part0 at p0
      apply excludesMod (cells:=part0Cells) (by decide +kernel) (z:=z)
      simpa only [part0Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
        Bool.false_eq_true,or_false] using p0
    · unfold Row314JointInterior.Part1 at p1
      apply excludesMod (cells:=part1Cells) (by decide +kernel) (z:=z)
      simpa only [part1Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
        Bool.false_eq_true,or_false] using p1
    · unfold Row314JointInterior.Part2 at p2
      apply excludesMod (cells:=part2Cells) (by decide +kernel) (z:=z)
      simpa only [part2Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
        Bool.false_eq_true,or_false] using p2
  · dsimp only [index] at phase
    norm_num at phase
    omega


private def indexForm : Form := ⟨161276936769939098,2^554*3^6⟩

private theorem index_mask (z : ℕ) : index z%32768=9882 :=
  mod_val indexForm z _ _ (by decide) (by decide +kernel)

private theorem six_mask (z : ℕ) : index z%663552=386714 :=
  mod_val indexForm z _ _ (by decide) (by decide +kernel)

private theorem no_six (z : ℕ) : ¬Row314CompSixCuts.Six (index z) := by
  have mask := six_mask z
  rintro ⟨t,h|h|h|h|h|h⟩ <;> omega

theorem independent_explicit_location (z : ℕ) : Row314TwoFamilyIndependentFootprints.Explicit (index z) := by
  have even : index z%2=0 := mod_val indexForm z _ _ (by decide) (by decide +kernel)
  refine ⟨Or.inl ⟨even,?_⟩,?_,no_six z,not_checked z⟩
  · change Shield (82+288*index z)
    rw [←Row314AssignedThreeFloor.caller_index]
    exact caller_shield z
  · have m := index_mask z
    omega

/-! ## Port to the current MiddleFootprints rank

`Row314MiddleRaise.weight_eq`: off `Promoted` the Middle weight is the Independent weight.
The caller has residue 658 mod 2304 and every helper is `LowDonors`, hence `Floor`; none is Promoted. -/

private theorem caller_not_promoted (z : ℕ) : ¬Row314MiddleFootprints.Promoted (value caller z) := by
  intro pr
  have a : value caller z%2304=658 := mod_val caller z _ _ (by decide) (by decide +kernel)
  have b := pr.1
  omega

private theorem helper_not_promoted {b : ℕ} (donor : LowDonors b) : ¬Row314MiddleFootprints.Promoted b :=
  fun pr => pr.2.2.2.1 (Or.inl donor)

theorem middle_caller_weight (L z : ℕ) :
    Row314MiddleFootprints.weight L (value caller z)=2^30*value caller z :=
  (Row314MiddleRaise.weight_eq (caller_not_promoted z) L).trans (caller_weight L z)

private theorem middle_floor_weight {L b : ℕ} (live : Live b) (five : b%2304=2098)
    (low : ¬Row314OwnThreeFourFive.Raised b) (donor : LowDonors b) :
    Row314MiddleFootprints.weight L b=b :=
  (Row314MiddleRaise.weight_eq (helper_not_promoted donor) L).trans (floor_weight live five low donor)

/-- The selected guarded height-one progression is paid on the current common rank
`Row314MiddleFootprints.weight L` by three strictly cheaper Floor helpers. -/
theorem middle_family_paid {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Row314TariffBottom.Goal (Row314MiddleFootprints.weight L) P (index z) := by
  intro below
  change TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (82+288*index z) at below
  change Q P (82+288*index z)
  rw [← Row314AssignedThreeFloor.caller_index] at below ⊢
  have f := Row314AssignedThreeFloor.forms_live z
  have lower : value caller z≤Row314MiddleFootprints.weight L (value caller z) := by
    rw [middle_caller_weight]
    exact Nat.le_mul_of_pos_left _ (by decide)
  exact Row314AssignedThreeFloor.three_helpers inv z lower
    (middle_floor_weight f.2.1 (first_phase z) (first_low z) (first_donor z)).le
    (middle_floor_weight f.2.2.1 (second_phase z) (second_low z) (second_donor z)).le
    (middle_floor_weight f.2.2.2 (third_phase z) (third_low z) (third_donor z)).le below

/-- The progression really lies in the Middle obligation's guarded scope (so the cut is not vacuous). -/
theorem middle_explicit_location (z : ℕ) : Row314MiddleFootprints.Explicit (index z) := by
  have even : index z%2=0 := mod_val indexForm z _ _ (by decide) (by decide +kernel)
  refine ⟨Or.inl ⟨even,?_⟩,?_,no_six z,not_checked z⟩
  · change Shield (82+288*index z)
    rw [←Row314AssignedThreeFloor.caller_index]
    exact caller_shield z
  · have m := index_mask z
    omega

def Selected (h : ℕ) : Prop := ∃ z, h=index z

/-- `Row314MiddleFootprints.Remaining` with the selected progression removed. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Shield Row314MiddleFootprints.Kept h →
    h%32768≠20871 → ¬ Row314CompSixCuts.Six h →
    ¬ Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h →
    ¬ Row314TwoFamilyIndependentFootprints.Checked h →
    ¬ Selected h → Row314TariffBottom.Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h scope special six paid checked _ below
    exact old h scope special six paid checked below
  · intro next h scope special six paid checked below
    by_cases cut : Selected h
    · obtain ⟨z,rfl⟩ := cut
      exact middle_family_paid inv z below
    · exact next h scope special six paid checked cut below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff invariant L)

#print axioms caller_shield
#print axioms caller_weight
#print axioms family_paid
#print axioms independent_explicit_location
#print axioms middle_family_paid
#print axioms middle_explicit_location
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314ThreeFloorAtMiddle
