-- Row314FreeMergerAtMiddle (part lean-d762d4f95526).
-- The H1 caller family B = 47980069502283154+115422332637413376t (h even) is paid at the current
-- common rank Row314MiddleFootprints.weight L by its single smaller H1 donor D (landed contacts
-- Row314AssignedFreeMerger.crossed_first / one_donor). B and D are both in the CarrySix Shield for every t,
-- so both carry the low fee 2^30; neither is Promoted (658 mod 2304), so Middle weight = Independent weight.
-- Task statement and helper data: kelvinleung (part thread). Checked-cell lists: kelvinleung, note n-eed38f96c5.
import Collatz.Community.Ledger.Row314ThreeFloorAtMiddle

namespace CollatzConjecture.Row314FreeMergerAtMiddle
open ThreeHeightSixGateCertificates (Form Gate Avoids value)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314AssignedFreeMerger (caller first)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private avoids_at mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

/-- Height index of the caller: value caller t = 82+288*hidx t. -/
def hidx (t : ℕ) : ℕ := 166597463549594+400771988324352*t

theorem caller_hidx (t : ℕ) : value caller t=82+288*hidx t := by
  change 47980069502283154+115422332637413376*t=_
  unfold hidx
  omega

/-! ### Shield membership of the caller B (gate 4 of b729_591, source ticket replace243_119[0]) -/

private def callerSource (t : ℕ) : ℕ := 5997508687785394+(2^41*3^8)*t
private def callerGate : Gate := ⟨⟨48668050,26873856⟩,12,false⟩

private theorem caller_mem : callerGate ∈ Row314FootRank.b729_591 :=
  List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩

private theorem caller_phase (t : ℕ) : value caller t%576=82 :=
  mod_val caller t _ _ (by decide) (by decide +kernel)

private theorem caller_source_cheap (t : ℕ) : CheapSix (callerSource t) := by
  apply Or.inl
  let g : Row314FootOne.Ticket := ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩
  have mem : g ∈ Row314IndependentOwnOne.replace243_119 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have phase : callerSource t%4608=946 :=
    mod_val ⟨5997508687785394,2^41*3^8⟩ t _ _ (by decide) (by decide +kernel)
  refine ⟨phase,_,.breplace243_119,g,mem,4519245429+(2^27*3^4)*t,?_⟩
  change 5997508687785394+(2^41*3^8)*t=1977778+1327104*(4519245429+(2^27*3^4)*t)
  norm_num
  omega

private theorem caller_old_shield (t : ℕ) : Row314RebookedFootprints.Shield (value caller t) := by
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  have different : Row314RebookCompSix.seeds Row314FootRank.b729_591 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  exact ⟨caller_phase t,_,.of729_591,different,callerGate,caller_mem,
    mod_val caller t _ _ (by decide) (by decide +kernel)⟩

theorem caller_shield (t : ℕ) : Shield (value caller t) := by
  apply Row314CarrySixShield.Shield.seed (caller_old_shield t)
  refine Or.inr ⟨callerSource t,caller_source_cheap t,⟨6083506,3359232⟩,_,.b729_591,
    callerGate,caller_mem,1785380909+2^32*t,?_⟩
  constructor
  · change 5997508687785394+(2^41*3^8)*t = 6083506+3359232*(1785380909+2^32*t)
    norm_num
    omega
  · change 47980069502283154+115422332637413376*t = 48668050+26873856*(1785380909+2^32*t)
    norm_num
    omega

/-! ### Shield membership of the donor D (gate 11 of b243_206, source ticket replace243_117[6]) -/

private def donorSource (t : ℕ) : ℕ := 9381688714162+(2^19*3^16)*t
private def donorGate : Gate := ⟨⟨139563154,75497472⟩,23,false⟩

private theorem donor_mem : donorGate ∈ Row314FootRank.b243_206 :=
  List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩

private theorem donor_phase (t : ℕ) : value first t%576=82 :=
  mod_val first t _ _ (by decide) (by decide +kernel)

private theorem donor_source_cheap (t : ℕ) : CheapSix (donorSource t) := by
  apply Or.inl
  let g : Row314FootOne.Ticket := ⟨⟨⟨188818354,127401984⟩,19,false⟩,0,1⟩
  have mem : g ∈ Row314IndependentOwnOne.replace243_117 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have phase : donorSource t%4608=946 :=
    mod_val ⟨9381688714162,2^19*3^16⟩ t _ _ (by decide) (by decide +kernel)
  refine ⟨phase,_,.breplace243_117,g,mem,73637+3^11*t,?_⟩
  change 9381688714162+(2^19*3^16)*t=188818354+127401984*(73637+3^11*t)
  norm_num
  omega

private theorem donor_old_shield (t : ℕ) : Row314RebookedFootprints.Shield (value first t) := by
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  have different : Row314RebookCompSix.seeds Row314FootRank.b243_206 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  exact ⟨donor_phase t,_,.of243_206,different,donorGate,donor_mem,
    mod_val first t _ _ (by decide) (by decide +kernel)⟩

theorem donor_shield (t : ℕ) : Shield (value first t) := by
  apply Row314CarrySixShield.Shield.seed (donor_old_shield t)
  refine Or.inr ⟨donorSource t,donor_source_cheap t,⟨2069938,1119744⟩,_,.b243_206,
    donorGate,donor_mem,8378421+(2^10*3^9)*t,?_⟩
  constructor
  · change 9381688714162+(2^19*3^16)*t = 2069938+1119744*(8378421+(2^10*3^9)*t)
    norm_num
    omega
  · change 632549744414866+1521681143169024*t = 139563154+75497472*(8378421+(2^10*3^9)*t)
    norm_num
    omega

/-! ### Prices at the actual common rank -/

private theorem live_one {b : ℕ} (row : b%576=82) : Live b := by
  have e : b=82+576*(b/576) := by omega
  rw [e]
  exact Original54HeightOneRank.live _

private theorem not_promoted {b : ℕ} (phase : b%2304=658) : ¬Row314MiddleFootprints.Promoted b := by
  intro pr
  have := pr.1
  omega

/-- A Shield parent of row 314 own height one that is 658 mod 2304 costs exactly 2^30*b
at `Row314MiddleFootprints.weight L`. -/
theorem middle_low {L b : ℕ} (row : b%576=82) (phase : b%2304=658) (hit : Shield b) :
    Row314MiddleFootprints.weight L b=2^30*b := by
  refine (Row314MiddleRaise.weight_eq (not_promoted phase) L).trans ?_
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
    (Row314TariffBottom.ceiling Row314FootRank.high) b = _
  rw [ThreeRow314Price.at_open314 (live_one row) (by omega : b%288=82),
    Row314TwoFamilyPrice.off_six grade (by omega : b%4608≠946),
    Row314FlexiblePrice.at_low grade row hit]
  rfl

theorem caller_weight (L t : ℕ) : Row314MiddleFootprints.weight L (value caller t)=2^30*value caller t :=
  middle_low (caller_phase t) (mod_val caller t _ _ (by decide) (by decide +kernel)) (caller_shield t)

theorem donor_weight (L t : ℕ) : Row314MiddleFootprints.weight L (value first t)=2^30*value first t :=
  middle_low (donor_phase t) (mod_val first t _ _ (by decide) (by decide +kernel)) (donor_shield t)

/-- The whole caller family is bought at the common rank by the single strictly cheaper Shield donor D. -/
theorem middle_buy {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (value caller t)) :
    Q P (value caller t) := by
  apply Original54CrossedRank.buy inv _ below
  apply Row314AssignedFreeMerger.one_donor
  rw [caller_weight,donor_weight]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  change 632549744414866+1521681143169024*t<47980069502283154+115422332637413376*t
  omega

theorem family_paid {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Row314TariffBottom.Goal (Row314MiddleFootprints.weight L) P (hidx t) := by
  intro below
  change TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (82+288*hidx t) at below
  change Q P (82+288*hidx t)
  rw [← caller_hidx] at below ⊢
  exact middle_buy inv t below

/-! ### The family lies in the guarded height-one scope (the cut is not vacuous) -/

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
  decide (cell.1<cell.2 ∧ Avoids 166597463549594 400771988324352 cell.2 cell.1)

private theorem excludesMod {cells : List (ℕ × ℕ)} (ok : cells.all avoidsCell=true)
    {z : ℕ} (hit : cells.any (fun cell => decide (hidx z%cell.2=cell.1))=true) : False := by
  obtain ⟨cell,mem,eq⟩ := List.any_eq_true.mp hit
  have cap : cell.1<cell.2 ∧ Avoids 166597463549594 400771988324352 cell.2 cell.1 :=
    of_decide_eq_true (List.all_eq_true.mp ok cell mem)
  exact avoids_at cap.2 z (of_decide_eq_true eq)

private theorem excludesAffine {cells : List (ℕ × ℕ)} (ok : cells.all avoidsCell=true)
    {z t : ℕ} (hit : cells.any (fun cell => decide (hidx z=cell.1+cell.2*t))=true) : False := by
  obtain ⟨cell,mem,eq⟩ := List.any_eq_true.mp hit
  have cap : cell.1<cell.2 ∧ Avoids 166597463549594 400771988324352 cell.2 cell.1 :=
    of_decide_eq_true (List.all_eq_true.mp ok cell mem)
  have equality : hidx z=cell.1+cell.2*t := of_decide_eq_true eq
  apply avoids_at cap.2 z
  change hidx z%cell.2=cell.1
  rw [equality,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cap.1]

theorem not_checked {X : ℕ → Prop} (z : ℕ) : ¬ Row314GradedCriterion.Checked X (hidx z) := by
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
  · dsimp only [hidx] at phase
    norm_num at phase
    omega


private theorem no_six (t : ℕ) : ¬Row314CompSixCuts.Six (hidx t) := by
  have mask : hidx t%663552=386714 := by unfold hidx; omega
  rintro ⟨s,h|h|h|h|h|h⟩ <;> omega

theorem explicit_location (t : ℕ) : Row314MiddleFootprints.Explicit (hidx t) := by
  refine ⟨Or.inl ⟨by unfold hidx; omega,?_⟩,by unfold hidx; omega,no_six t,not_checked t⟩
  change Shield (82+288*hidx t)
  rw [← caller_hidx]
  exact caller_shield t

/-! ### Cut from the current remaining obligation -/

def Selected (h : ℕ) : Prop := ∃ t, h=hidx t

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
    · obtain ⟨t,rfl⟩ := cut
      exact family_paid inv t below
    · exact next h scope special six paid checked cut below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff invariant L)

#print axioms caller_shield
#print axioms donor_shield
#print axioms caller_weight
#print axioms donor_weight
#print axioms middle_buy
#print axioms family_paid
#print axioms explicit_location
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314FreeMergerAtMiddle
