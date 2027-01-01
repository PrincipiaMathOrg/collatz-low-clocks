import Collatz.Community.Ledger.Row314MiddleCrossed2533
import Collatz.Community.Ledger.Row314ShieldFloor

/-! The whole Middle-Kept cell-19 progression `Original54Crossed.B 19 (1730890 + 3^16 k)`, every `k`.

Four own-one helpers in the Middle `Shield` (fee `2^30`) pay the caller (fee `≥ 2^65` off `Floor`):
`X0` (crossed, `k ≡ 0 mod 3`), `Par` (parallel: `T^18 B = T^69 D`, `T^24 (9B-1) = T^75 (9D-1)`;
`k ≡ 1,2,4,5 mod 9`), `X7` (crossed, `k ≡ 7 mod 9`), `X8` (crossed, `k ≡ 8 mod 9`).
Each comparison holds for every `k`; only the `Shield` witness depends on the class.
Both at `Row314MiddleFootprints.weight L` and at `Row314ShieldFloor.joint L`. -/

namespace CollatzConjecture.Row314MiddleFull19
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The cell-19 caller on its Middle-Kept class. -/
def b (k : ℕ) : ℕ := 68512828022645994802 + 1703893329976655609856*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 19 (1730890 + 43046721*k) := by
  show _ = 15492202771762 + 39582418599936*(1730890 + 43046721*k)
  unfold b; ring

theorem five (k : ℕ) : b k % 2304 = 2098 := by unfold b; omega

theorem not_raised (k : ℕ) : ¬Row314OwnThreeFourFive.Raised (b k) := by
  rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 19 _ (by rw [← b_eq]; exact five k)

/-- The caller is never a 127-image caller `36658 + 82944 t`. -/
theorem off_pencil (k : ℕ) : b k % 82944 = 41266 := by unfold b; omega

/-- At the joint rank the class stays a live callback: `Kept` implies `Kept'`, since only
127-image callers leave `Kept`. -/
theorem kept_joint {k : ℕ} (hk : Row314MiddleFootprints.Kept (b k)) : Row314ShieldFloor.Kept' (b k) := by
  by_contra no
  obtain ⟨t, eq, _, _⟩ := Row314ShieldFloor.kept_removed_iff.mp ⟨hk, no⟩
  have h1 := off_pencil k
  rw [eq, Row314Floor127PromotionAudit.caller_chart] at h1
  omega

theorem live_b (k : ℕ) : ThreeRow224Price.Live (b k) := by
  have : b k = 2098 + 2304*(b k/2304) := by have := five k; omega
  rw [this]; exact Original54CrossedRank.h2live _

theorem live_one {d : ℕ} (one : d%576=82) : ThreeRow224Price.Live d := by
  have : d = 82 + 576*(d/576) := by omega
  rw [this]; exact Original54HeightOneRank.live _

/-- Old (pre-promotion) caller fee off `Floor`. -/
theorem old_fee {x : ℕ} (fv : x%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised x)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors x) : 2^65 ≤ Row314MiddleRaise.old x := by
  classical
  rw [Row314MiddleRaise.old, Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  by_cases keep : Row314StratifiedPrice.Keep LowDonors Donors x
  · simp only [Row314StratifiedPrice.price, if_pos (And.intro fv nr), if_neg (not_not_intro keep),
      if_neg nf]
    split_ifs <;> decide
  · rw [Row314StratifiedPrice.at_high grade fv nr keep]; decide

theorem joint_helper_fee {d : ℕ} (one : d%576=82) (hit : Shield d) :
    Row314ShieldFloor.price' Row314MiddleFootprints.Allowed d = 2^30 := by
  rw [Row314ShieldFloor.non_five (by omega), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade one hit]
  rfl

theorem joint_caller_fee {x : ℕ} (fv : x%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised x)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors x) :
    2^65 ≤ Row314ShieldFloor.price' Row314MiddleFootprints.Allowed x :=
  (old_fee fv nr nf).trans (Row314ShieldFloor.old_le _ x)

/-- Generic strict comparison at an open-314 weight from the two fees and the size test. -/
theorem wlt {L M : ℕ} {p : ℕ → ℕ} {x d : ℕ} (lx : ThreeRow224Price.Live x) (rx : x%288=82)
    (ld : ThreeRow224Price.Live d) (rd : d%288=82) (hd : p d = 2^30) (hx : 2^65 ≤ p x)
    (size : 1073741824 * d < 36893488147419103232 * x) :
    ThreeRow314Price.weight L p M d < ThreeRow314Price.weight L p M x := by
  rw [ThreeRow314Price.at_open314 ld rd, ThreeRow314Price.at_open314 lx rx, hd]
  have h30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have h65 : (2:ℕ)^65 = 36893488147419103232 := by norm_num
  rw [h65] at hx
  rw [h30]
  exact size.trans_le (Nat.mul_le_mul_right _ hx)

/-- Both weights: a Shield own-one helper with the size test is strictly cheaper than the caller. -/
theorem cheaper (L k : ℕ) {d : ℕ} (one : d%576=82) (sh : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k))
    (size : 1073741824 * d < 36893488147419103232 * b k) :
    Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L (b k) ∧
    Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (b k) := by
  have fv := five k
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sh)
      (Row314MiddleCrossed2533.caller_fee fv (not_raised k) nf) size
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (joint_helper_fee one sh) (joint_caller_fee fv (not_raised k) nf) size

/-- Crossed purchase (as `Original54CrossedRank.buy`), any weight. -/
theorem buyX {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {x d i j k l : ℕ}
    (dp : 0 < d) (dr : d % 9 = 1) (fee : W d < W x)
    (up : shortcutStep^[i] (9*x-1) = shortcutStep^[j] d)
    (low : shortcutStep^[k] x = shortcutStep^[l] (9*d-1))
    (below : TriplingAgreementBelowWith W P x) : Q P x :=
  Original54CrossedRank.buy inv ⟨d, i, j, k, l, dp, dr, fee, up, low⟩ below

/-- Parallel purchase: `T^i x = T^j d` and `T^k (9x-1) = T^l (9d-1)`. -/
theorem buyP {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {x d i j k l : ℕ}
    (dp : 0 < d) (dr : d % 9 = 1) (fee : W d < W x)
    (up : shortcutStep^[i] x = shortcutStep^[j] d)
    (low : shortcutStep^[k] (9*x-1) = shortcutStep^[l] (9*d-1))
    (below : TriplingAgreementBelowWith W P x) : Q P x := by
  have a := OriginalGate54Contacts.labels inv i x
  have e := OriginalGate54Contacts.labels inv k (9*x-1)
  rw [up] at a
  rw [low] at e
  exact (a.trans (OriginalGate54Contacts.labels inv _ _).symm).trans
    ((below d dp dr fee).trans ((OriginalGate54Contacts.labels inv _ _).trans e.symm))

namespace X0
def d (k : ℕ) : ℕ := 258044195354715766266533840530 + 6417481163655411345077059977216*k
private theorem pairs :
    pair 17 71 (9*68512828022645994802-1) 258044195354715766266533840530 (9*1703893329976655609856) 6417481163655411345077059977216 ∧
    pair 39 93 68512828022645994802 (9*258044195354715766266533840530-1) 1703893329976655609856 (9*6417481163655411345077059977216) := by decide +kernel
theorem contacts (k : ℕ) :
    shortcutStep^[17] (9*b k-1) = shortcutStep^[71] (d k) ∧
    shortcutStep^[39] (b k) = shortcutStep^[93] (9*d k-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*k)-1=(9*a-1)+(9*c)*k := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 68512828022645994802 1703893329976655609856 (by norm_num), e 258044195354715766266533840530 6417481163655411345077059977216 (by norm_num)]
  exact ⟨lift pairs.1 k, lift pairs.2 k⟩
theorem one (k : ℕ) : d k % 576 = 82 := by unfold d; omega
theorem size (k : ℕ) : 1073741824 * d k < 36893488147419103232 * b k := by unfold b d; omega

section r0
/-- The companion-six source of the Edge into `d (0 + 3*m)`. -/
def srcr0 (m : ℕ) : ℕ := 145149859887027618524925285298 + 10829499463668506644817538711552*m
private theorem gate_memr0 : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 := List.getElem_mem _
private theorem gate_formr0 : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by decide +kernel
private theorem ticket_memr0 : (Row314IndependentOwnOne.replace243_145[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_145 := List.getElem_mem _
private theorem ticket_formr0 : (Row314IndependentOwnOne.replace243_145[0]'(by decide)).gate.form = ⟨784356274,301989888⟩ := by decide +kernel
theorem src_cheapr0 (m : ℕ) : CheapSix (srcr0 m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcr0; omega, _, .breplace243_145, _, ticket_memr0, 480644768764666777598 + 35860470479291368341504*m, ?_⟩
  rw [ticket_formr0]; unfold srcr0 value; ring
theorem edger0 (m : ℕ) : Row314CarrySix.Edge (srcr0 m) (d (0 + 3*m)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_memr0, 129627718377618114966388 + 9671406556917033397649408*m, ?_, ?_⟩
  · unfold srcr0 value; ring
  · rw [gate_formr0]; unfold d value; ring
theorem legacyr0 (m : ℕ) : Row314RebookCompSix.LegacyH1 (d (0 + 3*m)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_217, by decide +kernel, _, gate_memr0, ?_⟩
  rw [gate_formr0]; unfold d; dsimp only; omega
theorem shieldr0 (m : ℕ) : Shield (d (0 + 3*m)) :=
  .seed (.seed (Or.inl (legacyr0 m))) (Or.inr ⟨srcr0 m, src_cheapr0 m, edger0 m⟩)
end r0

theorem paidr0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (0 + 3*m))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (0 + 3*m)) → Q P (b (0 + 3*m))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (0 + 3*m)) → Q P (b (0 + 3*m))) := by
  obtain ⟨cm, cj⟩ := cheaper L (0 + 3*m) (one _) (shieldr0 m) nf (size _)
  obtain ⟨up, low⟩ := contacts (0 + 3*m)
  have dp : 0 < d (0 + 3*m) := by unfold d; omega
  have dr : d (0 + 3*m) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyX inv dp dr cm up low below, fun below => buyX inv dp dr cj up low below⟩
end X0

namespace Par
def d (k : ℕ) : ℕ := 3583947157704385642937632402 + 89131682828547379792736944128*k
private theorem pairs :
    pair 18 69 68512828022645994802 3583947157704385642937632402 1703893329976655609856 89131682828547379792736944128 ∧
    pair 24 75 (9*68512828022645994802-1) (9*3583947157704385642937632402-1) (9*1703893329976655609856) (9*89131682828547379792736944128) := by decide +kernel
theorem contacts (k : ℕ) :
    shortcutStep^[18] (b k) = shortcutStep^[69] (d k) ∧
    shortcutStep^[24] (9*b k-1) = shortcutStep^[75] (9*d k-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*k)-1=(9*a-1)+(9*c)*k := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  refine ⟨lift pairs.1 k, ?_⟩
  unfold b d
  rw [e 68512828022645994802 1703893329976655609856 (by norm_num), e 3583947157704385642937632402 89131682828547379792736944128 (by norm_num)]
  exact lift pairs.2 k
theorem one (k : ℕ) : d k % 576 = 82 := by unfold d; omega
theorem size (k : ℕ) : 1073741824 * d k < 36893488147419103232 * b k := by unfold b d; omega

section r1
/-- The companion-six source of the Edge into `d (1 + 9*m)`. -/
def srcr1 (m : ℕ) : ℕ := 52152541867266618057566949298 + 451229144319521110200730779648*m
private theorem gate_memr1 : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 := List.getElem_mem _
private theorem gate_formr1 : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by decide +kernel
private theorem ticket_memr1 : (Row314JointOwnOne.tickets729_63[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_63 := List.getElem_mem _
private theorem ticket_formr1 : (Row314JointOwnOne.tickets729_63[0]'(by decide)).gate.form = ⟨164073394,150994944⟩ := by decide +kernel
theorem src_cheapr1 (m : ℕ) : CheapSix (srcr1 m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcr1; omega, _, .btickets729_63, _, ticket_memr1, 345392636903568228466 + 2988372539940947361792*m, ?_⟩
  rw [ticket_formr1]; unfold srcr1 value; ring
theorem edger1 (m : ℕ) : Row314CarrySix.Edge (srcr1 m) (d (1 + 9*m)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate_memr1, 139726246000692885313696 + 1208925819614629174706176*m, ?_, ?_⟩
  · unfold srcr1 value; ring
  · rw [gate_formr1]; unfold d value; ring
theorem legacyr1 (m : ℕ) : Row314RebookCompSix.LegacyH1 (d (1 + 9*m)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_37, by decide +kernel, _, gate_memr1, ?_⟩
  rw [gate_formr1]; unfold d; dsimp only; omega
theorem shieldr1 (m : ℕ) : Shield (d (1 + 9*m)) :=
  .seed (.seed (Or.inl (legacyr1 m))) (Or.inr ⟨srcr1 m, src_cheapr1 m, edger1 m⟩)
end r1

section r2
/-- The companion-six source of the Edge into `d (2 + 9*m)`. -/
def srcr2 (m : ℕ) : ℕ := 102289113458324519190981480370 + 451229144319521110200730779648*m
private theorem gate_memr2 : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 := List.getElem_mem _
private theorem gate_formr2 : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by decide +kernel
private theorem ticket_memr2 : (Row314JointOwnOne.tickets729_63[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_63 := List.getElem_mem _
private theorem ticket_formr2 : (Row314JointOwnOne.tickets729_63[0]'(by decide)).gate.form = ⟨164073394,150994944⟩ := by decide +kernel
theorem src_cheapr2 (m : ℕ) : CheapSix (srcr2 m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcr2; omega, _, .btickets729_63, _, ticket_memr2, 677434030230340157554 + 2988372539940947361792*m, ?_⟩
  rw [ticket_formr2]; unfold srcr2 value; ring
theorem edger2 (m : ℕ) : Row314CarrySix.Edge (srcr2 m) (d (2 + 9*m)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_memr2, 274051337068985015836604 + 1208925819614629174706176*m, ?_, ?_⟩
  · unfold srcr2 value; ring
  · rw [gate_formr2]; unfold d value; ring
theorem legacyr2 (m : ℕ) : Row314RebookCompSix.LegacyH1 (d (2 + 9*m)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_73, by decide +kernel, _, gate_memr2, ?_⟩
  rw [gate_formr2]; unfold d; dsimp only; omega
theorem shieldr2 (m : ℕ) : Shield (d (2 + 9*m)) :=
  .seed (.seed (Or.inl (legacyr2 m))) (Or.inr ⟨srcr2 m, src_cheapr2 m, edger2 m⟩)
end r2

section r4
/-- The companion-six source of the Edge into `d (4 + 9*m)`. -/
def srcr4 (m : ℕ) : ℕ := 202562256640440321457810542514 + 451229144319521110200730779648*m
private theorem gate_memr4 : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 := List.getElem_mem _
private theorem gate_formr4 : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by decide +kernel
private theorem ticket_memr4 : (Row314JointOwnOne.tickets729_63[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_63 := List.getElem_mem _
private theorem ticket_formr4 : (Row314JointOwnOne.tickets729_63[0]'(by decide)).gate.form = ⟨164073394,150994944⟩ := by decide +kernel
theorem src_cheapr4 (m : ℕ) : CheapSix (srcr4 m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcr4; omega, _, .btickets729_63, _, ticket_memr4, 1341516816883884015730 + 2988372539940947361792*m, ?_⟩
  rw [ticket_formr4]; unfold srcr4 value; ring
theorem edger4 (m : ℕ) : Row314CarrySix.Edge (srcr4 m) (d (4 + 9*m)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_memr4, 542701519205569276882421 + 1208925819614629174706176*m, ?_, ?_⟩
  · unfold srcr4 value; ring
  · rw [gate_formr4]; unfold d value; ring
theorem legacyr4 (m : ℕ) : Row314RebookCompSix.LegacyH1 (d (4 + 9*m)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_64, by decide +kernel, _, gate_memr4, ?_⟩
  rw [gate_formr4]; unfold d; dsimp only; omega
theorem shieldr4 (m : ℕ) : Shield (d (4 + 9*m)) :=
  .seed (.seed (Or.inl (legacyr4 m))) (Or.inr ⟨srcr4 m, src_cheapr4 m, edger4 m⟩)
end r4

section r5
/-- The companion-six source of the Edge into `d (5 + 9*m)`. -/
def srcr5 (m : ℕ) : ℕ := 252698828231498222591225073586 + 451229144319521110200730779648*m
private theorem gate_memr5 : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 := List.getElem_mem _
private theorem gate_formr5 : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by decide +kernel
private theorem ticket_memr5 : (Row314JointOwnOne.tickets729_63[0]'(by decide)) ∈ Row314JointOwnOne.tickets729_63 := List.getElem_mem _
private theorem ticket_formr5 : (Row314JointOwnOne.tickets729_63[0]'(by decide)).gate.form = ⟨164073394,150994944⟩ := by decide +kernel
theorem src_cheapr5 (m : ℕ) : CheapSix (srcr5 m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcr5; omega, _, .btickets729_63, _, ticket_memr5, 1673558210210655944818 + 2988372539940947361792*m, ?_⟩
  rw [ticket_formr5]; unfold srcr5 value; ring
theorem edger5 (m : ℕ) : Row314CarrySix.Edge (srcr5 m) (d (5 + 9*m)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate_memr5, 677026610273861407405330 + 1208925819614629174706176*m, ?_, ?_⟩
  · unfold srcr5 value; ring
  · rw [gate_formr5]; unfold d value; ring
theorem legacyr5 (m : ℕ) : Row314RebookCompSix.LegacyH1 (d (5 + 9*m)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_19, by decide +kernel, _, gate_memr5, ?_⟩
  rw [gate_formr5]; unfold d; dsimp only; omega
theorem shieldr5 (m : ℕ) : Shield (d (5 + 9*m)) :=
  .seed (.seed (Or.inl (legacyr5 m))) (Or.inr ⟨srcr5 m, src_cheapr5 m, edger5 m⟩)
end r5

theorem paidr1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (1 + 9*m))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (1 + 9*m)) → Q P (b (1 + 9*m))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (1 + 9*m)) → Q P (b (1 + 9*m))) := by
  obtain ⟨cm, cj⟩ := cheaper L (1 + 9*m) (one _) (shieldr1 m) nf (size _)
  obtain ⟨up, low⟩ := contacts (1 + 9*m)
  have dp : 0 < d (1 + 9*m) := by unfold d; omega
  have dr : d (1 + 9*m) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyP inv dp dr cm up low below, fun below => buyP inv dp dr cj up low below⟩

theorem paidr2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (2 + 9*m))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (2 + 9*m)) → Q P (b (2 + 9*m))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (2 + 9*m)) → Q P (b (2 + 9*m))) := by
  obtain ⟨cm, cj⟩ := cheaper L (2 + 9*m) (one _) (shieldr2 m) nf (size _)
  obtain ⟨up, low⟩ := contacts (2 + 9*m)
  have dp : 0 < d (2 + 9*m) := by unfold d; omega
  have dr : d (2 + 9*m) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyP inv dp dr cm up low below, fun below => buyP inv dp dr cj up low below⟩

theorem paidr4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (4 + 9*m))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (4 + 9*m)) → Q P (b (4 + 9*m))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (4 + 9*m)) → Q P (b (4 + 9*m))) := by
  obtain ⟨cm, cj⟩ := cheaper L (4 + 9*m) (one _) (shieldr4 m) nf (size _)
  obtain ⟨up, low⟩ := contacts (4 + 9*m)
  have dp : 0 < d (4 + 9*m) := by unfold d; omega
  have dr : d (4 + 9*m) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyP inv dp dr cm up low below, fun below => buyP inv dp dr cj up low below⟩

theorem paidr5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (5 + 9*m))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (5 + 9*m)) → Q P (b (5 + 9*m))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (5 + 9*m)) → Q P (b (5 + 9*m))) := by
  obtain ⟨cm, cj⟩ := cheaper L (5 + 9*m) (one _) (shieldr5 m) nf (size _)
  obtain ⟨up, low⟩ := contacts (5 + 9*m)
  have dp : 0 < d (5 + 9*m) := by unfold d; omega
  have dr : d (5 + 9*m) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyP inv dp dr cm up low below, fun below => buyP inv dp dr cj up low below⟩
end Par

namespace X7
def d (k : ℕ) : ℕ := 2214811094467584507870610 + 55081682656191541772550144*k
private theorem pairs :
    pair 32 66 (9*68512828022645994802-1) 2214811094467584507870610 (9*1703893329976655609856) 55081682656191541772550144 ∧
    pair 42 76 68512828022645994802 (9*2214811094467584507870610-1) 1703893329976655609856 (9*55081682656191541772550144) := by decide +kernel
theorem contacts (k : ℕ) :
    shortcutStep^[32] (9*b k-1) = shortcutStep^[66] (d k) ∧
    shortcutStep^[42] (b k) = shortcutStep^[76] (9*d k-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*k)-1=(9*a-1)+(9*c)*k := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 68512828022645994802 1703893329976655609856 (by norm_num), e 2214811094467584507870610 55081682656191541772550144 (by norm_num)]
  exact ⟨lift pairs.1 k, lift pairs.2 k⟩
theorem one (k : ℕ) : d k % 576 = 82 := by unfold d; omega
theorem size (k : ℕ) : 1073741824 * d k < 36893488147419103232 * b k := by unfold b d; omega

section r7
/-- The companion-six source of the Edge into `d (7 + 9*m)`. -/
def srcr7 (m : ℕ) : ℕ := 48473323710976047114465202 + 61966892988215484494118912*m
private theorem gate_memr7 : (Row314FootRank.b729_278[8]'(by decide)) ∈ Row314FootRank.b729_278 := List.getElem_mem _
private theorem gate_formr7 : (Row314FootRank.b729_278[8]'(by decide)).form = ⟨37129618,26873856⟩ := by decide +kernel
private theorem ticket_memr7 : (Row314IndependentOwnOne.replace729_556[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_556 := List.getElem_mem _
private theorem ticket_formr7 : (Row314IndependentOwnOne.replace729_556[0]'(by decide)).gate.form = ⟨266186674,150994944⟩ := by decide +kernel
theorem src_cheapr7 (m : ℕ) : CheapSix (srcr7 m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcr7; omega, _, .breplace729_556, _, ticket_memr7, 321026137875027437 + 410390516044136448*m, ?_⟩
  rw [ticket_formr7]; unfold srcr7 value; ring
theorem edger7 (m : ℕ) : Row314CarrySix.Edge (srcr7 m) (d (7 + 9*m)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨4641202,3359232⟩, _, .b729_278, _, gate_memr7, 14429882696692591375 + 18446744073709551616*m, ?_, ?_⟩
  · unfold srcr7 value; ring
  · rw [gate_formr7]; unfold d value; ring
theorem legacyr7 (m : ℕ) : Row314RebookCompSix.LegacyH1 (d (7 + 9*m)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of729_278, by decide +kernel, _, gate_memr7, ?_⟩
  rw [gate_formr7]; unfold d; dsimp only; omega
theorem shieldr7 (m : ℕ) : Shield (d (7 + 9*m)) :=
  .seed (.seed (Or.inl (legacyr7 m))) (Or.inr ⟨srcr7 m, src_cheapr7 m, edger7 m⟩)
end r7

theorem paidr7 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (7 + 9*m))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (7 + 9*m)) → Q P (b (7 + 9*m))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (7 + 9*m)) → Q P (b (7 + 9*m))) := by
  obtain ⟨cm, cj⟩ := cheaper L (7 + 9*m) (one _) (shieldr7 m) nf (size _)
  obtain ⟨up, low⟩ := contacts (7 + 9*m)
  have dp : 0 < d (7 + 9*m) := by unfold d; omega
  have dr : d (7 + 9*m) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyX inv dp dr cm up low below, fun below => buyX inv dp dr cj up low below⟩
end X7

namespace X8
def d (k : ℕ) : ℕ := 1749974198097844549297810 + 43521329506126650289422336*k
private theorem pairs :
    pair 32 72 (9*68512828022645994802-1) 1749974198097844549297810 (9*1703893329976655609856) 43521329506126650289422336 ∧
    pair 42 82 68512828022645994802 (9*1749974198097844549297810-1) 1703893329976655609856 (9*43521329506126650289422336) := by decide +kernel
theorem contacts (k : ℕ) :
    shortcutStep^[32] (9*b k-1) = shortcutStep^[72] (d k) ∧
    shortcutStep^[42] (b k) = shortcutStep^[82] (9*d k-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*k)-1=(9*a-1)+(9*c)*k := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 68512828022645994802 1703893329976655609856 (by norm_num), e 1749974198097844549297810 43521329506126650289422336 (by norm_num)]
  exact ⟨lift pairs.1 k, lift pairs.2 k⟩
theorem one (k : ℕ) : d k % 576 = 82 := by unfold d; omega
theorem size (k : ℕ) : 1073741824 * d k < 36893488147419103232 * b k := by unfold b d; omega

section r8
/-- The companion-six source of the Edge into `d (8 + 9*m)`. -/
def srcr8 (m : ℕ) : ℕ := 196830343263999963861380530 + 220326730624766167090200576*m
private theorem gate_memr8 : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 := List.getElem_mem _
private theorem gate_formr8 : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by decide +kernel
private theorem ticket_memr8 : (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_335 := List.getElem_mem _
private theorem ticket_formr8 : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634,3981312⟩ := by decide +kernel
theorem src_cheapr8 (m : ℕ) : CheapSix (srcr8 m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcr8; omega, _, .breplace729_335, _, ticket_memr8, 49438562781314291333 + 55340232221128654848*m, ?_⟩
  rw [ticket_formr8]; unfold srcr8 value; ring
theorem edger8 (m : ℕ) : Row314CarrySix.Edge (srcr8 m) (d (8 + 9*m)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate_memr8, 527344669667352440899 + 590295810358705651712*m, ?_, ?_⟩
  · unfold srcr8 value; ring
  · rw [gate_formr8]; unfold d value; ring
theorem legacyr8 (m : ℕ) : Row314RebookCompSix.LegacyH1 (d (8 + 9*m)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_73, by decide +kernel, _, gate_memr8, ?_⟩
  rw [gate_formr8]; unfold d; dsimp only; omega
theorem shieldr8 (m : ℕ) : Shield (d (8 + 9*m)) :=
  .seed (.seed (Or.inl (legacyr8 m))) (Or.inr ⟨srcr8 m, src_cheapr8 m, edger8 m⟩)
end r8

theorem paidr8 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (8 + 9*m))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (8 + 9*m)) → Q P (b (8 + 9*m))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (8 + 9*m)) → Q P (b (8 + 9*m))) := by
  obtain ⟨cm, cj⟩ := cheaper L (8 + 9*m) (one _) (shieldr8 m) nf (size _)
  obtain ⟨up, low⟩ := contacts (8 + 9*m)
  have dp : 0 < d (8 + 9*m) := by unfold d; omega
  have dr : d (8 + 9*m) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyX inv dp dr cm up low below, fun below => buyX inv dp dr cj up low below⟩
end X8

/-- Every `k`: the cell-19 Middle-Kept caller is paid off `Floor` at both weights. -/
theorem paid_all {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b k) → Q P (b k)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b k) → Q P (b k)) := by
  have cases : k%3=0 ∨ k%9=1 ∨ k%9=2 ∨ k%9=4 ∨ k%9=5 ∨ k%9=7 ∨ k%9=8 := by omega
  rcases cases with h|h|h|h|h|h|h
  · obtain ⟨m, rfl⟩ : ∃ m, k = 0 + 3*m := ⟨k/3, by omega⟩
    exact X0.paidr0 inv L m nf
  · obtain ⟨m, rfl⟩ : ∃ m, k = 1 + 9*m := ⟨k/9, by omega⟩
    exact Par.paidr1 inv L m nf
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 + 9*m := ⟨k/9, by omega⟩
    exact Par.paidr2 inv L m nf
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 + 9*m := ⟨k/9, by omega⟩
    exact Par.paidr4 inv L m nf
  · obtain ⟨m, rfl⟩ : ∃ m, k = 5 + 9*m := ⟨k/9, by omega⟩
    exact Par.paidr5 inv L m nf
  · obtain ⟨m, rfl⟩ : ∃ m, k = 7 + 9*m := ⟨k/9, by omega⟩
    exact X7.paidr7 inv L m nf
  · obtain ⟨m, rfl⟩ : ∃ m, k = 8 + 9*m := ⟨k/9, by omega⟩
    exact X8.paidr8 inv L m nf

/-- The cell-19 class at the Middle weight, in the `Original54Crossed.B` form. -/
theorem full19 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 19 (1730890 + 43046721*k)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P
      (Original54Crossed.B 19 (1730890 + 43046721*k))) :
    Q P (Original54Crossed.B 19 (1730890 + 43046721*k)) := by
  rw [← b_eq] at nf below ⊢
  exact (paid_all inv L k nf).1 below

/-- The same at the joint weight `Row314ShieldFloor.joint L`. -/
theorem full19_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 19 (1730890 + 43046721*k)))
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P
      (Original54Crossed.B 19 (1730890 + 43046721*k))) :
    Q P (Original54Crossed.B 19 (1730890 + 43046721*k)) := by
  rw [← b_eq] at nf below ⊢
  exact (paid_all inv L k nf).2 below

#print axioms kept_joint
#print axioms paid_all
#print axioms full19
#print axioms full19_joint
end CollatzConjecture.Row314MiddleFull19
