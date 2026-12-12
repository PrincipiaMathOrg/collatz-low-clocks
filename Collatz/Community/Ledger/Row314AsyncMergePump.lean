import Collatz.Community.Ledger.Row314BatchJointFrontier
import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314LevelRemainder

/-!
# Asynchronous merge pump and cross-head frontier narrowing

Introduces `AsyncMerged b` (`∃ i j, shortcutStep^[i] b = shortcutStep^[j] (9 * b - 1)`) and
asynchronous affine transport/self-merge certificates (`AsyncTransportCert`, `AsyncSelfMergeCert`)
that decouple the meeting clocks `(i, j)` of `b` and `(i', j')` of `9 * b - 1`.

Narrows all three active frontier heads of the ledger simultaneously by excluding `AsyncMerged`:
* `Row314BatchJointFrontier.open_steps_iff` (`batch_joint_frontier_iff`)
* `Row314ShieldFloor.open_steps_iff_remaining'` (`shield_floor_iff`)
* `Row314LevelRemainder.open_steps_iff_rest` (`level_remainder_iff`)
-/

namespace CollatzConjecture.Row314AsyncMergePump

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

open Function
open ThreeHeightSixGateCertificates (Form endpoint upper value)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Asynchronous coalescent contact between `b` and `9 * b - 1` under `shortcutStep`. -/
def AsyncMerged (b : ℕ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] b = shortcutStep^[j] (9 * b - 1)

theorem iterate_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inv _)

/-- Any asynchronous merge closes `Q P b` with zero weight or `Below` premises. -/
theorem q_of_asyncMerged {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (h : AsyncMerged b) : Q P b := by
  obtain ⟨i, j, eq⟩ := h
  refine (iterate_iff inv i b).trans ?_
  rw [eq]
  exact (iterate_iff inv j (9 * b - 1)).symm

/-- Decidable certificate transporting `Q P` from `target` to `source` across independent
shortcut clocks `(srcClk0, tgtClk0)` and `(srcClk1, tgtClk1)`. -/
structure AsyncTransportCert where
  source : Form
  target : Form
  srcClk0 : ℕ
  tgtClk0 : ℕ
  srcClk1 : ℕ
  tgtClk1 : ℕ
  deriving DecidableEq

def AsyncTransportCert.Valid (c : AsyncTransportCert) : Prop :=
  0 < c.source.constant ∧ 0 < c.target.constant ∧
  2 ^ c.srcClk0 ∣ c.source.slope ∧ 2 ^ c.tgtClk0 ∣ c.target.slope ∧
  2 ^ c.srcClk1 ∣ c.source.slope ∧ 2 ^ c.tgtClk1 ∣ c.target.slope ∧
  endpoint c.source c.srcClk0 = endpoint c.target c.tgtClk0 ∧
  endpoint (upper c.source) c.srcClk1 = endpoint (upper c.target) c.tgtClk1

instance (c : AsyncTransportCert) : Decidable c.Valid := by
  unfold AsyncTransportCert.Valid
  infer_instance

theorem AsyncTransportCert.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c : AsyncTransportCert} (hc : c.Valid) (k : ℕ)
    (htgt : Q P (value c.target k)) : Q P (value c.source k) := by
  obtain ⟨hs_pos, ht_pos, ds0, dt0, ds1, dt1, eq0, eq1⟩ := hc
  have hds1 : 2 ^ c.srcClk1 ∣ (upper c.source).slope := dvd_mul_of_dvd_right ds1 9
  have hdt1 : 2 ^ c.tgtClk1 ∣ (upper c.target).slope := dvd_mul_of_dvd_right dt1 9
  have lhs_eq : shortcutStep^[c.srcClk0] (value c.source k) =
      shortcutStep^[c.tgtClk0] (value c.target k) := by
    rw [endpoint_value c.source c.srcClk0 k ds0, endpoint_value c.target c.tgtClk0 k dt0, eq0]
  have rhs_eq : shortcutStep^[c.srcClk1] (9 * value c.source k - 1) =
      shortcutStep^[c.tgtClk1] (9 * value c.target k - 1) := by
    rw [← upper_value c.source k hs_pos, ← upper_value c.target k ht_pos]
    rw [endpoint_value (upper c.source) c.srcClk1 k hds1,
      endpoint_value (upper c.target) c.tgtClk1 k hdt1, eq1]
  have p0 : P (value c.source k) ↔ P (value c.target k) :=
    (iterate_iff inv c.srcClk0 _).trans (by rw [lhs_eq]; exact (iterate_iff inv c.tgtClk0 _).symm)
  have p1 : P (9 * value c.source k - 1) ↔ P (9 * value c.target k - 1) :=
    (iterate_iff inv c.srcClk1 _).trans (by rw [rhs_eq]; exact (iterate_iff inv c.tgtClk1 _).symm)
  exact p0.trans (htgt.trans p1.symm)

/-- Decidable certificate certifying `AsyncMerged` along an entire affine progression. -/
structure AsyncSelfMergeCert where
  form : Form
  leftClk : ℕ
  rightClk : ℕ
  deriving DecidableEq

def AsyncSelfMergeCert.Valid (c : AsyncSelfMergeCert) : Prop :=
  0 < c.form.constant ∧ 2 ^ c.leftClk ∣ c.form.slope ∧ 2 ^ c.rightClk ∣ c.form.slope ∧
  endpoint c.form c.leftClk = endpoint (upper c.form) c.rightClk

instance (c : AsyncSelfMergeCert) : Decidable c.Valid := by
  unfold AsyncSelfMergeCert.Valid
  infer_instance

theorem AsyncSelfMergeCert.sound {c : AsyncSelfMergeCert} (hc : c.Valid) (k : ℕ) :
    AsyncMerged (value c.form k) := by
  obtain ⟨hpos, dl, dr, eq⟩ := hc
  have hdr : 2 ^ c.rightClk ∣ (upper c.form).slope := dvd_mul_of_dvd_right dr 9
  refine ⟨c.leftClk, c.rightClk, ?_⟩
  rw [endpoint_value c.form c.leftClk k dl, ← upper_value c.form k hpos,
    endpoint_value (upper c.form) c.rightClk k hdr, eq]

/-- Concrete verified instance: the deep `2^34 ∣ 27*h - 1` row-314 → row-224 relay cast as an
`AsyncTransportCert`. -/
def row314DeepRelayCert : AsyncTransportCert :=
  ⟨⟨4214794573234, 4947802324992⟩, ⟨67436713189684, 79164837199872⟩, 39, 43, 39, 43⟩

theorem row314DeepRelayCert_valid : row314DeepRelayCert.Valid := by
  decide +kernel

theorem row314DeepRelay_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (htgt : Q P (value row314DeepRelayCert.target k)) :
    Q P (value row314DeepRelayCert.source k) :=
  AsyncTransportCert.sound inv row314DeepRelayCert_valid k htgt

/-- Narrowed residual predicate for `Row314BatchJointFrontier`, excluding asynchronously
self-merging parents. -/
def JointFrontierRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h →
    ¬ Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬ Row314BatchSeedCriterion.Covered h →
    ¬ Row314BatchFloorRay16.Cut (Row314CommonRank.parent h) →
    ¬ ((Row314CommonRank.parent h) % 576 = 82 ∧
        Row314BatchFloorAllScales.Covered (Row314CommonRank.parent h) ∧
        ∃ m r, (m, r) ∈ Row314BatchShieldGeometry.charts ∧
          Row314CommonRank.parent h % m = r) →
    ¬ ((Row314CommonRank.parent h) % 576 = 82 ∧
        Row314BatchMixedPrice.Covered (Row314CommonRank.parent h)) →
    ¬ Row314BatchJointFrontier.Quarter (Row314CommonRank.parent h) →
    ¬ Row314NestedPhysicalFamilies.Whole (Row314CommonRank.parent h) →
    ¬ AsyncMerged (Row314CommonRank.parent h) →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
    Q P (Row314CommonRank.parent h)

theorem batch_joint_frontier_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ JointFrontierRemaining ReachesOne := by
  rw [Row314BatchJointFrontier.open_steps_iff]
  constructor
  · intro rem h g cb up sd ray sc mx q ns _ below
    exact rem h g cb up sd ray sc mx q ns below
  · intro rem h g cb up sd ray sc mx q ns below
    by_cases hm : AsyncMerged (Row314CommonRank.parent h)
    · exact q_of_asyncMerged invariant hm
    · exact rem h g cb up sd ray sc mx q ns hm below

/-- Narrowed residual equivalence for `Row314ShieldFloor`. -/
def ShieldFloorRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield Row314ShieldFloor.Kept' h →
    h % 32768 ≠ 20871 →
    ¬ Row314CompSixCuts.Six h →
    ¬ Row314CommonRank.Paid (Row314ShieldFloor.weight' Row314MiddleFootprints.Allowed L) h →
    ¬ Row314TwoFamilyIndependentFootprints.Checked h →
    ¬ AsyncMerged (Row314TariffBottom.parent h) →
    Row314TariffBottom.Goal (Row314ShieldFloor.weight' Row314MiddleFootprints.Allowed L) P h

theorem shield_floor_iff {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ShieldFloorRemaining L ReachesOne := by
  rw [Row314ShieldFloor.open_steps_iff_remaining' big]
  constructor
  · intro sp h tight nsp nsix npaid nchk _ below
    exact sp h tight nsp nsix npaid nchk below
  · intro sp h tight nsp nsix npaid nchk below
    by_cases hm : AsyncMerged (Row314TariffBottom.parent h)
    · exact q_of_asyncMerged invariant hm
    · exact sp h tight nsp nsix npaid nchk hm below

/-- Narrowed residual equivalence for `Row314LevelRemainder` (`Rest b :=` heights 3, 4, 5, 7
of row 224). -/
theorem level_remainder_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Row314LevelRemainder.Rest b → ¬ AsyncMerged b →
      TriplingAgreementBelowWith Row314Closed.weight ReachesOne b → Q ReachesOne b) := by
  rw [Row314LevelRemainder.open_steps_iff_rest]
  constructor
  · intro rem b r _ below
    exact rem b r below
  · intro rem b r below
    by_cases hm : AsyncMerged b
    · exact q_of_asyncMerged invariant hm
    · exact rem b r hm below

#print axioms q_of_asyncMerged
#print axioms AsyncTransportCert.sound
#print axioms AsyncSelfMergeCert.sound
#print axioms row314DeepRelayCert_valid
#print axioms batch_joint_frontier_iff
#print axioms shield_floor_iff
#print axioms level_remainder_iff

end CollatzConjecture.Row314AsyncMergePump
