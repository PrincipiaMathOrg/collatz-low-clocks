import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.BandCycleDichotomy
import Collatz.Community.Ledger.OriginalSparsePaidUpper

/-! # The band ceiling is not essential (part m-f3191c395625)

`collatz_iff_band_residual` uses the ceiling `M = B^2` only to make `bandPair` a `Bool`
(`forwardBand_iff` holds for every `M`); the Step argument discards the ceiling and keeps only the
wallet hit. So the equivalence holds for an arbitrary ceiling function, larger ceilings give a
smaller residual, and the unbounded version ("both arms eventually pay") is the intersection
of all of them. -/

namespace CollatzConjecture.BandCeiling
open CollatzConjecture CollatzConjecture.TriplingForwardBandResidual Function
open TriplingShortAncestorResidual

/-- The orbit of `x` reaches the wallet of `B` (no ceiling). -/
def Pays (B x : ℕ) : Prop := ∃ j, 0 < shortcutStep^[j] x ∧ 196609 * shortcutStep^[j] x ≤ B

def bandPairM (M : ℕ → ℕ) (B : ℕ) : Bool :=
  forwardBand B (M B) B && forwardBand B (M B) (9*B-1)

def ResidualBandM (M : ℕ → ℕ) (B : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 B ∧ bandPairM M B = false

/-- Unbounded band: Residual4 and not both arms eventually pay. -/
def ResidualPay (B : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 B ∧ ¬ (Pays B B ∧ Pays B (9*B-1))

theorem residualBandM_sq (B : ℕ) : ResidualBandM (fun B => B^2) B ↔ ResidualBand B := Iff.rfl

theorem forwardBand_pays {B M x : ℕ} (h : forwardBand B M x = true) : Pays B x := by
  obtain ⟨j, _, hw⟩ := (forwardBand_iff B M x).mp h
  obtain ⟨hp, hc⟩ := hw
  exact ⟨j, hp, hc⟩

theorem forwardBand_mono {B M M' x : ℕ} (hM : M ≤ M') (h : forwardBand B M x = true) :
    forwardBand B M' x = true := by
  obtain ⟨j, hcap, hw⟩ := (forwardBand_iff B M x).mp h
  exact (forwardBand_iff B M' x).mpr ⟨j, fun i hi => (hcap i hi).trans hM, hw⟩

theorem pays_forwardBand {B x : ℕ} (h : Pays B x) : ∃ N, ∀ M, N ≤ M → forwardBand B M x = true := by
  obtain ⟨j, hp, hc⟩ := h
  refine ⟨(Finset.range (j+1)).sup (fun i => shortcutStep^[i] x), fun M hM => ?_⟩
  refine (forwardBand_iff B M x).mpr ⟨j, fun i hi => ?_, ?_⟩
  · exact (Finset.le_sup (f := fun i => shortcutStep^[i] x)
      (Finset.mem_range.mpr (by omega))).trans hM
  · exact ⟨hp, hc⟩

/-- A wallet value on both arms gives Step (the ceiling plays no part). -/
theorem pays_pair {P : ℕ → Prop} {B : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hS : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (lo : Pays B B) (hi : Pays B (9*B-1)) : TriplingOneFamilySparseRequests.Q P B := by
  obtain ⟨j, yp, ypay⟩ := lo
  obtain ⟨k, zp, zpay⟩ := hi
  have hy := TriplingR3NativeAdapter.labels hp j B
  have hz := TriplingR3NativeAdapter.labels hp k (9*B-1)
  have rankEq : TriplingOneFamilySparseRequests.rank Nat.size
      TriplingMersenneSupport.paperRequests 196609 B = B :=
    TriplingOneFamilySparseRequests.rank_at_sparse hS
  have ly := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below yp (by rw [rankEq]; exact ypay)
  have lz := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below zp (by rw [rankEq]; exact zpay)
  exact (hy.trans ly).trans (hz.trans lz).symm

theorem stepOn_anti {R R' : ℕ → Prop} (h : ∀ B, R B → R' B)
    (s : OneFamilyResidual.StepOn R') : OneFamilyResidual.StepOn R :=
  fun P hp B pB hS hR below => s P hp B pB hS (h B hR) below

theorem outside_pay_step : OneFamilyResidual.StepOn (fun B => ¬ ResidualPay B) := by
  intro P hp B bp hS hmiss below
  by_cases old : TriplingFullHorizonResidual.Residual4 B
  · have both : Pays B B ∧ Pays B (9*B-1) := by
      by_contra h
      exact hmiss ⟨old, h⟩
    exact pays_pair hp hS below both.1 both.2
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B bp hS old below

theorem collatz_iff_pay_residual :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn ResidualPay :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_pay_step

/-- The unbounded residual sits inside every ceiling residual. -/
theorem residualPay_band {M : ℕ → ℕ} {B : ℕ} (h : ResidualPay B) : ResidualBandM M B := by
  refine ⟨h.1, ?_⟩
  cases hb : bandPairM M B with
  | false => rfl
  | true =>
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp hb
    exact False.elim (h.2 ⟨forwardBand_pays lo, forwardBand_pays hi⟩)

/-- ... and is exactly their intersection. -/
theorem residualPay_iff_forall (B : ℕ) : ResidualPay B ↔ ∀ M, ResidualBandM M B := by
  refine ⟨fun h M => residualPay_band h, fun h => ⟨(h fun _ => 0).1, ?_⟩⟩
  rintro ⟨lo, hi⟩
  obtain ⟨N1, h1⟩ := pays_forwardBand lo
  obtain ⟨N2, h2⟩ := pays_forwardBand hi
  have miss := (h fun _ => max N1 N2).2
  unfold bandPairM at miss
  rw [h1 _ (le_max_left _ _), h2 _ (le_max_right _ _)] at miss
  contradiction

/-- Any ceiling function at all: no hypothesis on `M`. -/
theorem collatz_iff_band_residual_M (M : ℕ → ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn (ResidualBandM M) :=
  OneFamilyResidual.collatz_iff_stepOn_residual
    (stepOn_anti (fun _ hB hP => hB (residualPay_band hP)) outside_pay_step)

/-- Raising the ceiling shrinks the residual. -/
theorem residualBandM_anti {M M' : ℕ → ℕ} (hM : ∀ B, M B ≤ M' B) {B : ℕ}
    (h : ResidualBandM M' B) : ResidualBandM M B := by
  refine ⟨h.1, ?_⟩
  cases hb : bandPairM M B with
  | false => rfl
  | true =>
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp hb
    have h2 := h.2
    unfold bandPairM at h2
    rw [forwardBand_mono (hM B) lo, forwardBand_mono (hM B) hi] at h2
    contradiction

theorem collatz_iff_band_residual_cube :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn (ResidualBandM (fun B => B^3)) :=
  collatz_iff_band_residual_M _

theorem cube_sub_sq {B : ℕ} (h : ResidualBandM (fun B => B^3) B) : ResidualBand B :=
  residualBandM_anti (M := fun B => B^2) (M' := fun B => B^3)
    (fun B => by
      rcases Nat.eq_zero_or_pos B with rfl | hB
      · simp
      · exact Nat.pow_le_pow_right hB (by norm_num)) h

/-- Honesty: above the wallet threshold, an arm that reaches 1 pays. So under the conjecture
`ResidualPay` contains no `B ≥ 196609`; members of `S ∩ Residual4` below it lie in every
`ResidualBandM M` (the wallet is empty). -/
theorem pays_of_reaches_one {B x j : ℕ} (hB : 196609 ≤ B) (h : shortcutStep^[j] x = 1) :
    Pays B x := ⟨j, by omega, by omega⟩

theorem small_in_every_band {M : ℕ → ℕ} {B : ℕ} (hB : B < 196609)
    (h4 : TriplingFullHorizonResidual.Residual4 B) : ResidualBandM M B := by
  refine ⟨h4, ?_⟩
  cases hb : bandPairM M B with
  | false => rfl
  | true =>
    obtain ⟨j, hp, hc⟩ := forwardBand_pays (Bool.and_eq_true_iff.mp hb).1
    omega

/-! ## Strictness at B = 929127497050 (proofs from excursion/Big.lean) -/

def bigIndex : ℕ := 6452274285
def bigParent : ℕ := 10+144*bigIndex

theorem big_sparse : TriplingMersenneSupport.S bigParent := by
  unfold TriplingMersenneSupport.S
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_search_miss :
    search bigParent (bigParent.log2+1) bigParent=false := by
  rw [←TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

private theorem lower_forward_miss :
    ResistantTwoBlockNative.forwardCheck bigParent bigParent=false := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem lower_bank_miss :
    TriplingExactWordDecision.bank bigParent bigParent=false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem big_test4_miss : TriplingFullHorizonResidual.test4 bigIndex=false := by
  have clock : TriplingSymmetricResidual.clock bigParent=bigParent.log2+1 := by decide
  have impMiss : TriplingExactWordDecision.improved bigIndex=false := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck bigParent bigParent ||
      TriplingExactWordDecision.bank bigParent bigParent) &&
      (ResistantTwoBlockNative.forwardCheck bigParent (9*bigParent-1) ||
      TriplingExactWordDecision.bank bigParent (6*bigParent-1)))=false
    simp only [lower_forward_miss,lower_bank_miss,Bool.false_or,Bool.false_and]
  have extMiss : TriplingShortAncestorResidual.extended bigIndex=false := by
    unfold TriplingShortAncestorResidual.extended
    change (TriplingExactWordDecision.improved bigIndex ||
      (ResistantTwoBlockNative.forwardCheck bigParent bigParent &&
        shortAncestor bigParent (9*bigParent-1)))=false
    simp only [impMiss,lower_forward_miss,Bool.false_or,Bool.false_and]
  have pairMiss : TriplingSymmetricResidual.pairSearch bigIndex=false := by
    unfold TriplingSymmetricResidual.pairSearch
    change (search bigParent (TriplingSymmetricResidual.clock bigParent) bigParent &&
      search bigParent (TriplingSymmetricResidual.clock bigParent) (9*bigParent-1))=false
    simp only [clock,lower_search_miss,Bool.false_and]
  have fullMiss : TriplingFullHorizonResidual.fullPair bigIndex=false := by
    unfold TriplingFullHorizonResidual.fullPair
    change (search bigParent (bigParent.log2+1) bigParent &&
      search bigParent (bigParent.log2+1) (9*bigParent-1))=false
    simp only [lower_search_miss,Bool.false_and]
  simp only [TriplingFullHorizonResidual.test4,TriplingSymmetricResidual.test,
    extMiss,pairMiss,fullMiss,Bool.false_or]

theorem big_r4 : TriplingFullHorizonResidual.Residual4 bigParent := by
  have idx : bigParent/144=bigIndex := by decide
  unfold TriplingFullHorizonResidual.Residual4
  rw [idx]
  exact big_test4_miss

set_option maxRecDepth 8192 in
theorem big_excursion : BandCycleDichotomy.Excursion bigParent (9*bigParent-1) := by
  refine ⟨155, by decide +kernel, ?_⟩
  decide +kernel

theorem big_band : ResidualBand bigParent := by
  refine ⟨big_r4, ?_⟩
  obtain ⟨j0, hj0, hpre⟩ := big_excursion
  unfold bandPair
  cases hb : forwardBand bigParent (bigParent^2) (9*bigParent-1) with
  | false => simp
  | true =>
    obtain ⟨j, hcap, hp, hc⟩ := (forwardBand_iff ..).mp hb
    by_cases hlt : j < j0
    · have := (hpre j hlt).2
      omega
    · have := hcap j0 (by omega)
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem big_cube_pair : bandPairM (fun B => B^3) bigParent = true := by
  let B := bigParent
  change (forwardBand B (B^3) B && forwardBand B (B^3) (9*B-1)) = true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (forwardBand_iff ..).mpr
    obtain ⟨j,_,hj⟩ := (bandSearch_iff B (B^3) shortcutStep 173 B).mp (by decide +kernel)
    exact ⟨j,hj⟩
  · apply (forwardBand_iff ..).mpr
    obtain ⟨j,_,hj⟩ := (bandSearch_iff B (B^3) shortcutStep 433 (9*B-1)).mp (by decide +kernel)
    exact ⟨j,hj⟩

theorem cube_strict :
    ∃ B, TriplingMersenneSupport.S B ∧ 196609 ≤ B ∧ ResidualBand B ∧
      ¬ ResidualBandM (fun B => B^3) B := by
  refine ⟨bigParent, big_sparse, by decide, big_band, fun h => ?_⟩
  have h2 := h.2
  rw [big_cube_pair] at h2
  contradiction


/-! ## Clock-horizon form: pay within `H B` steps, no height cap -/

/-- The orbit of `x` reaches the wallet of `B` within `H` steps (no height cap). -/
def ClockPays (H B x : ℕ) : Prop := ∃ j ≤ H, 0 < shortcutStep^[j] x ∧ 196609 * shortcutStep^[j] x ≤ B

instance (H B x : ℕ) : Decidable (ClockPays H B x) := by unfold ClockPays; infer_instance

def ClockPair (H : ℕ → ℕ) (B : ℕ) : Prop := ClockPays (H B) B B ∧ ClockPays (H B) B (9*B-1)

instance (H : ℕ → ℕ) (B : ℕ) : Decidable (ClockPair H B) := by unfold ClockPair; infer_instance

/-- Residual for an arbitrary clock horizon `H`. -/
def ClockResidualH (H : ℕ → ℕ) (B : ℕ) : Prop := ResidualBand B ∧ ¬ ClockPair H B

/-- The requested instance `H B = B^2`. -/
def ClockResidual (B : ℕ) : Prop := ClockResidualH (fun B => B^2) B

theorem clockPays_pays {H B x : ℕ} (h : ClockPays H B x) : Pays B x := by
  obtain ⟨j, _, hp, hc⟩ := h
  exact ⟨j, hp, hc⟩

theorem clockPays_mono {H H' B x : ℕ} (hH : H ≤ H') (h : ClockPays H B x) : ClockPays H' B x := by
  obtain ⟨j, hj, hp, hc⟩ := h
  exact ⟨j, hj.trans hH, hp, hc⟩

/-- Step on the clock-paid members: no hypothesis on `H`. -/
theorem clockPair_step (H : ℕ → ℕ) : OneFamilyResidual.StepOn (ClockPair H) :=
  fun _ hp _ _ hS mem below =>
    pays_pair hp hS below (clockPays_pays mem.1) (clockPays_pays mem.2)

theorem outside_clock_step (H : ℕ → ℕ) :
    OneFamilyResidual.StepOn (fun B => ¬ ClockResidualH H B) := by
  intro P hp B bp hS hmiss below
  by_cases band : ResidualBand B
  · have both : ClockPair H B := by
      by_contra h
      exact hmiss ⟨band, h⟩
    exact clockPair_step H P hp B bp hS both below
  · exact outside_band_step P hp B bp hS band below

theorem collatz_iff_clock_residual_H (H : ℕ → ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn (ClockResidualH H) :=
  OneFamilyResidual.collatz_iff_stepOn_residual (outside_clock_step H)

theorem collatz_iff_clock_residual :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn ClockResidual :=
  collatz_iff_clock_residual_H _

/-- Longer horizons shrink the residual. -/
theorem clockResidualH_anti {H H' : ℕ → ℕ} (hH : ∀ B, H B ≤ H' B) {B : ℕ}
    (h : ClockResidualH H' B) : ClockResidualH H B :=
  ⟨h.1, fun c => h.2 ⟨clockPays_mono (hH B) c.1, clockPays_mono (hH B) c.2⟩⟩

theorem noDivergentOrbit_iff_clock (H : ℕ → ℕ) :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → OriginalSparseFirstFailure.Sparse B → ResidualBand B → ¬ ClockPair H B →
        TriplingOneFamilySparseRequests.Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except (clockPair_step H)

theorem big_lower_receipt : shortcutStep^[173] bigParent = 4443950 := by decide +kernel

set_option maxRecDepth 8192 in
theorem big_upper_receipt : shortcutStep^[433] (9*bigParent-1) = 4244788 := by decide +kernel

theorem big_clockPair : ClockPair (fun B => B^2) bigParent :=
  ⟨⟨173, by decide +kernel, by rw [big_lower_receipt]; decide, by rw [big_lower_receipt]; decide⟩,
   ⟨433, by decide +kernel, by rw [big_upper_receipt]; decide, by rw [big_upper_receipt]; decide⟩⟩

theorem clock_strict :
    ∃ B, TriplingMersenneSupport.S B ∧ 196609 ≤ B ∧ ResidualBand B ∧ ¬ ClockResidual B :=
  ⟨bigParent, big_sparse, by decide, big_band, fun h => h.2 big_clockPair⟩

end CollatzConjecture.BandCeiling
