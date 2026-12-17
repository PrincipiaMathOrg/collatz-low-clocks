import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Row314OriginalWallet

namespace CollatzConjecture.Row314OriginalAnchorGap
open Function
open Relation (EqvGen)
open Row314CommonRank (Guard Below parent)
open Row314ResidualBuyerRank (Source Live Purchased rank)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314FundedBasin (Path Covered)
open Row314CertifiedBudgetRank (Supports)
open Row314ExternalFrontier (Gap intervalCost)
open Row314FloorSourceJointFrontier (Stalled)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314Ray40Expanded (caller)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private theorem comparison_path {W : ℕ → ℕ} {B c : ℕ} (pos : 0 < c)
    (unit : c % 9 = 1) (fee : W c < B) : Path W B c (9*c-1) :=
  (Row314FundedBasin.supports_iff_path W c B).mp (fun _ _ below => below c pos unit fee)

private theorem path_transfer {U W : ℕ → ℕ} {J B x y : ℕ}
    (comparisons : ∀ c, 0 < c → c % 9 = 1 → U c < J → Path W B c (9*c-1))
    (walk : Path U J x y) : Path W B x y := by
  induction walk with
  | rel x y edge =>
    rcases edge with step | ⟨_,pos,unit,cost,rfl⟩
    · exact EqvGen.rel x y (.inl step)
    · apply comparisons x pos unit
      change (if x=0 then J else U x) < (if (0:ℕ)=0 then J else U 0) at cost
      have at_zero : (if (0:ℕ)=0 then J else U 0) = J := rfl
      rw [ite_eq_right pos.ne', at_zero] at cost
      exact cost
  | refl x => exact EqvGen.refl x
  | symm x y _ ih => exact EqvGen.symm x y ih
  | trans x y z _ _ lo hi => exact EqvGen.trans x y z lo hi

/-- Previous-price comparisons can be expanded into old-price comparisons at
    exactly the same absolute budget, including for unrelated endpoints. -/
theorem path_previous_iff (B x y : ℕ) : Path previous B x y ↔ Path old B x y := by
  constructor
  · apply path_transfer
    intro c pos unit fit
    have cert : Supports previous c B := fun _ _ below => below c pos unit fit
    exact (Row314FundedBasin.supports_iff_path old c B).mp
      (Row314OriginalWallet.supports_iff.mp cert)
  · apply path_transfer
    intro c pos unit fit
    exact comparison_path pos unit ((Row314PrepaidRank.le_old old c).trans_lt fit)

theorem path_budget_mono {W : ℕ → ℕ} {A B x y : ℕ} (up : A ≤ B) :
    Path W A x y → Path W B x y := by
  apply path_transfer
  intro c pos unit fit
  exact comparison_path pos unit (fit.trans_le up)

private theorem path_labels {W : ℕ → ℕ} {B x y : ℕ} (path : Path W B x y) :
    Path W B 1 x ↔ Path W B 1 y :=
  ⟨fun lo => EqvGen.trans _ _ _ lo path,
    fun hi => EqvGen.trans _ _ _ hi (EqvGen.symm _ _ path)⟩

private theorem intervalCost_pos : 0 < intervalCost := Nat.mul_pos (Nat.two_pow_pos _) (by decide)

/-- Every positive point in the actual funded interval is joined to 1 in
    that graph, using only comparisons affordable at that same budget. -/
theorem anchor_interval {B x : ℕ} (pos : 0 < x) (fit : x ≤ B / intervalCost) :
    Path previous B 1 x := by
  have inv (n : ℕ) : Path previous B 1 n ↔ Path previous B 1 (shortcutStep n) :=
    path_labels (EqvGen.rel n (shortcutStep n) (.inl rfl))
  have below : ∀ c, 0 < c → c % 9 = 1 → previous c < B →
      Q (Path previous B 1) c := fun c cp cu edge => path_labels (comparison_path cp cu edge)
  have room : 2^4096*(196609*(B/intervalCost)) ≤ B := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_div_le B intervalCost
  have one : 1 ≤ B / intervalCost := pos.trans_le fit
  exact (Row314GlobalLinearPrice.compare (W:=previous) inv
    (fun k => Row314GlobalLinearPrice.rank_price (10+288*k)) (Nat.two_pow_pos _)
    room below (by decide) one pos fit).mp (EqvGen.refl 1)

private theorem covered_iff_anchor {b : ℕ} : Covered previous b (previous b) ↔
    intervalCost ≤ previous b ∧
      (Path old (previous b) b 1 ∧ Path old (previous b) (9*b-1) 1) := by
  constructor
  · rintro ⟨x,y,lo,hi,xp,yp,room⟩
    have sizes : max x y ≤ previous b / intervalCost := by
      apply (Nat.le_div_iff_mul_le intervalCost_pos).mpr
      calc
        max x y * intervalCost = 2^4096*(196609*max x y) := by
          change max x y * (2^4096*196609) = _
          ac_rfl
        _ ≤ previous b := room
    have xfit := (le_max_left x y).trans sizes
    have yfit := (le_max_right x y).trans sizes
    have one : (1:ℕ) ≤ previous b / intervalCost := xp.trans_le xfit
    have usable := (Nat.le_div_iff_mul_le intervalCost_pos).mp one
    rw [Nat.one_mul] at usable
    exact ⟨usable,
      (path_previous_iff _ _ _).mp
        (EqvGen.trans _ _ _ lo (EqvGen.symm _ _ (anchor_interval xp xfit))),
      (path_previous_iff _ _ _).mp
        (EqvGen.trans _ _ _ hi (EqvGen.symm _ _ (anchor_interval yp yfit)))⟩
  · rintro ⟨room,lo,hi⟩
    refine ⟨1,1,(path_previous_iff _ _ _).mpr lo,(path_previous_iff _ _ _).mpr hi,
      by decide,by decide,?_⟩
    simpa only [max_self,Nat.mul_one] using room

/-- The original gap also holds automatically when the interval is empty. -/
theorem gap_iff_previous_anchor (b : ℕ) : Gap b ↔ previous b < intervalCost ∨
    ¬(Path old (previous b) b 1 ∧ Path old (previous b) (9*b-1) 1) := by
  classical
  rw [Row314ExternalFrontier.gap_iff,covered_iff_anchor,not_and_or,not_le]

/-- Both arms fail to have simultaneous paths to 1 in the original-price
    graph at the caller's original absolute budget. -/
def AnchorGap (b : ℕ) : Prop := ¬(Path old (old b) b 1 ∧ Path old (old b) (9*b-1) 1)

theorem anchor_implies_gap {b : ℕ} (anchor : AnchorGap b) : Gap b := by
  apply (gap_iff_previous_anchor b).mpr
  refine Or.inr ?_
  rintro ⟨lo,hi⟩
  exact anchor ⟨path_budget_mono (Row314PrepaidRank.le_old old b) lo,
    path_budget_mono (Row314PrepaidRank.le_old old b) hi⟩

theorem gap_iff_anchor_of_retained {b : ℕ} (same : previous b = old b)
    (room : intervalCost ≤ previous b) : Gap b ↔ AnchorGap b := by
  change Gap b ↔ ¬(Path old (old b) b 1 ∧ Path old (old b) (9*b-1) 1)
  rw [gap_iff_previous_anchor,or_iff_right (Nat.not_lt_of_ge room),same]

/-- All original `Source` fields except for the new assertion in `gap`. -/
structure AnchoredSource (h : ℕ) : Prop where
  guard : Guard h
  callback : Callback h
  crossed : ¬Row314PaidCrossed.PaidCrossed old h
  seed : ¬Row314BatchSeedCriterion.Covered h
  ray : ¬Row314BatchFloorRay16.Cut (parent h)
  scale : ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
    ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r)
  mixed : ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h))
  quarter : ¬Row314BatchJointFrontier.Quarter (parent h)
  nested : ¬Row314NestedPhysicalFamilies.Whole (parent h)
  stalled : Stalled Extra (parent h)
  special : ¬∃ t, parent h=value Row314FloorTerminalAudit.caller t
  square : ¬Row314BatchRationalSquare.Covered old (parent h)
  prepaid : ¬Row314PrepaidFrontier.NewPurchase (parent h)
  external : ¬Row314ExternalBudget.Purchased (parent h)
  gap : AnchorGap (parent h)

private theorem source_of_anchor {h : ℕ} (s : AnchoredSource h) : Source h :=
  ⟨s.guard,s.callback,s.crossed,s.seed,s.ray,s.scale,s.mixed,s.quarter,s.nested,s.stalled,
    s.special,s.square,s.prepaid,s.external,anchor_implies_gap s.gap⟩

private theorem replace_gap {h : ℕ} (s : Source h) (anchor : AnchorGap (parent h)) : AnchoredSource h :=
  ⟨s.guard,s.callback,s.crossed,s.seed,s.ray,s.scale,s.mixed,s.quarter,s.nested,s.stalled,
    s.special,s.square,s.prepaid,s.external,anchor⟩

/-- This is the original remaining callback with only the source gap changed. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, AnchoredSource h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    Below rank P (parent h) → Q P (parent h)

private theorem pay_original {b : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (walk : Path old (old b) b (9*b-1)) : Below rank P b → Q P b := by
  apply Row314OriginalWallet.pay_if_original inv
  intro same
  apply (Row314CertifiedBudgetRank.step_iff (M:=fun x => ¬Live x) inv b).mp
  have cert : Supports old b (previous b) := by
    rw [same]
    exact (Row314FundedBasin.supports_iff_path old b (old b)).mpr walk
  exact ((Row314OriginalWallet.supports_iff).mpr cert) P inv

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  classical
  constructor
  · intro original h s missed three below
    exact original h (source_of_anchor s) missed three below
  · intro anchored h s missed three below
    by_cases both : Path old (old (parent h)) (parent h) 1 ∧
        Path old (old (parent h)) (9*parent h-1) 1
    · exact pay_original inv (EqvGen.trans _ _ _ both.1 (EqvGen.symm _ _ both.2)) below
    · exact anchored h (replace_gap s both) missed three below

theorem anchor_misses_ordinary {b : ℕ} (anchor : AnchorGap b) :
    ¬ReachesOne b ∨ ¬ReachesOne (9*b-1) := by
  classical
  rw [←not_and_or]
  rintro ⟨left,right⟩
  obtain ⟨i,lo⟩ := (reachesOne_iff_shortcut b).mp left
  obtain ⟨j,hi⟩ := (reachesOne_iff_shortcut (9*b-1)).mp right
  exact anchor ⟨Row314FundedBasin.of_meets ⟨i,0,lo⟩,Row314FundedBasin.of_meets ⟨j,0,hi⟩⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff invariant)

#print axioms path_previous_iff
#print axioms path_budget_mono
#print axioms anchor_interval
#print axioms gap_iff_previous_anchor
#print axioms anchor_implies_gap
#print axioms gap_iff_anchor_of_retained
#print axioms remaining_iff
#print axioms anchor_misses_ordinary
#print axioms open_steps_iff
end CollatzConjecture.Row314OriginalAnchorGap
