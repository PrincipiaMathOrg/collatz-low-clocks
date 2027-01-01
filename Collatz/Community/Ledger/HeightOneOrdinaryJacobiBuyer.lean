import Collatz.Community.Ledger.HeightOneOrdinaryBuyerExamples
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.HeightOneOrdinaryJacobiBuyer
open HeightOneJacobiChargeSeries (observed atCharge)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

structure Word where
  clock : ℕ
  first : ℕ
  meeting : ℕ
  stride : ℕ
  deriving DecidableEq

def valid (w : Word) : Bool := decide (
  0<w.first ∧ w.first≤2^w.clock ∧
  Row314AffineWordReplay.run w.clock w.first (2^w.clock)=some (w.meeting,w.stride) ∧
  Row314AffineWordReplay.run w.clock (9*w.first-1) (9*2^w.clock)=some (w.meeting,w.stride))

/-- Observation uses the original buyer as the physical Fourier degree. -/
def Reading (w : Word) (b : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge w.first)) (2^w.clock)

theorem reading_iff (w : Word) (b : ℕ) : Reading w b ↔ ∃ j, b=w.first+2^w.clock*j := by
  rw [Reading, HeightOneJacobiChargeSeries.observed_iff]
  simpa only [pow_zero, Nat.mul_one] using HeightOneBuyerCoefficient.selected_iff b w.first w.clock 0

/-- Every valid word can be purchased under its own single original coefficient reading. -/
theorem original (w : Word) (ok : valid w = true) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hit : Reading w b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨j,rfl⟩ := (reading_iff _ _).mp hit
  simp only [valid, decide_eq_true_eq] at ok
  exact HeightOneOrdinaryBuyerExamples.dyadic ok.1 ok.2.2.1 ok.2.2.2 inv j

def words : List Word := [⟨15,14586,974,2187⟩, ⟨15,19890,443,729⟩,
  ⟨23,837114,159104,1594323⟩]

theorem checked : words.all valid = true := by decide +kernel

def Selected (b : ℕ) : Prop := ∃ w∈words, Reading w b

theorem row2016_selected : Selected 150938894138311088965408548608088567284192424805882 := by
  refine ⟨⟨23,837114,159104,1594323⟩,by decide +kernel,(reading_iff _ _).mpr ⟨17993318335808645363498753143321104918026021,?_⟩⟩
  decide +kernel

theorem selected_original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hit : Selected b) : P b ↔ P (9*b-1) := by
  obtain ⟨w,mem,read⟩ := hit
  exact original w (List.all_eq_true.mp checked w mem) inv read

def ThreeRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h →
    ¬ Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬ Row314BatchSeedCriterion.Covered h → ¬Selected (Row314CommonRank.parent h) →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
    ThreeLowPairRank.Q P (Row314CommonRank.parent h)

theorem three_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ ThreeRemaining P := by
  constructor
  · intro done h g c np nc _ below
    exact done h g c np nc below
  · intro rest h g c np nc below
    by_cases seen : Selected (Row314CommonRank.parent h)
    · exact selected_original inv seen
    · exact rest h g c np nc seen below

theorem sparse_iff :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
      OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ¬Selected b) := by
  constructor
  · intro done P inv b pos live residual below
    exact done P inv b pos live residual.1 below
  · intro rest P inv b pos live residual below
    by_cases seen : Selected b
    · exact selected_original inv seen
    · exact rest P inv b pos live ⟨residual,seen⟩ below

/-- Produce a physical word at a candidate buyer charge. A successful producer
    checks both original ports including the common slope. -/
def inspect (h first : ℕ) : Option Word :=
  match Row314AffineWordReplay.run h first (2^h) with
  | none => none
  | some (meeting,stride) =>
      if valid ⟨h,first,meeting,stride⟩ then some ⟨h,first,meeting,stride⟩ else none

theorem inspected_valid {h first : ℕ} {w : Word} (e : inspect h first = some w) :
    valid w = true := by
  unfold inspect at e
  split at e
  · contradiction
  · split at e
    · rename_i ok
      injection e with eqw
      subst w
      exact ok
    · contradiction

/-- All physical binary prefixes through a specified clock can be selected at
    their original buyer coefficient. This includes the 6,435 raw addresses
    in the accompanying exact 23-tick census. -/
def AcceptedThrough (H b : ℕ) : Prop :=
  ∃ h ≤ H, ∃ r ≤ 2^h, ∃ w, inspect h r = some w ∧ Reading w b

theorem original_through (H : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (accepted : AcceptedThrough H b) : P b ↔ P (9*b-1) := by
  obtain ⟨_,_,_,_,w,hit,degree⟩ := accepted
  exact original w (inspected_valid hit) inv degree

def ThreeRemainingThrough (H : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h →
    ¬ Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬ Row314BatchSeedCriterion.Covered h → ¬AcceptedThrough H (Row314CommonRank.parent h) →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
    ThreeLowPairRank.Q P (Row314CommonRank.parent h)

theorem three_through (H : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ ThreeRemainingThrough H P := by
  constructor
  · intro done h guard callback unpaid uncovered _ below
    exact done h guard callback unpaid uncovered below
  · intro off h guard callback unpaid uncovered below
    by_cases hit : AcceptedThrough H (Row314CommonRank.parent h)
    · exact original_through H inv hit
    · exact off h guard callback unpaid uncovered hit below

theorem sparse_through (H : ℕ) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
      OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ¬AcceptedThrough H b) := by
  constructor
  · intro all P inv b pos live han below
    exact all P inv b pos live han.1 below
  · intro off P inv b pos live residual below
    by_cases paid : AcceptedThrough H b
    · exact original_through H inv paid
    · exact off P inv b pos live ⟨residual,paid⟩ below

#print axioms original_through
#print axioms three_through
#print axioms sparse_through
#print axioms reading_iff
#print axioms selected_original
#print axioms three_iff
#print axioms sparse_iff
end CollatzConjecture.HeightOneOrdinaryJacobiBuyer
