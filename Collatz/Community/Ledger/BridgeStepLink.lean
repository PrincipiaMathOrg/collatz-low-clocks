import Collatz.Community.Ledger.ShortcutCopy
import Collatz.Community.Ledger.ArrivalParityBridge
import Collatz.Community.Ledger.CatalogueCoverBridge
import Collatz.Community.Ledger.CatalogueDensityBridge
import Collatz.Community.Ledger.CleanMergerBelowBridge
import Collatz.Community.Ledger.CommonRankBridge
import Collatz.Community.Ledger.CompactnessBridge
import Collatz.Community.Ledger.CrtBridge
import Collatz.Community.Ledger.DescentBridge
import Collatz.Community.Ledger.ExceptionBridge
import Collatz.Community.Ledger.FiniteCheckBridge
import Collatz.Community.Ledger.HelperCatalogueBridge
import Collatz.Community.Ledger.MixedCatalogueBridge
import Collatz.Community.Ledger.OrbitMeetBridge
import Collatz.Community.Ledger.OverlapBridge
import Collatz.Community.Ledger.PartitionBridge
import Collatz.Community.Ledger.PeriodBridge
import Collatz.Community.Ledger.PigeonholeBridge
import Collatz.Community.Ledger.RefinementBridge
import Collatz.Community.Ledger.ShiftBridge
import Collatz.Community.Ledger.SymmetryBridge
import Collatz.Community.Ledger.TransferBridge
import Collatz.Community.Ledger.TwoHelperHJBridge
import Collatz.Community.Ledger.UnionBoundBridge

/-!
# The standalone bridge modules are about the ledger's `shortcutStep`

This file imports twenty-three landed modules named `…Bridge` that import nothing themselves.
Twenty-two of them define their own shortcut step `T` and their own iterate `iter`, and eighteen
define the same payment predicate `Paid`. Their theorems are about those private copies, so they
say nothing about the ledger's `shortcutStep` until the copies are identified with it. This file
makes the identification, against the landed modules themselves.

For a module `XBridge` (the theorem name is the module name with a small first letter):

* `xBridge : IsShortcutCopy XBridge.T XBridge.iter`, which gives
  `xBridge.step_eq : XBridge.T = shortcutStep` and
  `xBridge.iter_eq : XBridge.iter k n = shortcutStep^[k] n`;
* `xBridge.label hP : ∀ n, P n ↔ P (XBridge.T n)` for a label `hP : ∀ n, P n ↔ P (shortcutStep n)`.
  This is the hypothesis `hinv` of the bridge theorems. `xBridge.reachesOne` is the case
  `P = ReachesOne`;
* `xBridge_paid : XBridge.Paid B ↔ ShortcutMeets B (9 * B - 1)`.

The last line is the content of `Paid`: its three alternatives all say that the orbits of `B` and
`9 * B - 1` meet, and `ShortcutMeets.label` is then `q_of_paid`.

The remaining module, `CleanMergerBelowBridge`, keeps its step abstract;
`cleanMergerBelowBridge_iter` identifies its iterate.

The two `example`s at the end read a bridge theorem with hypotheses and conclusion in the
ledger's terms.

A bridge module that is not listed needs one line and no import of this file: see `ShortcutCopy`,
where `IsShortcutCopy` and its lemmas are.
-/

namespace CollatzConjecture.BridgeStepLink

open Function

/-! ## The landed bridge modules

Each module is checked against its own definitions: the hypotheses hold by `rfl`. -/

theorem arrivalParityBridge : IsShortcutCopy ArrivalParityBridge.T ArrivalParityBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem catalogueCoverBridge : IsShortcutCopy CatalogueCoverBridge.T CatalogueCoverBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem catalogueDensityBridge :
    IsShortcutCopy CatalogueDensityBridge.T CatalogueDensityBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem commonRankBridge : IsShortcutCopy CommonRankBridge.T CommonRankBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem compactnessBridge : IsShortcutCopy CompactnessBridge.T CompactnessBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem crtBridge : IsShortcutCopy CrtBridge.T CrtBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem descentBridge : IsShortcutCopy DescentBridge.T DescentBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem exceptionBridge : IsShortcutCopy ExceptionBridge.T ExceptionBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem finiteCheckBridge : IsShortcutCopy FiniteCheckBridge.T FiniteCheckBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem helperCatalogueBridge :
    IsShortcutCopy HelperCatalogueBridge.T HelperCatalogueBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem mixedCatalogueBridge : IsShortcutCopy MixedCatalogueBridge.T MixedCatalogueBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem orbitMeetBridge : IsShortcutCopy OrbitMeetBridge.T OrbitMeetBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem overlapBridge : IsShortcutCopy OverlapBridge.T OverlapBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem partitionBridge : IsShortcutCopy PartitionBridge.T PartitionBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem periodBridge : IsShortcutCopy PeriodBridge.T PeriodBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem pigeonholeBridge : IsShortcutCopy PigeonholeBridge.T PigeonholeBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem refinementBridge : IsShortcutCopy RefinementBridge.T RefinementBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem shiftBridge : IsShortcutCopy ShiftBridge.T ShiftBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem symmetryBridge : IsShortcutCopy SymmetryBridge.T SymmetryBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem transferBridge : IsShortcutCopy TransferBridge.T TransferBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- The iterate of this module steps first. -/
theorem twoHelperHJBridge : IsShortcutCopy TwoHelperHJBridge.T TwoHelperHJBridge.iter :=
  .of_step_first (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem unionBoundBridge : IsShortcutCopy UnionBoundBridge.T UnionBoundBridge.iter :=
  .of_step_last (eq_shortcutStep_of_mod_two fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- `CleanMergerBelowBridge` keeps its step abstract; its iterate is `T^[k]` for every `T`, so
its theorems apply to `shortcutStep` directly. -/
theorem cleanMergerBelowBridge_iter (T : ℕ → ℕ) (k x : ℕ) :
    CleanMergerBelowBridge.iter T k x = T^[k] x :=
  eq_iterate_of_succ (fun _ => rfl) (fun _ _ => rfl) k x

/-! ## `Paid` is a meeting

The eighteen modules that define `Paid` define it by the same text. -/

theorem catalogueDensityBridge_paid (B : ℕ) :
    CatalogueDensityBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  catalogueDensityBridge.paid_iff B

theorem commonRankBridge_paid (B : ℕ) :
    CommonRankBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  commonRankBridge.paid_iff B

theorem compactnessBridge_paid (B : ℕ) :
    CompactnessBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  compactnessBridge.paid_iff B

theorem crtBridge_paid (B : ℕ) : CrtBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  crtBridge.paid_iff B

theorem descentBridge_paid (B : ℕ) : DescentBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  descentBridge.paid_iff B

theorem exceptionBridge_paid (B : ℕ) : ExceptionBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  exceptionBridge.paid_iff B

theorem finiteCheckBridge_paid (B : ℕ) :
    FiniteCheckBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  finiteCheckBridge.paid_iff B

theorem mixedCatalogueBridge_paid (B : ℕ) :
    MixedCatalogueBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  mixedCatalogueBridge.paid_iff B

theorem orbitMeetBridge_paid (B : ℕ) : OrbitMeetBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  orbitMeetBridge.paid_iff B

theorem overlapBridge_paid (B : ℕ) : OverlapBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  overlapBridge.paid_iff B

theorem partitionBridge_paid (B : ℕ) : PartitionBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  partitionBridge.paid_iff B

theorem periodBridge_paid (B : ℕ) : PeriodBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  periodBridge.paid_iff B

theorem pigeonholeBridge_paid (B : ℕ) :
    PigeonholeBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  pigeonholeBridge.paid_iff B

theorem refinementBridge_paid (B : ℕ) :
    RefinementBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  refinementBridge.paid_iff B

theorem shiftBridge_paid (B : ℕ) : ShiftBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  shiftBridge.paid_iff B

theorem symmetryBridge_paid (B : ℕ) : SymmetryBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  symmetryBridge.paid_iff B

theorem transferBridge_paid (B : ℕ) : TransferBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  transferBridge.paid_iff B

theorem unionBoundBridge_paid (B : ℕ) :
    UnionBoundBridge.Paid B ↔ ShortcutMeets B (9 * B - 1) :=
  unionBoundBridge.paid_iff B

/-! ## The other predicates that mention the private step or iterate -/

/-- A helper pays a buyer when both arms meet it. -/
theorem helperCatalogueBridge_helperPays (B H : ℕ) :
    HelperCatalogueBridge.HelperPays B H ↔ ShortcutMeets B H ∧ ShortcutMeets (9 * B - 1) H :=
  and_congr (helperCatalogueBridge.meet_iff B H) (helperCatalogueBridge.meet_iff (9 * B - 1) H)

theorem orbitMeetBridge_meet (x y : ℕ) : OrbitMeetBridge.Meet x y ↔ ShortcutMeets x y :=
  orbitMeetBridge.meet_iff x y

theorem finiteCheckBridge_meetWithin (B K : ℕ) :
    FiniteCheckBridge.MeetWithin B K ↔
      ∃ k : ℕ, k ≤ K ∧ shortcutStep^[k] B = shortcutStep^[k] (9 * B - 1) := by
  simp only [FiniteCheckBridge.MeetWithin, finiteCheckBridge.iter_eq]

theorem finiteCheckBridge_arriveWithin (B K : ℕ) :
    FiniteCheckBridge.ArriveWithin B K ↔
      (∃ a : ℕ, a ≤ K ∧ shortcutStep^[a] B = 1) ∧
        (∃ b : ℕ, b ≤ K ∧ shortcutStep^[b] (9 * B - 1) = 1) := by
  simp only [FiniteCheckBridge.ArriveWithin, finiteCheckBridge.iter_eq]

theorem twoHelperHJBridge_invariant {P : ℕ → Prop} :
    TwoHelperHJBridge.Invariant P ↔ ∀ n, P n ↔ P (shortcutStep n) :=
  twoHelperHJBridge.label_iff

/-! ## Reading a bridge theorem in the ledger's terms -/

/-- `DescentBridge.q_of_paid` at the label `ReachesOne`. -/
example {B : ℕ} (h : ShortcutMeets B (9 * B - 1)) : ReachesOne B ↔ ReachesOne (9 * B - 1) :=
  DescentBridge.q_of_paid descentBridge.reachesOne ((descentBridge_paid B).mpr h)

/-- `DescentBridge.q_of_measure_descent` for a label of `shortcutStep`, with no private name left
in the statement. -/
example {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) {f mu : ℕ → ℕ}
    (h : ∀ u, ShortcutMeets (f u) (9 * f u - 1) ∨
      ∃ v, mu v < mu u ∧ ((P (f v) ↔ P (9 * f v - 1)) → (P (f u) ↔ P (9 * f u - 1)))) :
    ∀ u, P (f u) ↔ P (9 * f u - 1) :=
  DescentBridge.q_of_measure_descent (descentBridge.label hP)
    fun u => (h u).imp_left (descentBridge_paid (f u)).mpr

#print axioms arrivalParityBridge
#print axioms catalogueCoverBridge
#print axioms catalogueDensityBridge
#print axioms commonRankBridge
#print axioms compactnessBridge
#print axioms crtBridge
#print axioms descentBridge
#print axioms exceptionBridge
#print axioms finiteCheckBridge
#print axioms helperCatalogueBridge
#print axioms mixedCatalogueBridge
#print axioms orbitMeetBridge
#print axioms overlapBridge
#print axioms partitionBridge
#print axioms periodBridge
#print axioms pigeonholeBridge
#print axioms refinementBridge
#print axioms shiftBridge
#print axioms symmetryBridge
#print axioms transferBridge
#print axioms twoHelperHJBridge
#print axioms unionBoundBridge
#print axioms cleanMergerBelowBridge_iter
#print axioms catalogueDensityBridge_paid
#print axioms commonRankBridge_paid
#print axioms compactnessBridge_paid
#print axioms crtBridge_paid
#print axioms descentBridge_paid
#print axioms exceptionBridge_paid
#print axioms finiteCheckBridge_paid
#print axioms mixedCatalogueBridge_paid
#print axioms orbitMeetBridge_paid
#print axioms overlapBridge_paid
#print axioms partitionBridge_paid
#print axioms periodBridge_paid
#print axioms pigeonholeBridge_paid
#print axioms refinementBridge_paid
#print axioms shiftBridge_paid
#print axioms symmetryBridge_paid
#print axioms transferBridge_paid
#print axioms unionBoundBridge_paid
#print axioms helperCatalogueBridge_helperPays
#print axioms orbitMeetBridge_meet
#print axioms finiteCheckBridge_meetWithin
#print axioms finiteCheckBridge_arriveWithin
#print axioms twoHelperHJBridge_invariant

end CollatzConjecture.BridgeStepLink
