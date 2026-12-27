import Collatz.Community.Ledger.CollatzCoefficientForms
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.Row314MeetingKernelSupport

open CoefficientForms (Joined shortcut upper)
open Row314CommonRank (Guard parent)
open Row314CrossedFloorBatchCriterion (weight Remaining)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The exact strict-purchase condition in TriplingAgreementBelowWith. -/
def allowed (W : ℕ → ℕ) (b d : ℕ) : Prop := 0 < d ∧ d % 9 = 1 ∧ W d < W b

/-- A positive term of the ordinary-meeting and paid-gate series. -/
def Connected (W : ℕ → ℕ) (b : ℕ) : Prop := Joined (allowed W b) b (upper b)

private theorem step_eq (n : ℕ) : shortcut n = shortcutStep n := by
  unfold shortcut shortcutStep
  simp only [Nat.even_iff]

private theorem transport {W b P} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (low : TriplingAgreementBelowWith W P b) {x y}
    (p : Joined (allowed W b) x y) : P x ↔ P y := by
  induction p with
  | refl => exact Iff.rfl
  | step n => simpa only [step_eq] using inv n
  | gate h => exact low _ h.1 h.2.1 h.2.2
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- Finite connectivity at the original wallet is complete for all invariant labels. -/
theorem original_iff (W : ℕ → ℕ) (b : ℕ) : Connected W b ↔
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith W P b → TriplingOneFamilySparseRequests.Q P b := by
  constructor
  · intro path P inv low
    exact transport inv low path
  · intro all
    let P := Joined (allowed W b) b
    have along {x y} (p : Joined (allowed W b) x y) : P x ↔ P y :=
      ⟨fun q => q.trans p, fun q => q.trans p.symm⟩
    have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
      rw [← step_eq]
      exact along (.step n)
    have low : TriplingAgreementBelowWith W P b := by
      intro d positive valid cheaper
      exact along (.gate ⟨positive, valid, cheaper⟩)
    exact (all P inv low).mp (.refl b)

def ThreeSupport : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → Connected weight (parent h)

theorem three_iff : ThreeSupport ↔
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Remaining P := by
  constructor
  · intro h P inv i guard callback unpaid uncovered low
    exact (original_iff _ _).mp (h i guard callback unpaid uncovered) P inv low
  · intro all i guard callback unpaid uncovered
    apply (original_iff _ _).mpr
    intro P inv low
    exact all P inv i guard callback unpaid uncovered low

def SparseSupport : Prop :=
  ∀ b, 0 < b → TriplingMersenneSupport.S b → TriplingFullHorizonResidual.Residual4 b →
    Connected OneFamilyChainEndToEnd.V b

theorem sparse_iff :
    SparseSupport ↔ OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 := by
  constructor
  · intro h P inv b pos source residual low
    exact (original_iff _ _).mp (h b pos source residual) P inv low
  · intro all b pos source residual
    apply (original_iff _ _).mpr
    intro P inv low
    exact all P inv b pos source residual low

theorem sparse_iff_collatz : SparseSupport ↔ ∀ n, 0 < n → ReachesOne n :=
  sparse_iff.trans TriplingFullHorizonResidual.r4_iff_collatz.symm

#print axioms original_iff
#print axioms three_iff
#print axioms sparse_iff_collatz

end CollatzConjecture.Row314MeetingKernelSupport
