import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314FloorSourceJointFrontier

namespace CollatzConjecture.Row314BoardGuardScreen

open Row314BoardOriginalRemaining (Required)
open Row314CommonRank (parent)
open Row314CrossedFloorBatchCriterion (Remaining)
open Row314FloorSourceJointFrontier (Stalled)
open Row314OwnTwoLift (OwnOne)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The two necessary conditions for the original callback to remain unpaid
after applying the floor-source payment theorem at buyer `parent (2*u)`. -/
def MayOwe (u : ℕ) : Prop :=
  OwnOne (parent (2*u)) ∧ Stalled Extra (parent (2*u))

theorem outside {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {u : ℕ} (off : ¬MayOwe u) : Required P u := by
  intro _ cb _ _ below
  have own : OwnOne (parent (2*u)) := cb.elim (fun a => a.2) (fun a => a.1)
  exact Row314FloorSourceJointFrontier.pay (extra := Extra) (fun _ p => Or.inl p)
    inv own (fun stuck => off ⟨own, stuck⟩) below

/-- Any mask containing the screened buyers suffices when tested with the
original guards, exclusions and budget in `Required`. -/
theorem remaining_iff_mask {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (Mask : ℕ → Prop) (covers : ∀ u, MayOwe u → Mask u) :
    Remaining P ↔ ∀ u, Mask u → Required P u := by
  constructor
  · intro previous u _
    exact previous (2*u)
  · intro masked
    have allBuyers (u : ℕ) : Required P u := by
      by_cases owed : MayOwe u
      · exact masked u (covers u owed)
      · exact outside inv owed
    exact (Row314BoardOriginalRemaining.remaining_iff inv).mpr (fun _ _ => allBuyers _)

end CollatzConjecture.Row314BoardGuardScreen
