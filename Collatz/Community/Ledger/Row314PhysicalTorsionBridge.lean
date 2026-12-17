import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314PhysicalTorsionBridge

open Row314RayFirstFailureCriteria (Goals)

/-- For an arbitrary mark it suffices to check the unguarded physical row
to discharge the original Three Rows obligation. -/
theorem remaining_of_row {P : ℕ → Prop}
    (row : ∀ t : ℕ, ThreeLowPairRank.Q P (82 + 576 * t)) :
    Row314CrossedFloorBatchCriterion.Remaining P := by
  intro h _ callback _ _ _
  let b := Row314CommonRank.parent h
  have hb : b % 576 = 82 := by
    rcases callback with c | c
    · exact c.2.1
    · exact c.1.1
  have e : b = 82 + 576 * (b / 576) := by omega
  change ThreeLowPairRank.Q P b
  exact (congrArg (ThreeLowPairRank.Q P) e).mpr (row (b / 576))

/-- Equality of the two ordinary reaching labels on the entire physical row
is equivalent to both original goals, with their actual rank quantifiers. -/
theorem goals_iff_row :
    Goals ↔ ∀ t : ℕ, ThreeLowPairRank.Q ReachesOne (82 + 576 * t) := by
  constructor
  · intro g t
    have all := Row314RayFirstFailureCriteria.goals_iff.mp g
    change ReachesOne (82 + 576 * t) ↔ ReachesOne (9 * (82 + 576 * t) - 1)
    exact ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩
  · intro row
    obtain ⟨cycle, divergent⟩ :=
      Row314CrossedFloorBatchCriterion.open_steps_iff.mpr (remaining_of_row row)
    exact Row314RayFirstFailureCriteria.goals_iff.mpr (collatz_of_open_steps cycle divergent)

/-- The two charge-one inputs taken at degrees 4N and N, for N = 4b-1,
reach the upper and lower physical endpoints in four and two shortcut steps. -/
theorem charge_one_steps (b : ℕ) (hb : 0 < b) :
    shortcutStep^[4] (4 * (4 * b - 1) + 1) = 9 * b - 1 ∧
    shortcutStep^[2] (4 * b - 1 + 1) = b := by
  have a := shortcutIterate_add_pow 4 13 (b - 1)
  have l := shortcutIterate_add_pow 2 4 (b - 1)
  rw [show shortcutStep^[4] 13 = 8 by decide, show shortcutSlope 4 13 = 9 by decide] at a
  rw [show shortcutStep^[2] 4 = 1 by decide, show shortcutSlope 2 4 = 1 by decide] at l
  simpa only [show 13 + 2^4 * (b - 1) = 4 * (4 * b - 1) + 1 by omega,
    show 8 + 9 * (b - 1) = 9 * b - 1 by omega,
    show 4 + 2^2 * (b - 1) = 4 * b - 1 + 1 by omega,
    show 1 + 1 * (b - 1) = b by omega] using And.intro a l

private theorem along {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (j x : ℕ) : P x ↔ P (shortcutStep^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (inv x).trans (ih (shortcutStep x))

theorem charge_one_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (b : ℕ) (hb : 0 < b) :
    (P (4 * (4 * b - 1) + 1) ↔ P (4 * b - 1 + 1)) ↔ ThreeLowPairRank.Q P b := by
  obtain ⟨ha, hl⟩ := charge_one_steps b hb
  have a := along inv 4 (4 * (4 * b - 1) + 1)
  have l := along inv 2 (4 * b - 1 + 1)
  rw [ha] at a
  rw [hl] at l
  change _ ↔ (P b ↔ P (9 * b - 1))
  exact ⟨fun h => (l.symm.trans (h.symm.trans a)), fun h => a.trans (h.symm.trans l.symm)⟩

/-- The unguarded comparison at physical degrees suffices with just the ordinary mark. -/
theorem goals_iff_charge_one :
    Goals ↔ ∀ t : ℕ, (ReachesOne (4 * (327 + 2304 * t) + 1) ↔
      ReachesOne (327 + 2304 * t + 1)) := by
  rw [goals_iff_row]
  have e (t : ℕ) : 4 * (82 + 576 * t) - 1 = 327 + 2304 * t := by omega
  have p (t : ℕ) := charge_one_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    (82 + 576 * t) (by omega)
  simp_rw [e] at p
  exact ⟨fun h t => (p t).mpr (h t), fun h t => (p t).mp (h t)⟩

end CollatzConjecture.Row314PhysicalTorsionBridge
