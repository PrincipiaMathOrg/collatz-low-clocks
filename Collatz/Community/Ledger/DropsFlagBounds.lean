import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
Public copies of the two `drops` flag lemmas that are `private` in
`BalancedTailTransplant`: `drops a f z = false` holds exactly when every
iterate `shortcutStep^[i] z` with `i ≤ f` stays at least `a` (for `0 < z`).
Other ledger files (e.g. the row-12210 variable meeting family) can import
these instead of the private ones.
-/

namespace CollatzConjecture.DropsFlagBounds
open Function TriplingOneFamilySparseRequests

/-- One shortcut step at most halves its input. -/
theorem one_halving (x : ℕ) : x ≤ 2*shortcutStep x := by
  simp only [shortcutStep,Nat.even_iff]
  split <;> omega

theorem no_drop_of_bound {a z f : ℕ} (stay : ∀ i ≤ f, a ≤ shortcutStep^[i] z) :
    drops a f z=false := by
  induction f generalizing z with
  | zero =>
    have b : a ≤ z := stay 0 (by omega)
    simp only [drops, decide_eq_false_iff_not]
    omega
  | succ f ih =>
    have b : a ≤ z := stay 0 (by omega)
    have h0 : ¬(0 < z ∧ z < a) := by omega
    simp only [drops,decide_eq_false h0,Bool.false_or]
    apply ih
    intro i h
    exact stay (i+1) (by omega)

theorem bound_of_no_drop {a z f : ℕ} (positive : 0 < z) (live : drops a f z=false) :
    ∀ i ≤ f, a ≤ shortcutStep^[i] z := by
  induction f generalizing z with
  | zero =>
    intro i hi
    have iz : i=0:=by omega
    subst i
    simp only [drops,decide_eq_false_iff_not] at live
    change a ≤ z
    omega
  | succ f ih =>
    simp only [drops,Bool.or_eq_false_iff,decide_eq_false_iff_not] at live
    intro i hi
    cases i with
    | zero => change a ≤ z; omega
    | succ i =>
      have pos : 0 < shortcutStep z := by have:=one_halving z; omega
      exact ih pos live.2 i (by omega)

theorem no_drop_iff_bound {a z f : ℕ} (positive : 0 < z) :
    drops a f z=false ↔ ∀ i ≤ f, a ≤ shortcutStep^[i] z :=
  ⟨bound_of_no_drop positive, no_drop_of_bound⟩

end CollatzConjecture.DropsFlagBounds
