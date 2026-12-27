import Mathlib.Data.Nat.Size
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

namespace CollatzConjecture.OneFamilySparseSourceTransport

open TriplingOneFamilySparseRequests

def walk : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => walk h (shortcutStep x)

private theorem walk_add (h j x : Nat) : walk (h + j) x = walk h (walk j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (shortcutStep x)

private theorem stays (n h x : Nat) :
    drops n h x = false ↔ ∀ j ≤ h, walk j x = 0 ∨ n ≤ walk j x := by
  induction h generalizing x with
  | zero =>
    simp [drops, walk]
    omega
  | succ h ih =>
    constructor
    · intro good j bound
      have pair : (¬ (0 < x ∧ x < n)) ∧ drops n h (shortcutStep x) = false := by
        simpa [drops] using good
      cases j with
      | zero => change x = 0 ∨ n ≤ x; omega
      | succ j => exact (ih _).mp pair.2 j (by omega)
    · intro good
      have base := good 0 (by omega)
      change x = 0 ∨ n ≤ x at base
      have safe : ¬ (0 < x ∧ x < n) := by omega
      have tail := (ih (shortcutStep x)).mpr (fun j hj => good (j+1) (by omega))
      simp [drops, safe, tail]

/-- Transfer the actual inclusive source survival test across an orbit contact. -/
theorem retained_of_contact {n y p q : Nat}
    (cheaper : y ≤ n) (horizon : Nat.size y + q ≤ Nat.size n + p)
    (initial : ∀ j ≤ p, y ≤ walk j y)
    (contact : walk p y = walk q n) (live : drops n (Nat.size n) n = false) :
    drops y (Nat.size y) y = false := by
  apply (stays ..).mpr
  intro j bound
  by_cases before : j ≤ p
  · exact Or.inr (initial j before)
  · have eq : j = (j - p) + p := by omega
    have same : walk j y = walk ((j-p) + q) n := by
      calc walk j y = walk (j-p) (walk p y) := by conv_lhs => rw [eq, walk_add]
           _ = walk ((j-p) + q) n := by rw [contact, walk_add]
    rw [same]
    exact ((stays ..).mp live ((j-p) + q) (by omega)).imp_right (Nat.le_trans cheaper)

end CollatzConjecture.OneFamilySparseSourceTransport
#print axioms CollatzConjecture.OneFamilySparseSourceTransport.retained_of_contact
