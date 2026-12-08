import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute
import Mathlib

/-! The public interval checker and the original-parent budget checker evaluate
the same six operations on every word. The private walker of the public checker
has lived in two different modules. Resolve the constant from the respective
public definition, then prove equality by induction on the word. -/
namespace CollatzConjecture.TriplingOriginalBudgetBridge

open TriplingAffineRoute

open private walk in TriplingAffineRoute.checkIntervalRoute
open private follow in TriplingOriginalBudgetIntervalRoute.checkBudgetRoute

private theorem bindCongr {α β : Type} {x : Option α} {f g : α → Option β}
    (h : ∀ y, f y = g y) : x.bind f = x.bind g := by
  cases x with | none => rfl | some y => exact h y

private theorem sameWalk (pay : Form → Bool) (z : Form) (w : List ℕ) :
    follow pay z w = walk pay z w := by
  induction w generalizing z with
  | nil => rfl
  | cons op w ih =>
    change Option.bind _ (fun y => follow pay y w) =
      Option.bind _ (fun y => walk pay y w)
    exact bindCongr ih

theorem checkBudgetRoute_eq (a s F den : ℕ) (w : List ℕ) :
    TriplingOriginalBudgetIntervalRoute.checkBudgetRoute a s F den w =
      TriplingAffineRoute.checkIntervalRoute a s F den w := by
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  let pay (x : Form) := light x && small 1 x
  let finish : Option Form → Bool
    | none => false
    | some x => decide (0 < x.1) && small den x
  exact congrArg finish (sameWalk pay (a,s) w)

theorem interval_route_sound_of_budget {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B a s F den : ℕ} {w : List ℕ}
    (pass : TriplingAffineRoute.checkIntervalRoute a s F den w = true) (k : ℕ)
    (budget : F*(a+s*k) ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    ∃ y, 0 < y ∧ den*y < F*(a+s*k) ∧ (P (a+s*k) ↔ P y) :=
  TriplingOriginalBudgetIntervalRoute.interval_route_sound_of_budget hp hw
    ((checkBudgetRoute_eq a s F den w).trans pass) k budget below

#print axioms checkBudgetRoute_eq
#print axioms interval_route_sound_of_budget

end CollatzConjecture.TriplingOriginalBudgetBridge
