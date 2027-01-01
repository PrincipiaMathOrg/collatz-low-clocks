import Collatz.Community.Ledger.Row314WeightedRepresentatives
import Collatz.Community.Ledger.Row314RelaySpan
namespace CollatzConjecture.Row314WeightedPhysicalInventory
open Row314WeightedRepresentatives (EarlierSparse Sparse)
open Row314CommonRank (parent Guard)
open Row314NestedSiblingRule (Base)
open Row314CrossedFloorBatchCriterion (Remaining)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Both ordinary clock offsets are allowed to depend on the buyer. -/
def Port (M b X : ℕ) : Prop := ∃ z i j : ℕ, 0 < z ∧ 196609*z ≤ M*b ∧
  shortcutStep^[i] z=shortcutStep^[j] X
def Pair (M b X : ℕ) : Prop := Port M b X ∧ Port M b (9*X-1)

private theorem rooted {M b X : ℕ} (earlier : EarlierSparse M b) (hit : Port M b X) :
    ReachesOne X := by
  obtain ⟨z,i,j,p,cash,eqn⟩ := hit
  have labels (k y : ℕ) : ReachesOne y ↔ ReachesOne (shortcutStep^[k] y) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant y).trans (ih _)
  exact (labels j X).mpr (eqn ▸ (labels i z).mp (Row314WeightedRepresentatives.root_interval earlier p cash))

/-- A finite catalogue may pay the two raw buyer ports or the two original issuer ports. -/
def Inventory (M : ℕ) : Prop := ∀ u h, Guard h → Base Extra h → h%8=7 →
  Row314CostedPointed.terminal h (parent (2*u)) →
  Pair M (parent (2*u)) (parent h) ∨ Pair M (parent (2*u)) (parent (2*u))

theorem sparse_only {M : ℕ} (pm : 0<M) (menu : Inventory M) (left : Sparse M) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 := by
  apply Row314WeightedRepresentatives.original_interfaces pm _ left
  intro _ _ u _ _ issuer prior
  obtain ⟨h,gd,res,phase,term,_,_⟩ := issuer
  rcases menu u h gd res phase term with paid | paid
  · exact False.elim (Row314RelayCrown.block gd res phase (rooted prior paid.1) (rooted prior paid.2))
  · intro _ _ _ _ _
    exact ⟨fun _ => rooted prior paid.2, fun _ => rooted prior paid.1⟩

#print axioms sparse_only
end CollatzConjecture.Row314WeightedPhysicalInventory
