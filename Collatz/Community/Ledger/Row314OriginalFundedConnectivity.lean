import Collatz.Community.Ledger.TriplingReceiverUnionGraph
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314OriginalFundedConnectivity
open Relation
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

abbrev Rel (b : ℕ) := TriplingReceiverUnionGraph.Edge old b (fun _ => True)
abbrev Connected (b : ℕ) := EqvGen (Rel b)

theorem rel_iff (b x y : ℕ) : Rel b x y ↔
    y = shortcutStep x ∨
      (0 < x ∧ x % 9 = 1 ∧ old x < old b ∧ y = 9*x-1) := by
  simp only [Rel, TriplingReceiverUnionGraph.Edge, true_and]

/-- Specialize the receiver-union theorem to the original price and its original Below. -/
theorem original (b : ℕ) : Connected b b (9*b-1) ↔
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Below old P b → Q P b :=
  (TriplingReceiverUnionGraph.step_iff_connected old b).symm

/-- A disconnected buyer has an explicit counterpredicate, its own funded component. -/
theorem component_counterexample (b : ℕ) (gap : ¬ Connected b b (9*b-1)) :
    (∀ n, Connected b b n ↔ Connected b b (shortcutStep n)) ∧
    Below old (Connected b b) b ∧ ¬ Q (Connected b b) b := by
  have along {x y : ℕ} (edge : Rel b x y) : Connected b b x ↔ Connected b b y := by
    have hop : Connected b x y := EqvGen.rel x y edge
    exact ⟨fun p => EqvGen.trans b x y p hop,
      fun p => EqvGen.trans b y x p (EqvGen.symm x y hop)⟩
  refine ⟨fun n => along ((rel_iff b n _).mpr (.inl rfl)), ?_, ?_⟩
  · intro c cp cu cheaper
    exact along ((rel_iff b c _).mpr (.inr ⟨cp, cu, cheaper, rfl⟩))
  · intro agree
    exact gap (agree.mp (EqvGen.refl b))

#print axioms rel_iff
#print axioms original
#print axioms component_counterexample
end CollatzConjecture.Row314OriginalFundedConnectivity
