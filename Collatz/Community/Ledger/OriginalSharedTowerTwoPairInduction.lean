import Collatz.Community.Ledger.OriginalSharpTowerTwoPairDescent
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Two successive reductions of the ordinary meeting question

Arbitrarily large fourth-residual parents have two strictly smaller sparse
parents with the same ordinary meeting question. Both arms synchronize
at the three explicit clocks in `Aligned`. The middle comparison has its
orientation reversed relative to the first. The last two agree in order.
-/
namespace CollatzConjecture.OriginalSharedTowerTwoPairInduction

open Function
open OriginalSinglePairReduction (upper FromOne)
open OriginalParentReturnWords (Meet)
open OriginalSharpTowerTwoPairDescent (Aligned)
open OriginalSharpTowerObservation (Window)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep
set_option Elab.async false

/-- `D` is below `B/152`. Solving its ordinary meeting question is equivalent
to solving the questions at both larger parents. -/
theorem two_pairs (L : ℕ) : ∃ B>L,∃ C D k, S B ∧ Residual4 B ∧ S C ∧ S D ∧
    D<C ∧ C<B ∧ V D<V C ∧ V C<V B ∧ 114*C<B ∧ B<115*C ∧ 152*D<B ∧ B<153*D ∧
    3*C+298=4*D ∧ Aligned B C D k ∧
    (Meet B (upper B) ↔ Meet C (upper C)) ∧ (Meet C (upper C) ↔ Meet D (upper D)) ∧
    FromOne B D ∧ (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) ∧
    Window 155670 B := by
  have estimate:=WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23
  obtain ⟨B,above,t,k,c,d,rel,paths,fees,bc,cd,done,apart⟩:=
    OriginalSharpTowerTwoPairDescent.cofinal estimate OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds L
  have h:=fees 155670 le_rfl
  have small:=c.scale.1
  exact ⟨B,above,_,_,k,h.sparse,h.residual,c.sparse,d.sparse,d.smaller,by omega,
    d.earlier.2.2,c.earlier.2.2,small,c.scale.2,d.scale.1,d.scale.2,rel,paths,bc,cd,done,apart,h.window⟩

#print axioms two_pairs
end CollatzConjecture.OriginalSharedTowerTwoPairInduction
