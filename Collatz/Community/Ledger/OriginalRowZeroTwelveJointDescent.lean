import Collatz.Community.Ledger.OriginalRowZeroTwelveResidualDensity
import Collatz.Community.Ledger.WidePaidSeparation

/-! # Direct descent with both original pairs inside the fourth residual

The published rational two-prime estimate discharges the only arithmetic
premise of the translated-block count. Both the parent and its smaller
child can be arbitrarily large. The certified share tends to one inside
these particular complete blocks.
-/
namespace CollatzConjecture.OriginalRowZeroTwelveJointDescent

open Function Filter Finset
open OriginalRowZeroTwelveReturn (B C)
open OriginalRowZeroTwelvePaired (paid Reduction)
open OriginalRowZeroTwelveResidualDensity (Good exceptions)
open OriginalSinglePairReduction (upper)
open OriginalParentReturnWords (Meet)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open WidePaidEnumeration (count)
local notation "T" => shortcutStep

private theorem arithmetic : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

noncomputable def successes (m : ℕ) : Finset ℕ := by
  classical
  exact range (count m) \ exceptions m

theorem mem_successes {m t : ℕ} : t∈successes m ↔ t<count m ∧ Good m t := by
  classical
  simp [successes,exceptions] <;> tauto

private theorem partition (m : ℕ) : (successes m).card+(exceptions m).card=count m := by
  classical
  have sub : exceptions m⊆range (count m) := Finset.filter_subset _ _
  change ((range (count m)) \ (exceptions m)).card+(exceptions m).card=count m
  rw [Finset.card_sdiff_add_card_eq_card sub,Finset.card_range]

/-- The denominator is the exact number of indices in the constructed
physical block. Every success provides a jointly sparse, jointly
fourth-residual, strictly descending original-pair comparison. -/
theorem share : Tendsto (fun m=>((successes m).card:ℝ)/count m) atTop (nhds 1) := by
  apply WidePaidVanishing.fraction_tends_one (fun m=>by have := partition m;omega)
  · filter_upwards [eventually_ge_atTop (4:ℕ)] with m hm
    exact (by positivity : 0<(2:ℕ)^(200*m)).trans_le (WidePaidEnumeration.count_lower hm)
  · intro K
    filter_upwards [OriginalRowZeroTwelveResidualDensity.scaled arithmetic K] with m small
    have eqn := partition m
    rwa [show count m-(successes m).card=(exceptions m).card by omega]

/-- Exact ordinary meetings and the strict original rank at cofinal
members of the historical fourth residual on both sides. -/
theorem cofinal (L : ℕ) : ∃ v, let u:=paid v
    L<C u ∧ L<B u ∧ S (B u) ∧ S (C u) ∧ Residual4 (B u) ∧ Residual4 (C u) ∧
      V (C u)<V (B u) ∧ T^[56] (B u)=T^[67] (C u) ∧ T^[11] (upper (C u))=upper (B u) ∧
      (Meet (B u) (upper (B u)) ↔ Meet (C u) (upper (C u))) := by
  obtain ⟨v,lc,lb,h,rb,rc⟩:=OriginalRowZeroTwelveResidualDensity.cofinal arithmetic L
  obtain ⟨lo,hi⟩:=OriginalRowZeroTwelvePaired.paid_clock v
  exact ⟨v,lc,lb,h.parent_sparse,h.child_sparse,rb,rc,h.rank,lo.trans hi.symm,h.upper_return,h.meeting⟩

/-- Removing the entire directly descending paid family preserves the
remaining original induction task, at any chosen residual predicate. -/
theorem restrict_step (R : ℕ→Prop) : OneFamilyResidual.StepOn R ↔
    OneFamilyResidual.StepOn (fun x=>R x ∧ ¬∃ v, B (paid v)=x ∧ Reduction (paid v)) := by
  constructor
  · intro all P inv x pos sparse state below
    exact all P inv x pos sparse state.1 below
  · intro rest P inv x pos sparse state below
    by_cases removed : ∃ v, B (paid v)=x ∧ Reduction (paid v)
    · obtain ⟨v,rfl,h⟩:=removed
      exact h.callback inv below
    · exact rest P inv x pos sparse ⟨state,removed⟩ below

#print axioms share
#print axioms cofinal
#print axioms restrict_step
end CollatzConjecture.OriginalRowZeroTwelveJointDescent
