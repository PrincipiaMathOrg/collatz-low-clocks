import Collatz.Community.Ledger.OriginalRowZeroJointTemplates
import Collatz.Community.Ledger.OriginalPrimitiveTwoResidual
import Collatz.Community.Ledger.WidePaidSeparation

/-! # One-child and two-successive-child descent inside the original fourth residual

The published rational Subspace Theorem supplies the analytic estimate.
Each of seven source-return words occurs on arbitrarily large genuine
sparse pairs in the historical fourth residual. A second construction
gives two consecutive reductions for which all three labels are still in
that residual, and all three lower trajectories share an affordable value.
-/
namespace CollatzConjecture.OriginalJointDescentFamilies

open Function Filter
open OriginalSinglePairReduction (upper)
open OriginalParentReturnWords (Meet)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open OriginalRowZeroDistinctDefects (Branch chart)
open OriginalRowZeroTemplateCenters (parentCenter)
open OriginalCenteredReturnFamily (members)
open WidePaidEnumeration (count)
local notation "T" => shortcutStep
set_option Elab.async false

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

/-- Each word gives one ordinary equivalence with a strictly smaller
original pair. Both labels can exceed any prescribed bound. -/
theorem every_word (b : Branch) (L : ℕ) : ∃ B C : ℕ,
    L < C ∧ C < B ∧ S B ∧ S C ∧ Residual4 B ∧ Residual4 C ∧ V C < V B ∧
    T^[(chart b).low] B=T^[(chart b).low+(chart b).delay] C ∧
    T^[(chart b).delay] (upper C)=upper B ∧ (Meet B (upper B) ↔ Meet C (upper C)) := by
  obtain ⟨v,h⟩:=(OriginalRowZeroJointTemplates.seven estimate b).2 L
  exact ⟨(chart b).B v,(chart b).C v,h⟩

/-- Two strictly decreasing original ranks and one common lower value,
with all three original parents in the historical residual. -/
theorem consecutive (L : ℕ) : ∃ B C D w : ℕ,
    L < D ∧ D < C ∧ C < B ∧ S B ∧ S C ∧ S D ∧ Residual4 B ∧ Residual4 C ∧ Residual4 D ∧
    V D < V C ∧ V C < V B ∧ T^[45] B=w ∧ T^[56] C=w ∧ T^[67] D=w ∧ 0<w ∧ 196609*w<D ∧
    T^[11] (upper D)=upper C ∧ T^[11] (upper C)=upper B ∧ T^[22] (upper D)=upper B ∧
    (Meet B (upper B) ↔ Meet D (upper D)) := by
  obtain ⟨v,h⟩:=OriginalPrimitiveTwoResidual.cofinal estimate L
  exact ⟨OriginalPrimitiveTwoContacts.B v,OriginalPrimitiveTwoContacts.C v,OriginalPrimitiveTwoContacts.D v,
    OriginalPrimitiveTwoContacts.common v,h⟩

/-- Each limiting fraction uses the complete block of the indicated
construction and its exact number of distinct parents. -/
theorem shares (b : Branch) :
    Tendsto (fun m=>((members (parentCenter b) (OriginalRowZeroJointTemplates.Physical (chart b))
      (OriginalRowZeroJointTemplates.Joint (chart b)) m).card:ℝ)/count m) atTop (nhds 1) ∧
    Tendsto (fun m=>((members OriginalPrimitiveTwoCenter.center OriginalPrimitiveTwoResidual.Physical
      OriginalPrimitiveTwoResidual.Joint m).card:ℝ)/count m) atTop (nhds 1) :=
  ⟨(OriginalRowZeroJointTemplates.seven estimate b).1,OriginalPrimitiveTwoResidual.share estimate⟩

#print axioms every_word
#print axioms consecutive
#print axioms shares
end CollatzConjecture.OriginalJointDescentFamilies
