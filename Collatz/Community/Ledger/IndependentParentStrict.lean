import Collatz.Community.Ledger.IndependentParentFrontier
import Collatz.Community.Ledger.MixedSecondPhysical

namespace CollatzConjecture.IndependentParentStrict
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Menu frontier)
open MixedNamedEvenHelper (B c)
open MixedSecondTrajectory (d)

def witness (t : ℕ) := d (t+2)

private theorem size_fails (t : ℕ) : ScaledResidualRecursion.smaller (d t)=false := by
  apply Bool.eq_false_iff.mpr
  intro passed
  obtain ⟨yes,_⟩:=Bool.and_eq_true_iff.mp passed
  obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp yes
  obtain ⟨px,smaller⟩:=of_decide_eq_true ok
  have lim:=List.mem_range.mp mem
  have cost:=(MixedSecondTrajectory.residual t j (by omega)).2.1
  have named:=MixedSecondTrajectory.named t
  have inside : 10+288*(shortcutStep^[9] (c t))<196609*shortcutStep^[j] (d t) := by omega
  have bound:=((ExactEvenGatePrice.maximum px).2 (shortcutStep^[9] (c t))).mp inside
  omega

theorem previous (t : ℕ) : witness t∈ScaledResidualRecursion.frontier (B t) := by
  obtain ⟨_,old⟩:=IndependentParentEndpoints.displaced t
  have ch:=MixedPhysicalMember.chart t
  unfold HeightThreeNormalForm.source at ch
  have clk : ScaledOuterTrajectories.clock (B t)=4 := by
    unfold ScaledOuterTrajectories.clock;exact ite_eq_right (by omega)
  have limit : d (t+2)<196609*ScaledOuterTrajectories.top (B t) := by
    unfold ScaledOuterTrajectories.top;rw [clk];exact old
  have increasing : B t ≤ B (t+2) := by
    have h : MixedNamedEvenHelper.a t ≤ MixedNamedEvenHelper.a (t+2) := by unfold MixedNamedEvenHelper.a;omega
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h) _
  have high:=MixedSecondPhysical.ascending (t+2)
  have price : W (B t)≤W (B (t+2)) := by
    rw [MixedPhysicalMember.price,MixedPhysicalMember.price];omega
  have remain:=MixedPhysicalMember.membership (by have:=MixedSecondPhysical.phase (t+2);omega :
    d (t+2)%288=10) limit (price.trans (high.2.2.1.trans high.2.2.2).le) (MixedSecondPhysical.paid_false _)
  exact mem_filter.mpr ⟨remain.2,size_fails _⟩

theorem removed {F : Menu} (t : ℕ) : witness t∉frontier F (B t) := by
  intro mem
  have short:=(mem_filter.mp mem).2
  exact (Nat.not_lt_of_ge (IndependentParentEndpoints.displaced t).1) short

/-- Any pointwise refinement that only removes 298 mod 3456 still contains
the displaced member before the independent interval optimization. -/
theorem strict {F : Menu} (keep : ∀ b n,n∈ScaledResidualRecursion.frontier b →
    n%3456≠298 → n∈F b) (t : ℕ) : frontier F (B t) ⊂ F (B t) := by
  apply (Finset.ssubset_iff_of_subset (IndependentParentFrontier.subset F (B t))).mpr
  have row : witness t%3456=2026 := MixedSecondPhysical.phase _
  exact ⟨witness t,keep (B t) (witness t) (previous t) (by omega),removed t⟩

#print axioms previous
#print axioms removed
#print axioms strict
end CollatzConjecture.IndependentParentStrict
