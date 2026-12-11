import Collatz.Community.Ledger.SignedSevenParent
import Collatz.Community.Ledger.FourthCofinalReverse
namespace CollatzConjecture.SignedSevenReverse
open Function Finset
open FourthCofinalGeometry (gate parent)
open private scan sound from Collatz.Community.Ledger.FourthCofinalReverse
set_option maxHeartbeats 9000000
set_option maxRecDepth 128000

private theorem small (t : Fin 14) : scan (gate t.val) (max 768 (parent t.val).log2) (parent t.val)=true := by
  revert t;decide +kernel

theorem cap (t : ℕ) : gate t<196609*ReverseTypedFrontier.size (parent t) := by
  let b:=parent t
  obtain ⟨i,hi,eq⟩:=IndependentParentEndpoints.attains b (IndependentParentEndpoints.horizon b)
  change i≤ max 768 (parent t).log2 at hi
  have f : gate t<196609*shortcutStep^[i] b := by
    by_cases late : 14≤t
    · exact SignedSevenParent.lower t i late hi
    exact sound _ _ _ (small ⟨t,by omega⟩) i hi
  rw [eq] at f
  exact f.trans_le (Nat.mul_le_mul_left 196609 (le_max_left ..))

private theorem unlike (t s : ℕ) : parent t≠MixedNamedEvenHelper.B (9*s) := by
  intro eq
  have lot:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4≤MixedNamedEvenHelper.a (9*s) by unfold MixedNamedEvenHelper.a;omega)
  have hp:=show MixedNamedEvenHelper.a (9*s)=1+(769+54*s) by unfold MixedNamedEvenHelper.a;omega
  unfold MixedNamedEvenHelper.B parent at eq
  rw [hp,pow_add] at lot eq
  omega

theorem filtered (t : ℕ) : gate t∈BoundedRepresentativePurchase.cut MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size (parent t) ∧
    gate t∉FourthWordPurchase.frontier (parent t) := by
  obtain ⟨prior,removed⟩:=FourthCofinalStrict.physical t
  have first : ¬MersenneNamedReceipt.test (parent t) (gate t) := fun h=>unlike t _ h.1
  have second : ¬AdjacentReversePurchase.test (parent t) (gate t) := fun h=>unlike t _ h.1
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨prior,first⟩,second⟩,cap t⟩,removed⟩

#print axioms cap
#print axioms filtered
end CollatzConjecture.SignedSevenReverse
