import Collatz.Community.Ledger.FourthCofinalStrict
import Collatz.Community.Ledger.MixedCurrentParentUnion
namespace CollatzConjecture.FourthCofinalReverse
open Function Finset
open FourthCofinalGeometry (gate parent height)
set_option maxRecDepth 48000
set_option maxHeartbeats 3500000

private def scan (d : ℕ) : ℕ→ℕ→Bool
  | 0,x=>decide (d<196609*x)
  | j+1,x=>decide (d<196609*x) && scan d j (shortcutStep x)

private theorem sound (d n x : ℕ) (ok : scan d n x=true) (i : ℕ) (hi : i≤n) :
    d<196609*shortcutStep^[i] x := by
  induction n generalizing x i with
  | zero=>have e : i=0 := by omega
          subst i;exact of_decide_eq_true ok
  | succ n ih=>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
    cases i with
    | zero=>exact of_decide_eq_true head
    | succ i=>simpa only [iterate_succ_apply] using ih _ tail i (by omega)

theorem cap : gate 0<196609*ReverseTypedFrontier.size (parent 0) := by
  let b:=parent 0
  have clock : IndependentParentEndpoints.horizon b=860 := by decide +kernel
  have all : scan (gate 0) 860 b=true := by decide +kernel
  obtain ⟨i,hi,eq⟩:=IndependentParentEndpoints.attains b (IndependentParentEndpoints.horizon b)
  have lower:=sound _ _ _ all i (clock ▸ hi)
  rw [eq] at lower
  exact lower.trans_le (Nat.mul_le_mul_left 196609 (le_max_left ..))

theorem filtered :
    gate 0∈BoundedRepresentativePurchase.cut MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size (parent 0) ∧
    gate 0∉FourthWordPurchase.frontier (parent 0) := by
  obtain ⟨prior,removed⟩:=FourthCofinalStrict.physical 0
  have first : ¬MersenneNamedReceipt.test (parent 0) (gate 0) := by decide +kernel
  have second : ¬AdjacentReversePurchase.test (parent 0) (gate 0) := by decide +kernel
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨prior,first⟩,second⟩,cap⟩,removed⟩

theorem cofinal (N : ℕ) : ∃ t,N<gate t ∧ N<parent t ∧
    gate t∈SingleBottomPrice.frontier (parent t) ∧ gate t∉FourthWordPurchase.frontier (parent t) := by
  have large:=Nat.lt_two_pow_self (n:=N)
  have h : 2^N ≤ 2^height N := Nat.pow_le_pow_right (by decide) (by unfold height;omega)
  have g : N<gate N := by unfold gate FourthCofinalPrefix.D;omega
  refine ⟨N,g,?_,FourthCofinalStrict.physical N⟩
  unfold parent;omega

#print axioms cap
#print axioms filtered
#print axioms cofinal
end CollatzConjecture.FourthCofinalReverse
