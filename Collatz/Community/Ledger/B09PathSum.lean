import Collatz.Community.Ledger.B09PathCount
import Collatz.Community.Ledger.B09LiftMoment

namespace CollatzConjecture.B09PathSum
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09PathCount B09PrefixSurvival

theorem twice (C k d s n b i : ℕ) (p : 2^d ≤ C*3^s) :
    test C (k+1) d s (n+b*(2*i)) =
      test C k (d+1) (s+n%2) (shortcutStep n + 3^(n%2)*b*i) := by
  rw [test,ite_eq_left p,B09PathCount.step,
      show (n+b*(2*i))%2=n%2 by rw [show b*(2*i)=2*(b*i) by ring];omega]

theorem sumAll (C d s k a b : ℕ) (odd : b%2=1) :
    (∑ i ∈ range (2^k), test C k d s (a+b*i)) = paths C k d s := by
  induction k generalizing d s a b with
  | zero => simp [paths,test]
  | succ k ih =>
    rw [paths]
    split_ifs with p
    · rw [pow_succ' 2,B09PathCount.pairs]
      have h (x : ℕ) :
          (∑ i ∈ range (2^k), test C (k+1) d s (x+b*(2*i))) =
            paths C k (d+1) (s+x%2) := by
        simp_rw [twice C k d s x b _ p]
        exact ih _ _ _ _ (B09HighCount.odd_product (B09LiftMoment.third _) odd)
      simp_rw [show ∀ i, a+b*(2*i+1)=a+b+b*(2*i) by intro i;ring]
      rw [sum_add_distrib,h a,h (a+b)]
      rcases show a%2=0 ∨ a%2=1 by omega with l|l
      · rw [l,show (a+b)%2=1 by omega,Nat.add_zero s]
      · rw [l,show (a+b)%2=0 by omega,Nat.add_zero s,add_comm]
    · simp [test,p]

theorem cap {C d s k a b : ℕ} (odd : b%2=1) (S : Finset ℕ)
    (sub : ∀ i ∈ S, i<2^k ∧ Pass C d s k (a+b*i)) : S.card ≤ paths C k d s := by
  calc
    _ = ∑ _i ∈ S, (1:ℕ) := by simp
    _ = ∑ i ∈ S, test C k d s (a+b*i) :=
      sum_congr rfl (fun i x => ((spec _ _ _ _ _).mpr (sub i x).2).symm)
    _ ≤ ∑ i ∈ range (2^k), test C k d s (a+b*i) :=
      sum_le_sum_of_subset_of_nonneg (fun i x => mem_range.mpr (sub i x).1) (fun _ _ _ => Nat.zero_le _)
    _ = _ := sumAll C d s k a b odd

theorem tail {C d k a b : ℕ} (odd : b%2=1) (S : Finset ℕ)
    (sub : ∀ i ∈ S, i<2^k ∧ ∀ h, h ≤ d+k → High C h (a+2^d*b*i)) :
    S.card ≤ paths C k d (shortcutOddCount d a) := by
  apply cap (a:=shortcutStep^[d] a)
    (B09HighCount.odd_product (B09LiftMoment.third (shortcutOddCount d a)) odd) S
  intro i x
  refine ⟨(sub i x).1,?_⟩
  intro h l
  have g := (sub i x).2 (d+h) (by omega)
  unfold High at g
  rw [B09LiftMoment.split] at g
  exact g

#print axioms twice
#print axioms sumAll
#print axioms cap
#print axioms tail
end CollatzConjecture.B09PathSum
