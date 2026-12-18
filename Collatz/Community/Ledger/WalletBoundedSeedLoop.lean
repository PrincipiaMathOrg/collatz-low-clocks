import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.WalletBoundedSeedLoop
open ThreeGradeLadder (oddc step_even_add step_odd_add)
open Row314SeedContraction (Loop)
open Row314CommonRank (parent)
local notation "T" =>shortcutStep

theorem run (k : ℕ) : ∀ c t : ℕ, T^[k] (c+2^k*t)=T^[k] c+3^(oddc k c)*t :=by
  induction k with
  | zero =>intro c t;simp [oddc]
  | succ k ih =>
    intro c t
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    rw [show c+2^(k+1)*t=c+2*(2^k*t) by ring]
    rcases Nat.mod_two_eq_zero_or_one c with h|h
    · rw [step_even_add _ _ h,ih];simp [oddc,h]
    · rw [step_odd_add _ _ h,show 3*(2^k*t)=2^k*(3*t) by ring,ih]
      simp only [oddc,h,ite_true,pow_add];ring

theorem loop {j k o b : ℕ} (same : Loop j k o b) (t : ℕ) :
    T^[j+k] (b+2^(j+k)*t)=T^[j] (b+2^j*(3^o*t)) :=by
  rw [run,run,same.1,same.2,pow_add];ring

theorem upper {a j k o t : ℕ} (cycle : Loop j k o (9*parent a-1)) :
    T^[j+k] (9*parent (a+2^(j+k)*t)-1)=T^[j] (9*parent (a+2^j*(3^o*t))-1) :=by
  have lift (x : ℕ) : 9*parent (a+x)-1=(9*parent a-1)+2592*x :=by unfold parent;omega
  rw [lift,lift,show 2592*(2^(j+k)*t)=2^(j+k)*(2592*t) by ring,
    show 2592*(2^j*(3^o*t))=2^j*(3^o*(2592*t)) by ring]
  exact loop cycle _

#print axioms upper
end CollatzConjecture.WalletBoundedSeedLoop
