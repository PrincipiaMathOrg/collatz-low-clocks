import Mathlib.NumberTheory.ArithmeticFunction.Misc
namespace CollatzConjecture.WalletDivisorGrowth
open Finset
private theorem small_prime {r e p : ℕ} (rp : 0 < r) (two : 2 ≤ p) :
    (e+1)^r ≤ r^r*p^e :=by
  have de:=Nat.div_add_mod e r
  have rem := Nat.mod_lt e rp
  have first : e+1 ≤ r*(e/r+1) :=by rw [Nat.mul_add,Nat.mul_one];omega
  have q := (Nat.lt_two_pow_self (n:=e/r))
  have step : (e+1)^r ≤ (r*2^(e/r))^r :=by
    exact Nat.pow_le_pow_left (first.trans (Nat.mul_le_mul_left r q)) _
  rw [Nat.mul_pow,←Nat.pow_mul] at step
  apply step.trans
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_right (by decide : 0<2) (show e/r*r≤e from Nat.div_mul_le_self ..)).trans
  exact Nat.pow_le_pow_left two _

theorem divisor {n r : ℕ} (np : 0<n) (rp : 0<r) : n.divisors.card^r ≤ (r^r)^(2^r)*n :=by
  classical
  let C (p : ℕ) := if p < 2^r then r^r else 1
  have local_bound (p) (hp : p∈n.primeFactors) :
      (n.factorization p+1)^r ≤ C p*p^(n.factorization p) :=by
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases sm : p < 2^r
    · simpa [C,sm] using small_prime (e:=n.factorization p) rp prime.two_le
    · simp only [C,if_neg sm,one_mul]
      have big : 2^r≤p :=by omega
      calc
        _ ≤ (2^(n.factorization p))^r := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n.factorization p)) _
        _ = (2^r)^(n.factorization p) :=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ :=Nat.pow_le_pow_left big _
  have factors : (∏ p ∈ n.primeFactors,p^(n.factorization p))=n :=
    Nat.prod_factorization_pow_eq_self np.ne'
  have count : (n.primeFactors.filter (fun p=>p < 2^r)).card ≤ 2^r :=by
    apply (Finset.card_range (2^r)).le.trans'
    exact Finset.card_le_card (fun p hp=>Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have controls : (∏ p ∈ n.primeFactors,C p) ≤ (r^r)^(2^r) :=by
    simp only [C,Finset.prod_ite,Finset.prod_const,one_pow,mul_one]
    exact Nat.pow_le_pow_right (Nat.pow_pos rp) count
  rw [Nat.card_divisors np.ne',←Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,(C p*p^(n.factorization p)) :=Finset.prod_le_prod' local_bound
    _ = _ :=Finset.prod_mul_distrib
    _ ≤ _ :=by rw [factors];exact Nat.mul_le_mul_right n controls
#print axioms divisor
end CollatzConjecture.WalletDivisorGrowth
