import Collatz.Ledger.ShortcutOddCountMoment
namespace CollatzConjecture.OriginalFixedFractionMoment
open Finset
def rare (p n : ℕ) := (range (2^(20*n))).filter fun x=>
  2^(20*n)≤24*p^2*3^shortcutOddCount (20*n) x
private noncomputable abbrev a : ℝ:=1732051/1000000
private noncomputable abbrev c : ℝ:=1414213/1000000

private theorem weight {p n k : ℕ} (large : (2:ℕ)^(20*n)≤24*p^2*3^k) :
    c^(20*n)≤5*p*a^k :=by
  have u:=pow_le_pow_left₀ (by positivity) (by norm_num [c] : c^2≤(2:ℝ)) (20*n)
  have v:=pow_le_pow_left₀ (by positivity) (by norm_num [a] : (3:ℝ)≤a^2) k
  have z : (2:ℝ)^(20*n)≤24*(p:ℝ)^2*3^k :=by exact_mod_cast large
  have lift (x : ℝ) (i j : ℕ) : (x^i)^j=(x^j)^i :=by rw [←pow_mul,Nat.mul_comm,pow_mul]
  rw [lift c 2] at u
  rw [lift a 2] at v
  have combined:=u.trans (z.trans (mul_le_mul_of_nonneg_left v (by positivity)))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [combined,(by positivity : 0≤(p:ℝ)^2*(a^k)^2)]

theorem bound (p n : ℕ) : (rare p n).card≤5*p*2^(19*n) :=by
  have moment : (∑ x∈range (2^(20*n)),a^shortcutOddCount (20*n) x)=(1+a)^(20*n) :=by
    simpa using sum_shortcutOddCount_pow_dyadic a (20*n) 1
  have part : (∑ x∈rare p n,a^shortcutOddCount (20*n) x)≤(1+a)^(20*n) :=by
    rw [←moment]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
  have base : (1+a)^20≤(2:ℝ)^19*c^20 :=by norm_num [a,c]
  have rais:=pow_le_pow_left₀ (by positivity) base n
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at rais
  have count : ((rare p n).card:ℝ)*c^(20*n)≤(5*p*2^(19*n))*c^(20*n) :=by
    calc
      _ = ∑ _v∈rare p n,c^(20*n) :=by simp
      _ ≤ ∑ v∈rare p n,5*p*a^shortcutOddCount (20*n) v :=
        sum_le_sum fun x hx=>weight (mem_filter.mp hx).2
      _ = (5*p)*(∑ v∈rare p n,a^shortcutOddCount (20*n) v) :=(mul_sum ..).symm
      _ ≤ (5*p)*(1+a)^(20*n) :=mul_le_mul_of_nonneg_left part (by positivity)
      _ ≤ _ :=by
        have v:=mul_le_mul_of_nonneg_left rais (by positivity : (0:ℝ)≤5*(p:ℝ))
        simpa only [mul_assoc] using v
  have yes:=le_of_mul_le_mul_right count (by positivity : (0:ℝ)<c^(20*n))
  exact_mod_cast yes
#print axioms bound
end CollatzConjecture.OriginalFixedFractionMoment
