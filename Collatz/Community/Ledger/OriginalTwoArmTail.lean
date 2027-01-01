import Collatz.Ledger.ShortcutOddCountMoment
namespace CollatzConjecture.OriginalTwoArmTail
open Finset
def rare (n : ℕ) := (range (2^(29*n))).filter fun x=>2^(29*n)≤24*2^n*3^shortcutOddCount (29*n) x
private noncomputable abbrev a : ℝ:=194/125
private noncomputable abbrev c : ℝ:=2639/2000
private noncomputable abbrev d : ℝ:=33/25
private theorem weight {n k : ℕ} (large : (2:ℕ)^(29*n)≤24*2^n*3^k) :
    c^(29*n)≤4*d^n*a^k :=by
  have u:=pow_le_pow_left₀ (by positivity) (by norm_num [c] : c^5≤(2:ℝ)^2) (29*n)
  have v:=pow_le_pow_left₀ (by positivity) (by norm_num [a] : (3:ℝ)^2≤a^5) k
  have w:=pow_le_pow_left₀ (by positivity) (by norm_num [d] : (2:ℝ)^2≤d^5) n
  have l : (2:ℝ)^(29*n)≤24*2^n*3^k :=by exact_mod_cast large
  have sq:=pow_le_pow_left₀ (by positivity) l 2
  have lift (x : ℝ) (i j : ℕ) : (x^i)^j=(x^j)^i :=by rw [←pow_mul,Nat.mul_comm,pow_mul]
  rw [lift c 5,lift 2 2] at u
  rw [lift 3 2,lift a 5] at v
  rw [lift 2 2,lift d 5] at w
  have mult:=mul_le_mul w v (by positivity) (by positivity)
  have last : (c^(29*n))^5≤(4*d^n*a^k)^5 :=by
    rw [mul_pow,mul_pow] at sq ⊢
    have :=u.trans sq
    nlinarith only [this,mult,(by positivity : 0≤(d^n)^5*(a^k)^5)]
  exact le_of_not_gt fun no=>(pow_lt_pow_left₀ no (by positivity) (by decide : 5≠0)).not_ge last

theorem bound (n : ℕ) : (rare n).card≤4*2^(28*n) :=by
  have moment : (∑ x∈range (2^(29*n)),a^shortcutOddCount (29*n) x)=(1+a)^(29*n) :=by
    simpa using sum_shortcutOddCount_pow_dyadic a (29*n) 1
  have part : (∑ x∈rare n,a^shortcutOddCount (29*n) x)≤(1+a)^(29*n) :=by
    rw [←moment]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>by dsimp [a];positivity)
  have arith : d*(1+a)^29≤(2:ℝ)^28*c^29 :=by norm_num [a,c,d]
  have raised:=pow_le_pow_left₀ (by positivity) arith n
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul] at raised
  have count : ((rare n).card:ℝ)*c^(29*n)≤(4*2^(28*n))*c^(29*n) :=by
    calc
      _ = ∑ _v∈rare n,c^(29*n) :=by simp
      _ ≤ ∑ v∈rare n,4*d^n*a^shortcutOddCount (29*n) v :=
        sum_le_sum fun x hx=>weight (mem_filter.mp hx).2
      _ = (4*d^n)*(∑ v∈rare n,a^shortcutOddCount (29*n) v) :=(mul_sum ..).symm
      _ ≤ (4*d^n)*(1+a)^(29*n) :=mul_le_mul_of_nonneg_left part (by positivity)
      _ ≤ _ :=by nlinarith only [raised]
  have yes:=le_of_mul_le_mul_right count (by positivity : (0:ℝ)<c^(29*n))
  exact_mod_cast yes
#print axioms bound
end CollatzConjecture.OriginalTwoArmTail
