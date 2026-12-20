import Collatz.Ledger.ShortcutOddCountMoment
namespace CollatzConjecture.OriginalNearEntropyMoment
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 5000
def rare (p H : ℕ) :=(range (2^H)).filter fun x=>2^H≤24*p^2*3^shortcutOddCount H x
private noncomputable abbrev a : ℝ:=171006535/100000000
private noncomputable abbrev c : ℝ:=140286102/100000000
private theorem commute (x : ℝ) (i j : ℕ) : (x^i)^j=(x^j)^i :=by rw [←pow_mul,Nat.mul_comm,pow_mul]

private theorem weight {p k H : ℕ} (positive : 0<p) (large : (2:ℕ)^H≤24*p^2*3^k) :
    c^H≤5*p*a^k :=by
  have u:=pow_le_pow_left₀ (by positivity) (by norm_num [c] : c^43≤(2:ℝ)^21) H
  have v:=pow_le_pow_left₀ (by positivity) (by norm_num [a] : (3:ℝ)^21≤a^43) k
  rw [commute c 43,commute 2 21] at u
  rw [commute a 43,commute 3 21] at v
  have z : (2:ℝ)^H≤24*(p:ℝ)^2*3^k :=by exact_mod_cast large
  have scaled:=pow_le_pow_left₀ (by positivity) z 21
  have hp : 1≤(p:ℝ) :=by exact_mod_cast positive
  have pr : (p:ℝ)^42≤(p:ℝ)^43 :=pow_le_pow_right₀ hp (by decide)
  have cost : (24:ℝ)^21*(p:ℝ)^42≤5^43*p^43 :=mul_le_mul (by norm_num) pr (by positivity) (by positivity)
  have endval : (c^H)^43≤(5*p*a^k)^43 :=calc
    _ ≤ ((2:ℝ)^H)^21 :=u
    _ ≤ (24*(p:ℝ)^2*3^k)^21 :=scaled
    _ = (24^21*p^42)*((3:ℝ)^k)^21 :=by rw [mul_pow,mul_pow,←pow_mul]
    _ ≤ (5^43*p^43)*(a^k)^43 :=mul_le_mul cost v (by positivity) (by positivity)
    _ = _ :=by rw [mul_pow,mul_pow]
  exact le_of_pow_le_pow_left₀ (by decide : 43≠0) (by positivity) endval

/-- A rational moment certificate with exponent 1101/1159 = 0.949956859... . -/
theorem bound (p n : ℕ) (positive : 0<p) : (rare p (1159*n)).card≤5*p*2^(1101*n) :=by
  let H:=1159*n
  have moment : (∑ x∈range (2^H),a^shortcutOddCount H x)=(1+a)^H :=by
    simpa using sum_shortcutOddCount_pow_dyadic a H 1
  have part : (∑ x∈rare p H,a^shortcutOddCount H x)≤(1+a)^H :=by
    rw [←moment];exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
  have base : (1+a)^1159≤(2:ℝ)^1101*c^1159 :=by norm_num [a,c]
  have rais:=pow_le_pow_left₀ (by positivity) base n
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at rais
  have count : ((rare p H).card:ℝ)*c^H≤(5*p*2^(1101*n))*c^H :=by
    calc
      _ = ∑ _v∈rare p H,c^H :=by simp
      _ ≤ ∑ v∈rare p H,5*p*a^shortcutOddCount H v :=
        sum_le_sum fun x hx=>weight positive (mem_filter.mp hx).2
      _ = (5*p)*(∑ v∈rare p H,a^shortcutOddCount H v) :=(mul_sum ..).symm
      _ ≤ (5*p)*(1+a)^H :=mul_le_mul_of_nonneg_left part (by positivity)
      _ ≤ _ :=by
        have e:=mul_le_mul_of_nonneg_left rais (by positivity : (0:ℝ)≤5*(p:ℝ))
        simpa only [H,mul_assoc] using e
  have yes:=le_of_mul_le_mul_right count (by positivity : (0:ℝ)<c^H)
  exact_mod_cast yes
#print axioms bound
end CollatzConjecture.OriginalNearEntropyMoment
