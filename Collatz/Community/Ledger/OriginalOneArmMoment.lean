import Collatz.Ledger.ShortcutOddCountMoment
namespace CollatzConjecture.OriginalOneArmMoment
open Finset
def rare (H : ℕ) := (range (2^H)).filter fun v=>2^H≤4*3^shortcutOddCount H v

private theorem weight {H k : ℕ} (large : (2:ℕ)^H≤4*3^k) :
    (41/29:ℝ)^H ≤ 2*(26/15:ℝ)^k :=by
  have a:=pow_le_pow_left₀ (by positivity) (by norm_num : (41/29:ℝ)^2≤2) H
  have b:=pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ)≤(26/15:ℝ)^2) k
  have c : (2:ℝ)^H ≤ 4*3^k :=by exact_mod_cast large
  rw [←pow_mul,Nat.mul_comm,pow_mul] at a b
  have both:=a.trans (c.trans (mul_le_mul_of_nonneg_left b (by norm_num)))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [both]

theorem bound (H : ℕ) : 15^H*(rare H).card≤2*29^H :=by
  let a : ℝ :=26/15
  let c : ℝ :=41/29
  have moment : (∑ v∈range (2^H),a^shortcutOddCount H v)=(1+a)^H :=by
    simpa using sum_shortcutOddCount_pow_dyadic a H 1
  have part : (∑ v∈rare H,a^shortcutOddCount H v)≤(1+a)^H :=by
    rw [←moment]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by dsimp [a];positivity)
  have price : ((rare H).card : ℝ)*c^H ≤ 2*(1+a)^H :=by
    calc
      _ = ∑ _v∈rare H,c^H :=by simp
      _ ≤ ∑ v∈rare H,2*a^shortcutOddCount H v :=sum_le_sum fun v hv=>weight (mem_filter.mp hv).2
      _ = 2*(∑ v∈rare H,a^shortcutOddCount H v) :=(mul_sum ..).symm
      _ ≤ _ :=mul_le_mul_of_nonneg_left part (by norm_num)
  have money:=mul_le_mul_of_nonneg_right price (by positivity : (0:ℝ)≤15^H)
  have eq : (1+a)*15=29*c :=by norm_num [a,c]
  rw [mul_assoc,mul_assoc,←mul_pow,←mul_pow,eq,mul_pow] at money
  have cp : 0<c^H :=by dsimp [c];positivity
  have scaled : ((rare H).card:ℝ)*15^H*c^H ≤ (2*29^H)*c^H :=by
    rw [mul_pow (29:ℝ) c] at money
    nlinarith only [money]
  have endp:=le_of_mul_le_mul_right scaled cp
  rw [Nat.mul_comm (15^H)]
  exact_mod_cast endp
#print axioms bound
end CollatzConjecture.OriginalOneArmMoment
