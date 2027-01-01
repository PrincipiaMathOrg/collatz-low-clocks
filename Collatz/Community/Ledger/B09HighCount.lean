import Collatz.Community.Ledger.B09AffineMoment
import Collatz.Community.Ledger.B09PrefixSurvival

namespace CollatzConjecture.B09HighCount
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09AffineMoment B09PrefixSurvival

def hits (a b C k : ℕ) := (range (2^k)).filter (fun i => High C k (a+b*i))

theorem unit {C k n : ℕ} (h : High C k n) {r : ℝ} (p : 0 ≤ r) (g : (C:ℝ) ≤ r^2) :
    (Real.sqrt 2)^k ≤ r*(Real.sqrt 3)^shortcutOddCount k n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm k 2,mul_comm (shortcutOddCount k n) 2,
      pow_mul,pow_mul,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  have hh : (2:ℝ)^k ≤ C*(3:ℝ)^shortcutOddCount k n := by unfold High at h;exact_mod_cast h
  exact le_trans hh (by gcongr)

/-- A high odd-count requirement survives at most this often in a full odd progression. -/
theorem count {a b C k : ℕ} (odd : b%2=1) {r : ℝ} (p : 0 ≤ r) (g : (C:ℝ) ≤ r^2) :
    ((hits a b C k).card:ℝ) ≤ r*rho^k := by
  unfold rho
  rw [div_pow,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (Real.sqrt 2)^k)).mpr
  calc
    _ = ∑ _i ∈ hits a b C k, (Real.sqrt 2)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ hits a b C k, r * (Real.sqrt 3)^shortcutOddCount k (a+b*i) := by
      exact sum_le_sum (fun i h => unit (mem_filter.mp h).2 p g)
    _ ≤ ∑ i ∈ range (2^k), r * (Real.sqrt 3)^shortcutOddCount k (a+b*i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun _ _ _ => by positivity
    _ = _ := by rw [←mul_sum,affine a b k odd]

theorem union {S T : Finset ℕ} {r s : ℝ} (u : (S.card:ℝ) ≤ r) (v : (T.card:ℝ) ≤ s) :
    ((S ∪ T).card:ℝ) ≤ r+s := by
  have h : ((S ∪ T).card:ℝ) ≤ S.card+(T.card:ℝ) := by exact_mod_cast card_union_le S T
  exact le_trans h (add_le_add u v)

theorem odd_product {a b : ℕ} (ha : a%2=1) (hb : b%2=1) : a*b%2=1 := by
  rw [Nat.mul_mod,ha,hb]

#print axioms unit
#print axioms count
#print axioms union
#print axioms odd_product
end CollatzConjecture.B09HighCount
