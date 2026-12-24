import Collatz.Community.Ledger.B09HighCount

namespace CollatzConjecture.B09LiftMoment
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09PrefixSurvival B09AffineMoment

/-- Positions in the progression a + 2^d*b*i that pass the necessary
odd-count test after d+k steps. -/
def hits (a b C d k : ℕ) :=
  (range (2^k)).filter (fun i => High C (d+k) (a+2^d*b*i))

theorem split (a b i d k : ℕ) :
    shortcutOddCount (d+k) (a+2^d*b*i) =
      shortcutOddCount d a +
        shortcutOddCount k (shortcutStep^[d] a + 3^shortcutOddCount d a*b*i) := by
  rw [mul_assoc (2^d),shortcutOddCount_iterate_add,shortcutOddCount_add_pow,
      shortcutIterate_add_two_pow_mul,mul_assoc]

theorem third (s : ℕ) : 3^s%2=1 := by rw [Nat.pow_mod];simp

theorem weight {C k d a b i : ℕ} (hit : High C (d+k) (a+2^d*b*i))
    {r : ℝ} (p : 0 ≤ r) (g : (C:ℝ)*3^shortcutOddCount d a ≤ r^2*2^d) :
    (Real.sqrt 2)^k ≤
      r*(Real.sqrt 3)^shortcutOddCount k (shortcutStep^[d] a + 3^shortcutOddCount d a*b*i) := by
  let s := shortcutOddCount d a
  let t := shortcutOddCount k (shortcutStep^[d] a + 3^s*b*i)
  unfold High at hit
  rw [split,pow_add,pow_add,←mul_assoc] at hit
  have h : (2:ℝ)^d*2^k ≤ C*3^s*3^t := by exact_mod_cast hit
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm k 2,mul_comm (shortcutOddCount _ _) 2,
      pow_mul,pow_mul,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^d by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_right g (show (0:ℝ) ≤ 3^t by positivity)).trans
    (by dsimp [t,s];exact le_of_eq (by ring)))

theorem count {a b C d k : ℕ} (odd : b%2=1) {r : ℝ}
    (p : 0 ≤ r) (g : (C:ℝ)*3^shortcutOddCount d a ≤ r^2*2^d) :
    ((hits a b C d k).card:ℝ) ≤ r*rho^k := by
  unfold rho
  rw [div_pow,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (Real.sqrt 2)^k)).mpr
  let f i := r*(Real.sqrt 3)^shortcutOddCount k (shortcutStep^[d] a + 3^shortcutOddCount d a*b*i)
  calc
    _ = ∑ _i ∈ hits a b C d k, (Real.sqrt 2)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ hits a b C d k, f i := sum_le_sum (fun i h => weight (mem_filter.mp h).2 p g)
    _ ≤ ∑ i ∈ range (2^k), f i := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun _ _ _ => by unfold f;positivity
    _ = _ := by
      unfold f
      rw [←mul_sum,affine _ _ k (B09HighCount.odd_product (third _) odd)]

theorem early (k : ℕ) : ((range (max 1 k)).card:ℝ) ≤ rho^k := by
  rw [card_range]
  by_cases h : 1 ≤ k
  · rw [max_eq_right h];exact short k
  rw [show k=0 by omega];norm_num

theorem mature {a b i d k : ℕ} (hb : 0<b) (hi : i ∉ range (max 1 k)) :
    d+k ≤ a+2^d*b*i+1 := by
  simp only [mem_range, not_lt, max_le_iff] at hi
  have x := Nat.mul_le_mul_right i (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  have y := Nat.le_mul_of_pos_right d hi.1
  have z := Nat.mul_le_mul_right i (Nat.le_mul_of_pos_right (2^d) hb)
  rw [add_mul,one_mul] at x
  omega

#print axioms split
#print axioms third
#print axioms weight
#print axioms count
#print axioms early
#print axioms mature
end CollatzConjecture.B09LiftMoment
