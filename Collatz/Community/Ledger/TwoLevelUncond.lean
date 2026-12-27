import Mathlib
import Collatz.Community.Ledger.TwoLevelRange
import Collatz.Community.Ledger.TwoLevelKLambda

/-!
# No two-level cycle with `10^10 ≤ K ≤ 10^200`, unconditionally

`TwoLevelRange.no_two_level_cycle_range'` assumes the four `K Λ` bounds of n-87a4d9ef0f;
`TwoLevelKLambda.klam` proves them for every `S` with `3^K < 2^S`, and a cycle has
`3^K < 2^S` (`three_lt_two`: multiply `2^(e i) x (i+1) = 3 x i + 1 > 3 x i` over a period,
with `∑_{i<K} e i = S` from the two-level exponent rule, `sum_e`).
-/

namespace CollatzConjecture.TwoLevelUncond

open Finset

theorem sum_e {K S : ℕ} (hK : 0 < K) {e h : ℕ → ℕ} (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∑ i ∈ range K, e i = S := by
  have key : ∀ n, ∑ i ∈ range n, e i + h n = n * S / K + h 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hm : n * S / K ≤ (n + 1) * S / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ n))
      have := he n
      omega
  have h1 := key K
  have h2 : h K = h 0 := by simpa using hhp 0
  have h3 : K * S / K = S := Nat.mul_div_cancel_left S hK
  omega

theorem three_lt_two {K S : ℕ} (hK : 0 < K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    3 ^ K < 2 ^ S := by
  have hpos : ∀ i, 0 < x i := fun i => by have := hodd i; omega
  have hle : ∀ n, ∏ i ∈ range n, (3 * x i) ≤ ∏ i ∈ range n, (2 ^ (e i) * x (i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ]
      exact Nat.mul_le_mul ih (by rw [hstep n]; omega)
  have hlt : ∏ i ∈ range K, (3 * x i) < ∏ i ∈ range K, (2 ^ (e i) * x (i + 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    rw [hm, prod_range_succ, prod_range_succ]
    have hb : 0 < ∏ i ∈ range m, (2 ^ (e i) * x (i + 1)) :=
      prod_pos (fun i _ => Nat.mul_pos (by positivity) (hpos _))
    have hc : 3 * x m < 2 ^ (e m) * x (m + 1) := by rw [hstep m]; omega
    have h1 := Nat.mul_le_mul_right (3 * x m) (hle m)
    have h2 : (∏ i ∈ range m, (2 ^ (e i) * x (i + 1))) * (3 * x m) <
        (∏ i ∈ range m, (2 ^ (e i) * x (i + 1))) * (2 ^ (e m) * x (m + 1)) := by nlinarith
    exact lt_of_le_of_lt h1 h2
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum,
    sum_e hK hhp he] at hlt
  have hshift : ∏ i ∈ range K, x (i + 1) = ∏ i ∈ range K, x i := by
    have a := prod_range_succ' x K
    have b := prod_range_succ x K
    have c : x K = x 0 := by simpa using hx 0
    rw [c] at b
    have h0 := hpos 0
    have : (∏ i ∈ range K, x (i + 1)) * x 0 = (∏ i ∈ range K, x i) * x 0 := by
      rw [← a, ← b]
    exact Nat.eq_of_mul_eq_mul_right h0 this
  rw [hshift] at hlt
  have hP : 0 < ∏ i ∈ range K, x i := prod_pos (fun i _ => hpos i)
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **No two-level cycle with `10^10 ≤ K ≤ 10^200`** (no hypothesis on `K Λ` or `gcd(S, K)`). -/
theorem no_two_level_cycle {K S : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK1 : 10 ^ 10 ≤ K) (hK2 : K ≤ 10 ^ 200) : False := by
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hK1
  have h32 := three_lt_two hK hx hodd hstep hhp he
  have hΛ : (K : ℝ) * Real.log 3 < S * Real.log 2 := by
    have : ((3 : ℝ)) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
    have := Real.log_lt_log (by positivity) this
    rwa [Real.log_pow, Real.log_pow] at this
  have hkl := TwoLevelKLambda.klam (K := K) (S := S)
    (by unfold TwoLevelKLambda.LO; exact le_of_eq_of_le (by norm_num) hK1)
    (by unfold TwoLevelKLambda.H; exact le_of_le_of_eq hK2 (by norm_num)) hΛ
  apply TwoLevelRange.no_two_level_cycle_range' hx hodd hinj hstep hh hhp he hK1 hK2
  · intro h1
    norm_num at h1
    have hd : TwoLevelKLambda.dK K = 10 := by
      unfold TwoLevelKLambda.dK; split_ifs <;> omega
    rw [hd] at hkl; exact_mod_cast hkl
  · intro h1 h2
    norm_num at h1 h2
    have hd : TwoLevelKLambda.dK K = 17 := by
      unfold TwoLevelKLambda.dK; split_ifs <;> omega
    rw [hd] at hkl; exact_mod_cast hkl
  · intro h1 h2
    norm_num at h1 h2
    have hd : TwoLevelKLambda.dK K = 84 := by
      unfold TwoLevelKLambda.dK; split_ifs <;> omega
    rw [hd] at hkl; exact_mod_cast hkl
  · intro h1
    norm_num at h1
    have hd : TwoLevelKLambda.dK K = 4000 := by
      unfold TwoLevelKLambda.dK; split_ifs <;> omega
    rw [hd] at hkl; exact_mod_cast hkl

end CollatzConjecture.TwoLevelUncond
