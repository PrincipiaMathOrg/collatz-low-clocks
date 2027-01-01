import Mathlib
import Collatz.Community.Ledger.CycleLevelCount
import Collatz.Community.Ledger.TwoLevelNarrowMin

/-!
# Level count of a cycle from its minimum and ratio

`lam_gen`: for a cycle whose odd points are all `≥ m`, with `K ≤ 3m` and
`r · 3m < 2^L (3m - K)`, we get `r 2^S < 2^L 3^K`. This uses `2^S ∏ x = ∏ (3x+1)` and the
Bernoulli bound `(3m+1)^K (3m-K) ≤ (3m)^(K+1)`.

`levels_of_min_ratio`: together with `CycleLevelCount.levels_of_ratio`, a cycle with
`x i ≤ r x j`, `r ≤ 2^L`, `x i ≥ m` and `r · 3m < 2^L (3m-K)` follows an `L`-level template.
-/

namespace CollatzConjecture.CycleLevelCountMin

open Finset

theorem lam_gen {K S m r L : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S) (hm : ∀ i, m ≤ x i) (hK3 : K ≤ 3 * m) (hr : r * (3 * m) < 2 ^ L * (3 * m - K)) :
    r * 2 ^ S < 2 ^ L * 3 ^ K := by
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hr
    · exact h
  have xpos : ∀ i, 0 < x i := fun i => lt_of_lt_of_le mpos (hm i)
  -- `2^S ∏ x = ∏ (3x+1)`
  have hshift : ∏ i ∈ range K, x (i + 1) = ∏ i ∈ range K, x i := by
    have a := prod_range_succ' x K
    have b := prod_range_succ x K
    rw [show x K = x 0 by simpa using hx 0] at b
    rw [a] at b
    exact Nat.eq_of_mul_eq_mul_right (xpos 0) b
  have hP : 2 ^ S * ∏ i ∈ range K, x i = ∏ i ∈ range K, (3 * x i + 1) := by
    rw [← hS, ← prod_pow_eq_pow_sum, ← hshift, ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => hstep i)
  -- factorwise `(3x+1)(3m) ≤ (3m+1)(3x)`
  have hF : (∏ i ∈ range K, (3 * x i + 1)) * (3 * m) ^ K
      ≤ (3 * m + 1) ^ K * ∏ i ∈ range K, (3 * x i) := by
    calc (∏ i ∈ range K, (3 * x i + 1)) * (3 * m) ^ K
        = ∏ i ∈ range K, ((3 * x i + 1) * (3 * m)) := by
          rw [prod_mul_distrib (f := fun i => 3 * x i + 1) (g := fun _ => 3 * m), prod_const,
            card_range]
      _ ≤ ∏ i ∈ range K, ((3 * m + 1) * (3 * x i)) :=
          prod_le_prod' (fun i _ => by have := hm i; nlinarith)
      _ = (3 * m + 1) ^ K * ∏ i ∈ range K, (3 * x i) := by
          rw [prod_mul_distrib (f := fun _ => 3 * m + 1) (g := fun i => 3 * x i), prod_const,
            card_range]
  have h3 : ∏ i ∈ range K, (3 * x i) = 3 ^ K * ∏ i ∈ range K, x i := by
    rw [prod_mul_distrib, prod_const, card_range]
  have hB := TwoLevelNarrowMin.bern m K hK3
  have hPx : 0 < ∏ i ∈ range K, x i := prod_pos (fun i _ => xpos i)
  have h3m : 0 < (3 * m) ^ K := by positivity
  have hd : 0 < 3 * m - K := by
    rcases Nat.eq_zero_or_pos (3 * m - K) with h | h
    · rw [h] at hr; simp at hr
    · exact h
  -- `r (3m+1)^K < 2^L (3m)^K`
  have hC : r * (3 * m + 1) ^ K < 2 ^ L * (3 * m) ^ K := by
    have : r * ((3 * m + 1) ^ K * (3 * m - K)) < 2 ^ L * (3 * m) ^ K * (3 * m - K) := by
      calc r * ((3 * m + 1) ^ K * (3 * m - K)) ≤ r * (3 * m) ^ (K + 1) :=
            Nat.mul_le_mul_left _ hB
        _ = (3 * m) ^ K * (r * (3 * m)) := by ring
        _ < (3 * m) ^ K * (2 ^ L * (3 * m - K)) := by
            apply Nat.mul_lt_mul_of_pos_left hr h3m
        _ = 2 ^ L * (3 * m) ^ K * (3 * m - K) := by ring
    have h' : (r * (3 * m + 1) ^ K) * (3 * m - K) < (2 ^ L * (3 * m) ^ K) * (3 * m - K) := by
      linarith [this]
    exact Nat.lt_of_mul_lt_mul_right h'
  -- combine
  generalize hPd : ∏ i ∈ range K, x i = P at hP hPx h3
  generalize hQd : (3 * m) ^ K = Q at hC h3m hF
  have key : (r * 2 ^ S) * (P * Q) < (2 ^ L * 3 ^ K) * (P * Q) := by
    calc (r * 2 ^ S) * (P * Q) = r * ((2 ^ S * P) * Q) := by ring
      _ = r * ((∏ i ∈ range K, (3 * x i + 1)) * Q) := by rw [hP]
      _ ≤ r * ((3 * m + 1) ^ K * (3 ^ K * P)) := by
          rw [← h3]; exact Nat.mul_le_mul_left _ hF
      _ = (r * (3 * m + 1) ^ K) * (3 ^ K * P) := by ring
      _ < (2 ^ L * Q) * (3 ^ K * P) :=
          Nat.mul_lt_mul_of_pos_right hC (by positivity)
      _ = (2 ^ L * 3 ^ K) * (P * Q) := by ring
  exact Nat.lt_of_mul_lt_mul_right key

/-- **Level count from the minimum and the ratio.** -/
theorem levels_of_min_ratio {K S m r L : ℕ} {x e : ℕ → ℕ} (hK : 0 < K)
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S)
    (hratio : ∀ i j, x i ≤ r * x j) (hrL : r ≤ 2 ^ L) (hL : 1 ≤ L)
    (hm : ∀ i, m ≤ x i) (hK3 : K ≤ 3 * m) (hr : r * (3 * m) < 2 ^ L * (3 * m - K)) :
    ∃ i0 : ℕ, ∃ h : ℕ → ℕ, (∀ i, h i + 1 ≤ L) ∧ (∀ i, h (i + K) = h i) ∧
      ∀ i, e (i0 + i) + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i :=
  CycleLevelCount.levels_of_ratio hK hx hodd hstep hS hratio hrL
    (lam_gen hx hstep hS hm hK3 hr) hL

end CollatzConjecture.CycleLevelCountMin
