import Mathlib
import Collatz.Community.Ledger.TwoLevelNarrow

/-!
# Narrow cycles with a large minimum

`no_narrow_cycle_min`: a cycle of `K` distinct odd points within a factor `3` of each other,
with `4K < 3 x_i` for every point, cannot have `10^10 ≤ K ≤ 10^2000`. The bound
`3 · 2^S < 4 · 3^K` that `TwoLevelNarrow.no_narrow_cycle` needs follows from
`2^S ∏ x_i = ∏ (3x_i+1)` and `(3m+1)^K (3m-K) ≤ (3m)^(K+1)`.
-/

namespace CollatzConjecture.TwoLevelNarrowMin

open Finset

/-- `(3m+1)^K (3m-K) ≤ (3m)^(K+1)` for `K ≤ 3m`. -/
theorem bern (m : ℕ) : ∀ K, K ≤ 3 * m → (3 * m + 1) ^ K * (3 * m - K) ≤ (3 * m) ^ (K + 1) := by
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    have h := ih (by omega)
    have h2 : (3 * m + 1) * (3 * m - (K + 1)) ≤ 3 * m * (3 * m - K) := by
      obtain ⟨r, hr⟩ : ∃ r, 3 * m = K + 1 + r := ⟨3 * m - (K + 1), by omega⟩
      rw [hr, show K + 1 + r - (K + 1) = r by omega, show K + 1 + r - K = r + 1 by omega]
      nlinarith
    calc (3 * m + 1) ^ (K + 1) * (3 * m - (K + 1))
        = (3 * m + 1) ^ K * ((3 * m + 1) * (3 * m - (K + 1))) := by ring
      _ ≤ (3 * m + 1) ^ K * (3 * m * (3 * m - K)) := Nat.mul_le_mul_left _ h2
      _ = ((3 * m + 1) ^ K * (3 * m - K)) * (3 * m) := by ring
      _ ≤ (3 * m) ^ (K + 1) * (3 * m) := Nat.mul_le_mul_right _ h
      _ = (3 * m) ^ (K + 1 + 1) := by ring

theorem lam_bound {K S m : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S) (hm : ∀ i, m ≤ x i) (h4 : 4 * K < 3 * m) :
    3 * 2 ^ S < 4 * 3 ^ K := by
  have mpos : 0 < m := by omega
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
  have hB := bern m K (by omega)
  have hPx : 0 < ∏ i ∈ range K, x i := prod_pos (fun i _ => xpos i)
  have h3m : 0 < (3 * m) ^ K := by positivity
  have hd : 0 < 3 * m - K := by omega
  -- `3 (3m+1)^K < 4 (3m)^K`
  have hC : 3 * (3 * m + 1) ^ K < 4 * (3 * m) ^ K := by
    have : 3 * ((3 * m + 1) ^ K * (3 * m - K)) < 4 * (3 * m) ^ K * (3 * m - K) := by
      calc 3 * ((3 * m + 1) ^ K * (3 * m - K)) ≤ 3 * (3 * m) ^ (K + 1) :=
            Nat.mul_le_mul_left _ hB
        _ = (3 * m) ^ K * (9 * m) := by ring
        _ < (3 * m) ^ K * (4 * (3 * m - K)) := by
            apply Nat.mul_lt_mul_of_pos_left _ h3m; omega
        _ = 4 * (3 * m) ^ K * (3 * m - K) := by ring
    have h' : (3 * (3 * m + 1) ^ K) * (3 * m - K) < (4 * (3 * m) ^ K) * (3 * m - K) := by
      linarith [this]
    exact Nat.lt_of_mul_lt_mul_right h'
  -- combine
  generalize hPd : ∏ i ∈ range K, x i = P at hP hPx h3
  generalize hQd : (3 * m) ^ K = Q at hC h3m hF
  have key : (3 * 2 ^ S) * (P * Q) < (4 * 3 ^ K) * (P * Q) := by
    calc (3 * 2 ^ S) * (P * Q) = 3 * ((2 ^ S * P) * Q) := by ring
      _ = 3 * ((∏ i ∈ range K, (3 * x i + 1)) * Q) := by rw [hP]
      _ ≤ 3 * ((3 * m + 1) ^ K * (3 ^ K * P)) := by
          rw [← h3]; exact Nat.mul_le_mul_left _ hF
      _ = (3 * (3 * m + 1) ^ K) * (3 ^ K * P) := by ring
      _ < (4 * Q) * (3 ^ K * P) :=
          Nat.mul_lt_mul_of_pos_right hC (by positivity)
      _ = (4 * 3 ^ K) * (P * Q) := by ring
  exact Nat.lt_of_mul_lt_mul_right key

/-- **No narrow cycle with a large minimum**, for `10^10 ≤ K ≤ 10^2000`. -/
theorem no_narrow_cycle_min {K S m : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S)
    (hratio : ∀ i j, x i ≤ 3 * x j) (hm : ∀ i, m ≤ x i) (h4 : 4 * K < 3 * m)
    (hK1 : 10 ^ 10 ≤ K) (hK2 : K ≤ 10 ^ 2000) : False :=
  TwoLevelNarrow.no_narrow_cycle hx hodd hinj hstep hS hratio
    (lam_bound hx hstep hS hm h4) hK1 hK2

end CollatzConjecture.TwoLevelNarrowMin
