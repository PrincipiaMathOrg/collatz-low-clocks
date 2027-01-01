import Mathlib

/-!
# Early upper-arm relay and original S witness transfer (n-1cab12f6b9)

* `buyer_clock`: for `B = 10 + 144k` the original first source `4B − 1 = 39 + 576k` reaches
  `W = 134 + 1944k` after 3 ordinary odd steps.
* `relay`: if `3 (C + 1) = 4^(d+1) W + 1` then `T^[2+2d] C = W` (parity word `H O H^(2d)`).
  With `C = C_c = 3^(L_c) r_c − 1` this is `3^(L_c+1) r_c = 4^(d+1) W + 1`.
* `witness_transfer`: a later-arriving helper with smaller threshold and no later horizon
  inherits the buyer's live `n₁` witness from the shared tail after `W`.
* `ternary_class_exists` / `ternary_class_unique`: after dividing out the exact `3^5` in
  `1944 = 2^3·3^5`, the congruence in `k` has one class modulo the remaining power of 3.
-/

namespace CollatzConjecture.EarlyUpperArmRelay

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem ones_run : ∀ k m, 0 < m → T^[k] (2 ^ k * m - 1) = 3 ^ k * m - 1
  | 0, m, _ => by simp
  | k + 1, m, hm => by
    have hP : 0 < 2 ^ k * m := by positivity
    have h1 : 2 ^ (k + 1) * m - 1 = 2 * (2 ^ k * m) - 1 := by
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    have hT : T (2 ^ (k + 1) * m - 1) = 2 ^ k * (3 * m) - 1 := by
      rw [h1, show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring]
      unfold T
      generalize 2 ^ k * m = P at hP ⊢
      split_ifs <;> omega
    rw [Function.iterate_succ_apply, hT, ones_run k (3 * m) (by omega)]
    congr 1
    ring

theorem halve_run : ∀ e W, 2 ^ e ∣ W → T^[e] W = W / 2 ^ e
  | 0, W, _ => by simp
  | e + 1, W, h => by
    have h2 : 2 ∣ W := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero e)) h
    have hW : W % 2 = 0 := by obtain ⟨t, ht⟩ := h2; omega
    have hT : T W = W / 2 := by unfold T; simp [hW]
    have hd : 2 ^ e ∣ W / 2 := by
      obtain ⟨m, hm⟩ := h
      refine ⟨m, ?_⟩
      rw [hm, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [Function.iterate_succ_apply, hT, halve_run e (W / 2) hd, Nat.div_div_eq_div_mul,
      ← pow_succ']

/-- Buyer clock: `4(10+144k) − 1` reaches `134 + 1944k` after 3 odd steps. -/
theorem buyer_clock (k : ℕ) : T^[3] (4 * (10 + 144 * k) - 1) = 134 + 1944 * k := by
  have h := ones_run 3 (5 + 72 * k) (by omega)
  have e1 : 4 * (10 + 144 * k) - 1 = 2 ^ 3 * (5 + 72 * k) - 1 := by
    rw [show (2:ℕ) ^ 3 = 8 by norm_num]; omega
  rw [e1, h, show (3:ℕ) ^ 3 = 27 by norm_num]
  omega

/-- The early upper-arm relay: `3(C+1) = 4^(d+1) W + 1` gives `T^[2+2d] C = W`. -/
theorem relay {C W d : ℕ} (h : 3 * (C + 1) = 4 ^ (d + 1) * W + 1) : T^[2 + 2 * d] C = W := by
  have hM : 4 ^ (d + 1) * W = 4 * (4 ^ d * W) := by ring
  rw [hM] at h
  have h4 : (4 : ℕ) ^ d = 2 ^ (2 * d) := by
    rw [pow_mul]; norm_num
  have hT1 : T C = C / 2 := by
    unfold T
    generalize 4 ^ d * W = M at h
    split_ifs <;> omega
  have hT2 : T (C / 2) = 4 ^ d * W := by
    unfold T
    generalize 4 ^ d * W = M at h ⊢
    split_ifs <;> omega
  rw [show 2 + 2 * d = 2 * d + 2 by ring, Function.iterate_add_apply]
  rw [show T^[2] C = T (T C) from rfl, hT1, hT2, h4]
  rw [halve_run (2 * d) _ (dvd_mul_right _ _)]
  exact Nat.mul_div_cancel_left W (by positivity)

/-- Witness transfer: the helper inherits the buyer's live original `n₁` witness. -/
theorem witness_transfer (xB xc : ℕ → ℕ) (W PB Pc HB Hc nB nc : ℕ)
    (hB : ∀ j, xB (PB + j) = T^[j] W) (hc : ∀ j, xc (Pc + j) = T^[j] W)
    (hP : PB ≤ Pc) (hH : Hc ≤ HB) (hn : nc ≤ nB)
    (hpre : ∀ t < Pc, t < Hc → nc ≤ xc t)
    (hlive : ∀ t < HB, nB ≤ xB t) : ∀ t < Hc, nc ≤ xc t := by
  intro t ht
  by_cases h : t < Pc
  · exact hpre t h ht
  · obtain ⟨j, rfl⟩ : ∃ j, t = Pc + j := ⟨t - Pc, by omega⟩
    rw [hc j, ← hB j]
    exact le_trans hn (hlive _ (by omega))

/-- The exact ternary valuation of the stride: `1944 = 2^3 · 3^5`. -/
theorem stride : (1944 : ℕ) = 2 ^ 3 * 3 ^ 5 := by norm_num

/-- The relay congruence in `k`, split as its fixed part plus `3^5 · (8·4^(d+1)) k`. -/
theorem relay_split (d : ℕ) (k : ℤ) :
    (4 : ℤ) ^ (d + 1) * (134 + 1944 * k) + 1
      = ((4 : ℤ) ^ (d + 1) * 134 + 1) + 3 ^ 5 * ((4 ^ (d + 1) * 8) * k) := by ring

theorem coprime_coeff (d : ℕ) : IsCoprime ((4 : ℤ) ^ (d + 1) * 8) 3 := by
  have h4 : IsCoprime (4 : ℤ) 3 := ⟨1, -1, by norm_num⟩
  have h8 : IsCoprime (8 : ℤ) 3 := ⟨-1, 3, by norm_num⟩
  exact h4.pow_left.mul_left h8

/-- After dividing out `3^5`, one class of `k` modulo `3^N` solves the congruence. -/
theorem ternary_class_exists (d N : ℕ) (b : ℤ) :
    ∃ k : ℤ, (3 : ℤ) ^ N ∣ ((4 : ℤ) ^ (d + 1) * 8) * k + b := by
  have hc : IsCoprime ((4 : ℤ) ^ (d + 1) * 8) ((3 : ℤ) ^ N) := (coprime_coeff d).pow_right
  obtain ⟨u, v, h⟩ := hc.symm
  exact ⟨-b * v, b * u, by linear_combination (-b) * h⟩

theorem ternary_class_unique (d N : ℕ) {b k k' : ℤ}
    (h1 : (3 : ℤ) ^ N ∣ ((4 : ℤ) ^ (d + 1) * 8) * k + b)
    (h2 : (3 : ℤ) ^ N ∣ ((4 : ℤ) ^ (d + 1) * 8) * k' + b) : (3 : ℤ) ^ N ∣ k - k' := by
  have h3 : (3 : ℤ) ^ N ∣ ((4 : ℤ) ^ (d + 1) * 8) * (k - k') := by
    have := dvd_sub h1 h2
    rwa [show ((4 : ℤ) ^ (d + 1) * 8) * k + b - (((4 : ℤ) ^ (d + 1) * 8) * k' + b)
      = ((4 : ℤ) ^ (d + 1) * 8) * (k - k') by ring] at this
  have hc : IsCoprime ((4 : ℤ) ^ (d + 1) * 8) ((3 : ℤ) ^ N) := (coprime_coeff d).pow_right
  exact hc.symm.dvd_of_dvd_mul_left h3

end CollatzConjecture.EarlyUpperArmRelay
