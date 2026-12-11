import Mathlib

/-! # Chernoff count of parity words with `2^k < 2·3^u`

(n-d6da3a4496, long clocks, the set `E_k`; part lean-b8aac962cb88.)

* `sum_bound`: `∑_{u ≤ k, 2^k < 2·3^u} C(k,u) ≤ √2 · ((1+√3)/√2)^k`.
* `card_bound`: `#{s ⊆ Fin k : 2^k < 2·3^|s|} ≤ √2 · ((1+√3)/(2√2))^k · 2^k`.
* `ratio_lt`: `(1+√3)/(2√2) < 31/32`.

Proof: Chernoff with exponent `1/2`: `[2^k < 2·3^u] ≤ √2·√3^u/√2^k`, then the
binomial theorem. -/

namespace CollatzConjecture.ParityWordChernoff

open Finset

theorem sum_bound (k : ℕ) :
    ∑ u ∈ (range (k+1)).filter (fun u => 2^k < 2*3^u), ((k.choose u : ℕ) : ℝ)
      ≤ Real.sqrt 2 * ((1 + Real.sqrt 3)/Real.sqrt 2)^k := by
  set a := Real.sqrt 2 with ha
  set b := Real.sqrt 3 with hb
  have ha2 : a^2 = 2 := Real.sq_sqrt (by norm_num)
  have hb2 : b^2 = 3 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hak : 0 < a^k := pow_pos ha0 k
  have key : ∀ u ∈ range (k+1), (if 2^k < 2*3^u then ((k.choose u : ℕ) : ℝ) else 0)
      ≤ ((k.choose u : ℕ) : ℝ) * (a * b^u / a^k) := by
    intro u _
    have hC : (0:ℝ) ≤ ((k.choose u : ℕ) : ℝ) := Nat.cast_nonneg _
    have hY0 : 0 ≤ a * b^u := mul_nonneg ha0.le (pow_nonneg hb0 u)
    split_ifs with h
    · apply le_mul_of_one_le_right hC
      rw [one_le_div hak]
      have hX : (a^k)^2 = 2^k := by rw [← ha2]; ring
      have hY : (a * b^u)^2 = 2 * 3^u := by rw [← ha2, ← hb2]; ring
      have hlt : (2:ℝ)^k < 2 * 3^u := by exact_mod_cast h
      nlinarith [hX, hY, hlt, hY0, hak]
    · exact mul_nonneg hC (div_nonneg hY0 hak.le)
  rw [Finset.sum_filter]
  calc _ ≤ ∑ u ∈ range (k+1), ((k.choose u : ℕ) : ℝ) * (a * b^u / a^k) :=
        Finset.sum_le_sum key
    _ = a / a^k * ∑ u ∈ range (k+1), b^u * 1^(k-u) * ((k.choose u : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro u _
        rw [one_pow]
        ring
    _ = a / a^k * (b + 1)^k := by rw [add_pow]
    _ = a * ((1 + b)/a)^k := by rw [div_pow]; ring

/-- The number of `s ⊆ Fin k` with `2^k < 2·3^|s|` is the binomial sum. -/
theorem count_eq (k : ℕ) :
    (univ.filter (fun s : Finset (Fin k) => 2^k < 2*3^s.card)).card =
      ∑ u ∈ (range (k+1)).filter (fun u => 2^k < 2*3^u), k.choose u := by
  rw [Finset.card_filter, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun m => if 2^k < 2*3^m then 1 else 0),
    Finset.card_univ, Fintype.card_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [smul_eq_mul]
  split_ifs <;> simp

theorem card_bound (k : ℕ) :
    ((univ.filter (fun s : Finset (Fin k) => 2^k < 2*3^s.card)).card : ℝ) ≤
      Real.sqrt 2 * ((1 + Real.sqrt 3)/(2 * Real.sqrt 2))^k * 2^k := by
  rw [count_eq]
  push_cast
  have e : ((1 + Real.sqrt 3)/(2 * Real.sqrt 2))^k * 2^k = ((1 + Real.sqrt 3)/Real.sqrt 2)^k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [mul_assoc, e]
  exact sum_bound k

theorem ratio_lt : (1 + Real.sqrt 3)/(2 * Real.sqrt 2) < 31/32 := by
  have ha2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h3 : Real.sqrt 3 < 1.7321 := by nlinarith
  have h2 : 1.4142 < Real.sqrt 2 := by nlinarith
  have hpos : 0 < 2 * Real.sqrt 2 := by linarith
  rw [div_lt_iff₀ hpos]
  linarith

#print axioms sum_bound
#print axioms count_eq
#print axioms card_bound
#print axioms ratio_lt
end CollatzConjecture.ParityWordChernoff
