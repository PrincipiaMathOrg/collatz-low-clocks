import Mathlib
import Collatz.Community.Ledger.EvenValuationMidpoint

/-!
# The first run from `x` is governed by `v₂(x + 1)`

Let `2^(e i) x (i+1) = 3 x i + 1` with all `x i` odd, and `x 0 + 1 = 2^t b` with `b` odd.
Then for `i < t`: `x i + 1 = 3^i 2^(t-i) b`; the counts `e i` equal `1` for `i + 1 < t`;
and `e (t-1) ≥ 2` when `t ≥ 1`. (Rossi n-5f80078fa9 §§3–4: "the first `t-1` counts equal 1".)
-/

namespace CollatzConjecture.FirstRunValuation

theorem step {xi xn ei b i s : ℕ} (heq : 2 ^ ei * xn = 3 * xi + 1) (hxo : xn % 2 = 1)
    (hx : xi + 1 = 3 ^ i * 2 ^ (s + 2) * b) (hb : 0 < b) :
    ei = 1 ∧ xn + 1 = 3 ^ (i + 1) * 2 ^ (s + 1) * b := by
  have hc : 0 < 3 ^ (i + 1) * 2 ^ (s + 1) * b := by positivity
  have hcev : 2 ∣ 3 ^ (i + 1) * 2 ^ (s + 1) * b := ⟨3 ^ (i + 1) * 2 ^ s * b, by ring⟩
  have e2 : 3 * (xi + 1) = 2 * (3 ^ (i + 1) * 2 ^ (s + 1) * b) := by rw [hx]; ring
  have h2 : 2 ^ ei * xn = 2 ^ 1 * (3 ^ (i + 1) * 2 ^ (s + 1) * b - 1) := by
    rw [heq]; omega
  have hodd2 : (3 ^ (i + 1) * 2 ^ (s + 1) * b - 1) % 2 = 1 := by omega
  have hxn := NinefoldOrder.odd_part_unique hxo hodd2 h2
  exact ⟨EvenValuationMidpoint.exp_eq hxo hodd2 h2, by omega⟩

theorem first_run {x e : ℕ → ℕ} {t b : ℕ}
    (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (hodd : ∀ i, x i % 2 = 1)
    (hb : b % 2 = 1) (h0 : x 0 + 1 = 2 ^ t * b) :
    ∀ i, i < t → x i + 1 = 3 ^ i * 2 ^ (t - i) * b ∧ (i + 1 < t → e i = 1) := by
  have hbpos : 0 < b := by omega
  have main : ∀ i, i < t → x i + 1 = 3 ^ i * 2 ^ (t - i) * b := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have hx := ih (by omega)
      rw [show t - i = (t - (i + 1) - 1) + 2 by omega] at hx
      have := (step (h i) (hodd (i + 1)) hx hbpos).2
      rw [this, show t - (i + 1) - 1 + 1 = t - (i + 1) by omega]
  intro i hi
  refine ⟨main i hi, fun hi2 => ?_⟩
  have hx := main i hi
  rw [show t - i = (t - (i + 1) - 1) + 2 by omega] at hx
  exact (step (h i) (hodd (i + 1)) hx hbpos).1

/-- The count at the end of the first run is at least 2. -/
theorem run_end_count {x e : ℕ → ℕ} {t b : ℕ}
    (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (hodd : ∀ i, x i % 2 = 1)
    (hb : b % 2 = 1) (h0 : x 0 + 1 = 2 ^ t * b) (ht : 1 ≤ t) : 2 ≤ e (t - 1) := by
  have hx := (first_run h hodd hb h0 (t - 1) (by omega)).1
  rw [show t - (t - 1) = 1 by omega, pow_one] at hx
  have hx' := h (t - 1)
  rw [show t - 1 + 1 = t by omega] at hx'
  have h3odd : (3 ^ (t - 1) * b) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; norm_num [hb]
  have h4 : 4 ∣ 3 * x (t - 1) + 1 := by
    have e1 : 3 * (x (t - 1) + 1) = 2 * (3 * (3 ^ (t - 1) * b)) := by rw [hx]; ring
    omega
  have hxo := hodd t
  by_contra hlt
  push Not at hlt
  interval_cases hk : e (t - 1)
  · simp at hx'; omega
  · simp at hx'; omega

end CollatzConjecture.FirstRunValuation
