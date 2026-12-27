import Mathlib

/-!
# Uniform all-member relay block: arithmetic core (n-5782914ed5)

Self-contained arithmetic used by the all-member mixed-relay block:
* survival under worst-case parities, from `x ≤ 2 * T x`;
* the depleted representative: `2^e ∣ W` forces `e` halvings, and `W/2^e < n`;
* the odd affine slope of `W` in `q` gives exactly one class mod `2^e` with `2^e ∣ W`;
* the residual source-check bound `R_c ≤ R_B + max(0, τ_B − τ_c)`.
-/

namespace CollatzConjecture.UniformRelayBlockCore

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- `T(x) ≥ x/2`, in the form `x ≤ 2 T(x)`. -/
theorem T_ge (x : ℕ) : x ≤ 2 * T x := by
  unfold T; split_ifs <;> omega

/-- Worst-case decrease: `k` steps lose at most a factor `2^k`. -/
theorem iter_ge : ∀ k x, x ≤ 2 ^ k * T^[k] x
  | 0, x => by simp
  | k + 1, x => by
    rw [Function.iterate_succ_apply, pow_succ]
    have h1 := T_ge x
    have h2 := Nat.mul_le_mul_left 2 (iter_ge k (T x))
    calc x ≤ 2 * T x := h1
      _ ≤ 2 * (2 ^ k * T^[k] (T x)) := h2
      _ = 2 ^ k * 2 * T^[k] (T x) := by ring

/-- Survival of an original request: if `x ≥ n·2^k` at the arrival time, then for every
later parity tail the orbit stays `≥ n` for the next `k` steps. -/
theorem survive {n x k j : ℕ} (h : n * 2 ^ k ≤ x) (hj : j ≤ k) : n ≤ T^[j] x := by
  have h1 := iter_ge j x
  have h2 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj
  have h3 : n * 2 ^ j ≤ 2 ^ j * T^[j] x :=
    le_trans (Nat.mul_le_mul_left n h2) (le_trans h h1)
  rw [mul_comm] at h3
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- Depleted representative: `2^e ∣ W` makes the next `e` steps halvings. -/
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

/-- The depleted point discharges a live request `n` within `e` steps. -/
theorem depleted_drop {W n e : ℕ} (hd : 2 ^ e ∣ W) (hlt : W < n * 2 ^ e) :
    T^[e] W < n := by
  rw [halve_run e W hd]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 hlt

/-- An odd integer is coprime to every power of two. -/
theorem coprime_two_pow {β : ℤ} (hβ : Odd β) (e : ℕ) : IsCoprime ((2 : ℤ) ^ e) β := by
  obtain ⟨k, rfl⟩ := hβ
  have : IsCoprime (2 : ℤ) (2 * k + 1) := ⟨-k, 1, by ring⟩
  exact this.pow_left

/-- Odd affine slope: some `q` makes `2^e ∣ β q + γ`. -/
theorem odd_slope_exists {β : ℤ} (hβ : Odd β) (γ : ℤ) (e : ℕ) :
    ∃ q : ℤ, (2 : ℤ) ^ e ∣ β * q + γ := by
  obtain ⟨u, v, h⟩ := coprime_two_pow hβ e
  refine ⟨-γ * v, γ * u, ?_⟩
  linear_combination (-γ) * h

/-- ... and that `q` is unique modulo `2^e`. -/
theorem odd_slope_unique {β γ q q' : ℤ} (hβ : Odd β) (e : ℕ)
    (h1 : (2 : ℤ) ^ e ∣ β * q + γ) (h2 : (2 : ℤ) ^ e ∣ β * q' + γ) :
    (2 : ℤ) ^ e ∣ q - q' := by
  have h3 : (2 : ℤ) ^ e ∣ β * (q - q') := by
    have := dvd_sub h1 h2
    rwa [show β * q + γ - (β * q' + γ) = β * (q - q') by ring] at this
  exact (coprime_two_pow hβ e).dvd_of_dvd_mul_left h3

/-- Residual actual source checks: with `R_i = H_i − (L + τ_i)` (truncated) and
`H_i = Nat.size n_i`, `n_c ≤ n_B` gives `R_c ≤ R_B + max(0, τ_B − τ_c)`. -/
theorem residual_bound {nB nc : ℕ} (h : nc ≤ nB) (L τB τc : ℕ) :
    Nat.size nc - (L + τc) ≤ Nat.size nB - (L + τB) + (τB - τc) := by
  have := Nat.size_le_size h
  omega

/-- The extra helper-only checks number at most `D = τ_B − τ_c` (truncated). -/
theorem extra_checks {nB nc : ℕ} (h : nc ≤ nB) (L τB τc : ℕ) :
    (Nat.size nc - (L + τc)) - (Nat.size nB - (L + τB)) ≤ τB - τc := by
  have := residual_bound h L τB τc
  omega

end CollatzConjecture.UniformRelayBlockCore
