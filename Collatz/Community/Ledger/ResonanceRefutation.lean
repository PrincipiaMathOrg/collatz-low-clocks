import Mathlib

/-!
# Absolute resonance refutation and the `r ≥ 5` smoothing threshold (n-bf113e67eb)

With the kernel `kern K r x = min(1, (K x)^{-r})` (value `1` at `x = 0`), `x = ‖θ‖ ∈ [0, 1/2]`:
* `kern_ge`: `(2/K)^r ≤ kern K r x` for `K ≥ 2`;
* `weighted_ge`: for nonnegative weights over a finite set,
  `∑ w_ε · kern K r (‖Θ_ε‖) ≥ (2/K)^r · ∑ w_ε` (whatever the phases `Θ_ε`);
* `ternary_total`: with `r_0 = 1`, `r_{±1} = 1/3`, `∑_{ε ∈ {-1,0,1}^t} ∏_j r_{ε_j} = (5/3)^t`,
  so the ternary sub-sum alone is `≥ (5/3)^t · 2/K` (`ternary_ge`);
  the full 1D mass `∑_k r_k = 2` is `CosInterpolation.sum_abs_ratio`.
* Exponent bookkeeping in units `M = 1000 n` (`t = 15 n`, `K = 3^{2n}`):
  `growth`: for `r ≤ 4`, `4^n ≤ 2^{15n} (2/9^n)^r`, so `S_r ≥ 2^t (2/K)^r` exceeds any
  budget `e^{0.000075 M} = e^{0.075 n} < 4^n`; `threshold`: `9^r < 2^15 ↔ r ≤ 4`, so `r ≥ 5` is the
  first unobstructed smoothing order.
-/

namespace CollatzConjecture.ResonanceRefutation

open Finset

/-- `min(1, (K x)^{-r})`, with value `1` at `x = 0`. -/
noncomputable def kern (K : ℝ) (r : ℕ) (x : ℝ) : ℝ := if x = 0 then 1 else min 1 (1 / (K * x) ^ r)

theorem kern_le_one (K : ℝ) (r : ℕ) (x : ℝ) : kern K r x ≤ 1 := by
  unfold kern; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem two_div_le_one (K : ℝ) (r : ℕ) (hK : 2 ≤ K) : (2 / K) ^ r ≤ 1 := by
  have h0 : 0 ≤ 2 / K := by positivity
  have h1 : 2 / K ≤ 1 := (div_le_one (by linarith)).mpr hK
  first | exact pow_le_one₀ h0 h1 | exact pow_le_one r h0 h1

theorem kern_ge (K : ℝ) (r : ℕ) (x : ℝ) (hK : 2 ≤ K) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (2 / K) ^ r ≤ kern K r x := by
  unfold kern
  split_ifs with h
  · exact two_div_le_one K r hK
  · refine le_min (two_div_le_one K r hK) ?_
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
    have hKx : 0 < K * x := mul_pos (by linarith) hxpos
    have h2 : 2 / K ≤ 1 / (K * x) := by
      rw [div_le_div_iff₀ (by linarith) hKx]
      nlinarith
    rw [← one_div_pow]
    first
        | exact pow_le_pow_left₀ (by positivity) h2 r
        | exact pow_le_pow_left (by positivity) h2 r

theorem weighted_ge {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (K : ℝ) (r : ℕ) (hK : 2 ≤ K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hθ : ∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 1 / 2) :
    (2 / K) ^ r * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * kern K r (θ i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (kern_ge K r (θ i) hK (hθ i hi).1 (hθ i hi).2) (hw i hi)

/-- Relative Fourier weights `r_0 = 1`, `r_k = 1/(4k²-1)`. -/
noncomputable def rk (k : ℤ) : ℝ := if k = 0 then 1 else 1 / (4 * (k : ℝ) ^ 2 - 1)

theorem ternary_one : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), rk k = 5 / 3 := by
  simp [rk]
  norm_num

theorem ternary_total (t : ℕ) :
    ∑ ε ∈ Fintype.piFinset (fun _ : Fin t => ({-1, 0, 1} : Finset ℤ)), ∏ j, rk (ε j) =
      (5 / 3) ^ t := by
  rw [← Finset.prod_univ_sum, Finset.prod_congr rfl (fun _ _ => ternary_one), prod_const,
    card_univ, Fintype.card_fin]

theorem rk_nonneg (k : ℤ) : 0 ≤ rk k := by
  unfold rk
  split_ifs with h
  · norm_num
  · have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk : (1 : ℤ) ≤ k ^ 2 := by
        rcases lt_trichotomy k 0 with h1 | h1 | h1
        · nlinarith
        · exact absurd h1 h
        · nlinarith
      exact_mod_cast hk
    apply div_nonneg zero_le_one
    linarith

theorem ternary_ge (t : ℕ) (K : ℝ) (hK : 2 ≤ K) (Θ : (Fin t → ℤ) → ℝ)
    (hΘ : ∀ ε, 0 ≤ Θ ε ∧ Θ ε ≤ 1 / 2) :
    (2 / K) * (5 / 3) ^ t ≤
      ∑ ε ∈ Fintype.piFinset (fun _ : Fin t => ({-1, 0, 1} : Finset ℤ)),
        (∏ j, rk (ε j)) * kern K 1 (Θ ε) := by
  have := weighted_ge (Fintype.piFinset (fun _ : Fin t => ({-1, 0, 1} : Finset ℤ)))
    (fun ε => ∏ j, rk (ε j)) Θ K 1 hK (fun ε _ => prod_nonneg (fun j _ => rk_nonneg _))
    (fun ε _ => hΘ ε)
  rw [ternary_total, pow_one] at this
  exact this

theorem threshold (r : ℕ) : 9 ^ r < 2 ^ 15 ↔ r ≤ 4 := by
  constructor
  · intro h
    by_contra hr
    have h5 : 9 ^ 5 ≤ 9 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := lt_of_le_of_lt h5 h
    norm_num at this
  · intro h
    interval_cases r <;> norm_num

theorem growth_nat (n r : ℕ) (hr : r ≤ 4) : 4 ^ n * 9 ^ (n * r) ≤ 2 ^ (15 * n) := by
  calc 4 ^ n * 9 ^ (n * r) ≤ 4 ^ n * 9 ^ (4 * n) := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by norm_num)
        rw [mul_comm 4 n]
        exact Nat.mul_le_mul_left n hr
    _ = 26244 ^ n := by rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ 32768 ^ n := Nat.pow_le_pow_left (by norm_num) n
    _ = 2 ^ (15 * n) := by rw [pow_mul]; norm_num

theorem growth (n r : ℕ) (hr : r ≤ 4) :
    (4 : ℝ) ^ n ≤ 2 ^ (15 * n) * (2 / 9 ^ n) ^ r := by
  rw [div_pow, ← pow_mul, mul_div_assoc', le_div_iff₀ (by positivity)]
  have h1 : (4 : ℝ) ^ n * 9 ^ (n * r) ≤ 2 ^ (15 * n) := by exact_mod_cast growth_nat n r hr
  have h2 : (1 : ℝ) ≤ 2 ^ r := by
    first | exact one_le_pow₀ (by norm_num) | exact one_le_pow_of_one_le' (by norm_num) r
  calc (4 : ℝ) ^ n * 9 ^ (n * r) ≤ 2 ^ (15 * n) := h1
    _ ≤ 2 ^ (15 * n) * 2 ^ r := le_mul_of_one_le_right (by positivity) h2

end CollatzConjecture.ResonanceRefutation
