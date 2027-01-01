import Mathlib

/-!
# Two trajectories with the same halving counts

If `2^(e i) x (i+1) = 3 x i + 1` and `2^(e i) y (i+1) = 3 y i + 1` for `i < n` (the same counts),
then `3^n (x_0 - y_0) = 2^(A_n) (x_n - y_n)` with `A_n = Σ_{i<n} e i`; hence
`2^(A_n) ∣ x_0 - y_0`, and two distinct starts below `2^(A_n)` cannot share `n` counts.
Used in Rossi n-5f80078fa9 §3 ("the distinct odd states `x_1, x_{h+1}` share `K-1-h` counts;
their difference is divisible by `2^{K-1-h}`").
-/

namespace CollatzConjecture.SharedCountsCongruence

open Finset

theorem shared_identity {x y e : ℕ → ℕ} {n : ℕ}
    (hx : ∀ i < n, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hy : ∀ i < n, 2 ^ e i * y (i + 1) = 3 * y i + 1) :
    (3 : ℤ) ^ n * ((x 0 : ℤ) - y 0) = 2 ^ (∑ i ∈ range n, e i) * ((x n : ℤ) - y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
    have h2 : (2 : ℤ) ^ e n * x (n + 1) = 3 * x n + 1 := by exact_mod_cast hx n (by omega)
    have h3 : (2 : ℤ) ^ e n * y (n + 1) = 3 * y n + 1 := by exact_mod_cast hy n (by omega)
    rw [sum_range_succ, pow_succ]
    calc (3 : ℤ) ^ n * 3 * ((x 0 : ℤ) - y 0) = 3 * (3 ^ n * ((x 0 : ℤ) - y 0)) := by ring
      _ = 3 * (2 ^ (∑ i ∈ range n, e i) * ((x n : ℤ) - y n)) := by rw [h1]
      _ = 2 ^ (∑ i ∈ range n, e i) * ((3 * x n + 1) - (3 * y n + 1)) := by ring
      _ = 2 ^ (∑ i ∈ range n, e i) * (2 ^ e n * x (n + 1) - 2 ^ e n * y (n + 1)) := by
          rw [h2, h3]
      _ = 2 ^ (∑ i ∈ range n, e i) * 2 ^ e n * ((x (n + 1) : ℤ) - y (n + 1)) := by ring
      _ = 2 ^ (∑ i ∈ range n, e i + e n) * ((x (n + 1) : ℤ) - y (n + 1)) := by
          rw [pow_add]

theorem shared_dvd {x y e : ℕ → ℕ} {n : ℕ}
    (hx : ∀ i < n, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hy : ∀ i < n, 2 ^ e i * y (i + 1) = 3 * y i + 1) :
    (2 : ℤ) ^ (∑ i ∈ range n, e i) ∣ (x 0 : ℤ) - y 0 := by
  have h := shared_identity hx hy
  have hd : (2 : ℤ) ^ (∑ i ∈ range n, e i) ∣ 3 ^ n * ((x 0 : ℤ) - y 0) :=
    ⟨_, h⟩
  have hc : IsCoprime ((2 : ℤ) ^ (∑ i ∈ range n, e i)) (3 ^ n) :=
    IsCoprime.pow (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  exact hc.dvd_of_dvd_mul_left hd

/-- Distinct starts below `2^(A_n)` cannot share `n` halving counts. -/
theorem shared_eq {x y e : ℕ → ℕ} {n : ℕ}
    (hx : ∀ i < n, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hy : ∀ i < n, 2 ^ e i * y (i + 1) = 3 * y i + 1)
    (hxb : x 0 < 2 ^ (∑ i ∈ range n, e i)) (hyb : y 0 < 2 ^ (∑ i ∈ range n, e i)) :
    x 0 = y 0 := by
  obtain ⟨k, hk⟩ := shared_dvd hx hy
  have hxb' : (x 0 : ℤ) < 2 ^ (∑ i ∈ range n, e i) := by exact_mod_cast hxb
  have hyb' : (y 0 : ℤ) < 2 ^ (∑ i ∈ range n, e i) := by exact_mod_cast hyb
  have hpos : (0 : ℤ) < 2 ^ (∑ i ∈ range n, e i) := by positivity
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (2 : ℤ) ^ (∑ i ∈ range n, e i) * k ≤ -2 ^ (∑ i ∈ range n, e i) := by nlinarith
      have : (0 : ℤ) ≤ x 0 := by positivity
      linarith
    · exact h
    · have : (2 : ℤ) ^ (∑ i ∈ range n, e i) ≤ 2 ^ (∑ i ∈ range n, e i) * k := by nlinarith
      have : (0 : ℤ) ≤ y 0 := by positivity
      linarith
  rw [hk0, mul_zero, sub_eq_zero] at hk
  exact_mod_cast hk

end CollatzConjecture.SharedCountsCongruence
