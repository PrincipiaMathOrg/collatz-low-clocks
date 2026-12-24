import Mathlib

/-!
# Dissociation of the ternary pair increments (n-72b0cdcecf §1)

For increments `Δ_j = 3^(a+j) u_j` with 3-adic units `u_j`, `j < t`, `a + t ≤ n`,
every relation `∑ c_j Δ_j ≡ 0 (mod 3^n)` with `|c_j| ≤ 2` is trivial.
Consequences: signed `{-1,0,1}` sums are distinct mod `3^n`, and
`x₁ + x₂ ≡ y₁ + y₂` for subset sums holds iff the per-coordinate counts agree
(the structure behind `E₂(A) = 6^t`).
-/

namespace CollatzConjecture.TernaryPairDissociation


open Finset

/-- Core peeling lemma: `3^t ∣ ∑_{j<t} c_j 3^j u_j` with `|c_j| ≤ 2`, `3 ∤ u_j` forces `c = 0`. -/
theorem coeff_eq_zero : ∀ (t : ℕ) (c u : ℕ → ℤ), (∀ j < t, |c j| ≤ 2) →
    (∀ j < t, ¬ (3 : ℤ) ∣ u j) →
    (3 : ℤ) ^ t ∣ ∑ j ∈ range t, c j * 3 ^ j * u j → ∀ j < t, c j = 0
  | 0, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | t + 1, c, u, hc, hu, hd => by
    rw [sum_range_succ'] at hd
    have hsplit : ∑ j ∈ range t, c (j + 1) * 3 ^ (j + 1) * u (j + 1)
        = 3 * ∑ j ∈ range t, c (j + 1) * 3 ^ j * u (j + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
    rw [hsplit, pow_zero, mul_one] at hd
    have h3 : (3 : ℤ) ∣ c 0 * u 0 := by
      have h1 : (3 : ℤ) ∣ 3 ^ (t + 1) := dvd_pow_self 3 (Nat.succ_ne_zero t)
      exact (Int.dvd_add_right (dvd_mul_right (3 : ℤ) _)).1 (h1.trans hd)
    have hc0 : c 0 = 0 := by
      have h3c : (3 : ℤ) ∣ c 0 := by
        rcases (Int.prime_three.dvd_or_dvd h3) with h | h
        · exact h
        · exact absurd h (hu 0 (Nat.succ_pos t))
      exact Int.eq_zero_of_abs_lt_dvd h3c (by have := hc 0 (Nat.succ_pos t); linarith)
    rw [hc0, zero_mul, add_zero, pow_succ', mul_dvd_mul_iff_left (by norm_num)] at hd
    have ih := coeff_eq_zero t (fun j => c (j + 1)) (fun j => u (j + 1))
      (fun j hj => hc (j + 1) (by omega)) (fun j hj => hu (j + 1) (by omega)) hd
    intro j hj
    rcases j with _ | j
    · exact hc0
    · exact ih j (by omega)

/-- Shifted form `Δ_j = 3^(a+j) u_j` modulo `3^n`, `a + t ≤ n`. -/
theorem coeff_eq_zero_shift {t a n : ℕ} (htn : a + t ≤ n) {c u : ℕ → ℤ}
    (hc : ∀ j < t, |c j| ≤ 2) (hu : ∀ j < t, ¬ (3 : ℤ) ∣ u j)
    (hd : (3 : ℤ) ^ n ∣ ∑ j ∈ range t, c j * (3 ^ (a + j) * u j)) :
    ∀ j < t, c j = 0 := by
  apply coeff_eq_zero t c u hc hu
  have he : ∑ j ∈ range t, c j * (3 ^ (a + j) * u j)
      = 3 ^ a * ∑ j ∈ range t, c j * 3 ^ j * u j := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [pow_add]; ring
  rw [he] at hd
  have h2 : (3 : ℤ) ^ a * 3 ^ t ∣ 3 ^ a * ∑ j ∈ range t, c j * 3 ^ j * u j := by
    rw [← pow_add]; exact (pow_dvd_pow 3 htn).trans hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero a (by norm_num))).1 h2

/-- Signed `{-1,0,1}` sums of the increments are distinct modulo `3^n`. -/
theorem signed_sum_injective {t a n : ℕ} (htn : a + t ≤ n) {u : ℕ → ℤ}
    (hu : ∀ j < t, ¬ (3 : ℤ) ∣ u j) {ε ε' : ℕ → ℤ}
    (hε : ∀ j < t, |ε j| ≤ 1) (hε' : ∀ j < t, |ε' j| ≤ 1)
    (h : (∑ j ∈ range t, ε j * (3 ^ (a + j) * u j) : ℤ) ≡
      ∑ j ∈ range t, ε' j * (3 ^ (a + j) * u j) [ZMOD 3 ^ n]) :
    ∀ j < t, ε j = ε' j := by
  have hd := (Int.ModEq.dvd h.symm)
  rw [← sum_sub_distrib] at hd
  have := coeff_eq_zero_shift (c := fun j => ε j - ε' j) htn
    (fun j hj => by
      have := abs_sub (ε j) (ε' j); have := hε j hj; have := hε' j hj; linarith)
    hu (by convert hd using 2 with j; ring)
  intro j hj; exact sub_eq_zero.1 (this j hj)

/-- Pair equation for subset sums: `x₁ + x₂ ≡ y₁ + y₂ (mod 3^n)` iff the per-coordinate
counts agree. Subsets are given by `{0,1}`-valued indicators. -/
theorem pair_sum_iff {t a n : ℕ} (htn : a + t ≤ n) {u : ℕ → ℤ}
    (hu : ∀ j < t, ¬ (3 : ℤ) ∣ u j) {s₁ s₂ r₁ r₂ : ℕ → ℤ}
    (h01 : ∀ j < t, (s₁ j = 0 ∨ s₁ j = 1) ∧ (s₂ j = 0 ∨ s₂ j = 1) ∧
      (r₁ j = 0 ∨ r₁ j = 1) ∧ (r₂ j = 0 ∨ r₂ j = 1)) :
    (∑ j ∈ range t, (s₁ j + s₂ j) * (3 ^ (a + j) * u j) : ℤ) ≡
      ∑ j ∈ range t, (r₁ j + r₂ j) * (3 ^ (a + j) * u j) [ZMOD 3 ^ n] ↔
    ∀ j < t, s₁ j + s₂ j = r₁ j + r₂ j := by
  constructor
  · intro h
    have hd := (Int.ModEq.dvd h.symm)
    rw [← sum_sub_distrib] at hd
    have := coeff_eq_zero_shift (c := fun j => (s₁ j + s₂ j) - (r₁ j + r₂ j)) htn
      (fun j hj => by
        obtain ⟨h1, h2, h3, h4⟩ := h01 j hj
        rw [abs_le]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
          rcases h4 with h4 | h4 <;> simp only [h1, h2, h3, h4] <;> norm_num)
      hu (by convert hd using 2 with j; ring)
    intro j hj; exact sub_eq_zero.1 (this j hj)
  · intro h
    rw [sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]]

end CollatzConjecture.TernaryPairDissociation
