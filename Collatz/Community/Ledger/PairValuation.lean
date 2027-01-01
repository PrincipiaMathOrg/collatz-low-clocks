import Mathlib

/-!
# Pair valuations along agreement runs (typical-J pair lemma; critic-99 item 1 CONFIRMED)

An integer sequence `x` with exponents `e` and `2^{e_i} x_{i+1} = 3 x_i + d` (for a cycle of
3x+1: `d = 1`, `x` periodic; periodicity is not needed). If the words at times `a` and `b`
agree for `r` steps (`e_{a+i} = e_{b+i}`, `i < r`), with `P = Σ_{i<r} e_{a+i}`:

* `run_identity`: `2^P (x_{a+r} − x_{b+r}) = 3^r (x_a − x_b)`;
* `two_pow_dvd` (forward, 2-adic): `2^P ∣ x_a − x_b`;
* `three_pow_dvd` (backward, 3-adic): `3^r ∣ x_{a+r} − x_{b+r}`, i.e. a backward agreement run of
  length `β` ending at `a′, b′` gives `3^β ∣ x_{a′} − x_{b′}`;
* `mismatch_dvd`, `two_pow_dvd_exact`: at the first mismatch `e_{a+r} < e_{b+r}` with
  `x_{a+r+1}` odd, `v₂(x_a − x_b) = P + e_{a+r}` exactly (stated as `∣` and `¬ ∣`).
-/

namespace CollatzConjecture.PairValuation

open Finset

variable {x : ℕ → ℤ} {e : ℕ → ℕ} {d : ℤ}

/-- **Run identity**: `2^{Σ_{i<r} e_{a+i}} (x_{a+r} − x_{b+r}) = 3^r (x_a − x_b)`. -/
theorem run_identity (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + d) (a b : ℕ) :
    ∀ r, (∀ i < r, e (a + i) = e (b + i)) →
      (2 : ℤ) ^ (∑ i ∈ range r, e (a + i)) * (x (a + r) - x (b + r)) = 3 ^ r * (x a - x b) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have ih' := ih (fun i hi => hr i (by omega))
    have he := hr r (by omega)
    have ha := h (a + r)
    have hb := h (b + r)
    rw [← he] at hb
    rw [sum_range_succ, pow_add, show a + (r + 1) = a + r + 1 by ring,
      show b + (r + 1) = b + r + 1 by ring]
    calc (2 : ℤ) ^ (∑ i ∈ range r, e (a + i)) * 2 ^ e (a + r) * (x (a + r + 1) - x (b + r + 1))
        = 2 ^ (∑ i ∈ range r, e (a + i)) *
            (2 ^ e (a + r) * x (a + r + 1) - 2 ^ e (a + r) * x (b + r + 1)) := by ring
      _ = 2 ^ (∑ i ∈ range r, e (a + i)) * (3 * (x (a + r) - x (b + r))) := by
          rw [ha, hb]; ring
      _ = 3 ^ (r + 1) * (x a - x b) := by rw [pow_succ]; linear_combination 3 * ih'

theorem coprime_two_three (m n : ℕ) : IsCoprime ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) :=
  (show IsCoprime (2 : ℤ) 3 by
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl).pow

/-- **Forward 2-adic pair lemma**: `2^{halvings in the run} ∣ x_a − x_b`. -/
theorem two_pow_dvd (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + d) {a b r : ℕ}
    (hr : ∀ i < r, e (a + i) = e (b + i)) :
    (2 : ℤ) ^ (∑ i ∈ range r, e (a + i)) ∣ x a - x b := by
  have hid := run_identity h a b r hr
  have : (2 : ℤ) ^ (∑ i ∈ range r, e (a + i)) ∣ (x a - x b) * 3 ^ r :=
    ⟨_, by rw [mul_comm, ← hid]⟩
  exact (coprime_two_three _ r).dvd_of_dvd_mul_right this

/-- **Backward 3-adic pair lemma**: after an agreement run of length `r`, `3^r ∣ x_{a+r} − x_{b+r}`. -/
theorem three_pow_dvd (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + d) {a b r : ℕ}
    (hr : ∀ i < r, e (a + i) = e (b + i)) :
    (3 : ℤ) ^ r ∣ x (a + r) - x (b + r) := by
  have hid := run_identity h a b r hr
  have : (3 : ℤ) ^ r ∣ (x (a + r) - x (b + r)) * 2 ^ (∑ i ∈ range r, e (a + i)) :=
    ⟨_, by rw [mul_comm, hid]⟩
  exact (coprime_two_three _ r).symm.dvd_of_dvd_mul_right this

/-- The backward form with the run ending at `a′, b′`: `3^β ∣ x_{a′} − x_{b′}`. -/
theorem three_pow_dvd_back (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + d) {a' b' β : ℕ}
    (hβ : β ≤ a') (hβ' : β ≤ b') (hr : ∀ i < β, e (a' - β + i) = e (b' - β + i)) :
    (3 : ℤ) ^ β ∣ x a' - x b' := by
  have := three_pow_dvd h hr
  rwa [Nat.sub_add_cancel hβ, Nat.sub_add_cancel hβ'] at this

/-- At a mismatch `e_a < e_b` with `x_{a+1}` odd:
`3 (x_a − x_b) = 2^{e_a} w` with `w` odd. -/
theorem mismatch (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + d) {a b : ℕ} (hlt : e a < e b)
    (ha : Odd (x (a + 1))) :
    ∃ w : ℤ, Odd w ∧ 3 * (x a - x b) = 2 ^ e a * w := by
  refine ⟨x (a + 1) - 2 ^ (e b - e a) * x (b + 1), ?_, ?_⟩
  · have : Even ((2 : ℤ) ^ (e b - e a) * x (b + 1)) :=
      (Int.even_pow.2 ⟨even_two, by omega⟩).mul_right _
    exact ha.sub_even this
  · have h1 := h a; have h2 := h b
    have : (2 : ℤ) ^ e b = 2 ^ e a * 2 ^ (e b - e a) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [this] at h2
    linear_combination h2 - h1

theorem mismatch_dvd (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + d) {a b : ℕ} (hlt : e a < e b)
    (ha : Odd (x (a + 1))) :
    (2 : ℤ) ^ e a ∣ x a - x b ∧ ¬ (2 : ℤ) ^ (e a + 1) ∣ x a - x b := by
  obtain ⟨w, hw, hw'⟩ := mismatch h hlt ha
  constructor
  · have : (2 : ℤ) ^ e a ∣ (x a - x b) * 3 := ⟨w, by rw [mul_comm, hw']⟩
    exact (coprime_two_three _ 1).dvd_of_dvd_mul_right (by simpa using this)
  · rintro ⟨k, hk⟩
    rw [hk, pow_succ] at hw'
    have : w = 2 * (3 * k) := by
      have h0 : (2 : ℤ) ^ e a ≠ 0 := by positivity
      apply mul_left_cancel₀ h0; linear_combination -hw'
    exact (Int.not_even_iff_odd.2 hw) ⟨3 * k, by rw [this]; ring⟩

/-- **Exact 2-adic valuation of a pair** (typical-J pair lemma): an agreement run of length `r`
from `a, b`, then a mismatch `e_{a+r} < e_{b+r}` with `x_{a+r+1}` odd
(automatic on an odd-integer cycle). With
`P = Σ_{i<r} e_{a+i}`: `2^{P + e_{a+r}} ∣ x_a − x_b` and `2^{P + e_{a+r} + 1} ∤ x_a − x_b`. -/
theorem two_pow_dvd_exact (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + d) {a b r : ℕ}
    (hr : ∀ i < r, e (a + i) = e (b + i)) (hlt : e (a + r) < e (b + r))
    (ha : Odd (x (a + r + 1))) :
    (2 : ℤ) ^ (∑ i ∈ range r, e (a + i) + e (a + r)) ∣ x a - x b ∧
      ¬ (2 : ℤ) ^ (∑ i ∈ range r, e (a + i) + e (a + r) + 1) ∣ x a - x b := by
  set P := ∑ i ∈ range r, e (a + i)
  have hid := run_identity h a b r hr
  obtain ⟨w, hw, hw'⟩ := mismatch h hlt ha
  -- 3^{r+1} (x_a − x_b) = 2^{P + e} w
  have key : (3 : ℤ) ^ (r + 1) * (x a - x b) = 2 ^ (P + e (a + r)) * w := by
    rw [pow_succ, pow_add, mul_comm ((3 : ℤ) ^ r) 3, mul_assoc, ← hid]
    linear_combination (2 : ℤ) ^ P * hw'
  constructor
  · have : (2 : ℤ) ^ (P + e (a + r)) ∣ (x a - x b) * 3 ^ (r + 1) :=
      ⟨w, by rw [mul_comm, key]⟩
    exact (coprime_two_three _ _).dvd_of_dvd_mul_right this
  · rintro ⟨k, hk⟩
    rw [hk, pow_succ] at key
    have : w = 2 * (3 ^ (r + 1) * k) := by
      have h0 : (2 : ℤ) ^ (P + e (a + r)) ≠ 0 := by positivity
      apply mul_left_cancel₀ h0; linear_combination -key
    exact (Int.not_even_iff_odd.2 hw) ⟨3 ^ (r + 1) * k, by rw [this]; ring⟩

end CollatzConjecture.PairValuation
