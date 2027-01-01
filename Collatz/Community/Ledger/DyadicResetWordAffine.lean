import Mathlib

/-!
# Affine form of a reset word and the forced charged exponent (n-83ec3760d7)

A word `w : List Bool` acts on `ℚ` from the left: `false` is `x ↦ x / 2`, `true` is
`x ↦ (3x - 1) / 2`.  With `τ = w.length`, `J = odds w` and
`S w = ∑_k 2^{t_k} 3^{J-1-k}` (`t_k` the position of the `k`-th odd letter; here defined by
the recursion `S (true :: w) = 3^{J(w)} + 2 S w`, `S (false :: w) = 2 S w`):

* `run_affine`: `2^τ · run w M = 3^J M - S w`, i.e. `x_final = (3^J M - S)/2^τ`;
* `run_eq_endpoint_iff` (DRWE): `run w M = 2^{-τ}` iff `S w + 1 = M 3^J`;
* `charged_unique`: for `y > 0` and `ε ≤ 1/2` at most one `ℓ` has
  `1 < (3/2)^ℓ y < 1 + ε`; in particular for `ε = 2^{-14}`.
-/

namespace CollatzConjecture.DyadicResetWordAffine

/-- One letter: `false` halves, `true` is `x ↦ (3x - 1)/2`. -/
def step (b : Bool) (x : ℚ) : ℚ := if b then (3 * x - 1) / 2 else x / 2

/-- Apply the letters from the left. -/
def run : List Bool → ℚ → ℚ
  | [], x => x
  | b :: w, x => run w (step b x)

/-- Number of odd letters `J`. -/
def odds : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + odds w

/-- The offset `S = ∑_k 2^{t_k} 3^{J-1-k}`, by its recursion on the first letter. -/
def S : List Bool → ℕ
  | [] => 0
  | true :: w => 3 ^ odds w + 2 * S w
  | false :: w => 2 * S w

theorem run_affine (w : List Bool) (M : ℚ) :
    (2 : ℚ) ^ w.length * run w M = 3 ^ odds w * M - S w := by
  induction w generalizing M with
  | nil => simp [run, odds, S]
  | cons b w ih =>
    cases b
    · simp only [run, step, odds, S, List.length_cons, pow_succ, ite_false]
      have := ih (M / 2)
      push_cast
      linear_combination 2 * this
    · simp only [run, step, odds, S, List.length_cons, pow_succ, ite_true]
      have := ih ((3 * M - 1) / 2)
      push_cast
      linear_combination 2 * this

/-- `x_final = (3^J M - S)/2^τ`. -/
theorem run_eq (w : List Bool) (M : ℚ) :
    run w M = (3 ^ odds w * M - S w) / 2 ^ w.length := by
  rw [← run_affine, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

/-- DRWE: the endpoint is `2^{-τ}` exactly when `S + 1 = M 3^J`. -/
theorem run_eq_endpoint_iff (w : List Bool) (M : ℚ) :
    run w M = 1 / 2 ^ w.length ↔ (S w : ℚ) + 1 = M * 3 ^ odds w := by
  rw [run_eq, div_left_inj₀ (pow_ne_zero _ (by norm_num))]
  constructor <;> intro h <;> linarith

/-- For natural `M`, DRWE is the natural-number identity. -/
theorem run_eq_endpoint_iff_nat (w : List Bool) (M : ℕ) :
    run w M = 1 / 2 ^ w.length ↔ S w + 1 = M * 3 ^ odds w := by
  rw [run_eq_endpoint_iff]; exact_mod_cast Iff.rfl

/-- At most one charged exponent: consecutive values differ by the factor `3/2`. -/
theorem charged_unique {y ε : ℝ} (hy : 0 < y) (hε : ε ≤ 1 / 2) {l₁ l₂ : ℕ}
    (h₁ : 1 < (3 / 2 : ℝ) ^ l₁ * y ∧ (3 / 2 : ℝ) ^ l₁ * y < 1 + ε)
    (h₂ : 1 < (3 / 2 : ℝ) ^ l₂ * y ∧ (3 / 2 : ℝ) ^ l₂ * y < 1 + ε) : l₁ = l₂ := by
  have key : ∀ {a b : ℕ}, a < b → 1 < (3 / 2 : ℝ) ^ a * y →
      (3 / 2 : ℝ) ^ b * y < 1 + ε → False := by
    intro a b hab ha hb
    have hmono : (3 / 2 : ℝ) ^ (a + 1) ≤ (3 / 2) ^ b :=
      pow_le_pow_right₀ (by norm_num) hab
    have : (3 / 2 : ℝ) ^ (a + 1) * y ≤ (3 / 2) ^ b * y :=
      mul_le_mul_of_nonneg_right hmono hy.le
    rw [pow_succ] at this
    nlinarith
  rcases lt_trichotomy l₁ l₂ with h | h | h
  · exact (key h h₁.1 h₂.2).elim
  · exact h
  · exact (key h h₂.1 h₁.2).elim

/-- The case `ε = 2^{-14}` of n-83ec3760d7. -/
theorem charged_unique_14 {y : ℝ} (hy : 0 < y) {l₁ l₂ : ℕ}
    (h₁ : 1 < (3 / 2 : ℝ) ^ l₁ * y ∧ (3 / 2 : ℝ) ^ l₁ * y < 1 + 1 / 2 ^ 14)
    (h₂ : 1 < (3 / 2 : ℝ) ^ l₂ * y ∧ (3 / 2 : ℝ) ^ l₂ * y < 1 + 1 / 2 ^ 14) : l₁ = l₂ :=
  charged_unique hy (by norm_num) h₁ h₂

end CollatzConjecture.DyadicResetWordAffine
