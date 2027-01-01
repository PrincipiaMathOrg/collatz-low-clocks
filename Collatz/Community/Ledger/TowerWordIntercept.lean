import Mathlib

/-!
# Word-intercept lemma (lean-7a68ed3ec908 (a), n-e18125b9d6 §1)

For the shortcut map (`x ↦ x/2` on an even step, `x ↦ (3x+1)/2` on an odd step) applied along a
word `w` of length `p` with `r` even steps at positions `e_0 < … < e_{r-1}`:
`T^p x = (3^(p-r)/2^p)(x + I)`, `I = 1 + ∑_j 3^j (2/3)^(e_j) - 3^r (2/3)^p` over `ℚ`.
Here `j` is the number of even steps before position `e_j`, written `r w e_j`.
-/

namespace CollatzConjecture.WordIntercept


open Finset

/-- One step; `true` = even step. -/
def step : Bool → ℚ → ℚ
  | true, y => y / 2
  | false, y => (3 * y + 1) / 2

/-- Number of even steps among positions `< n`. -/
def r (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => r w n + if w n then 1 else 0

def run (w : ℕ → Bool) : ℕ → ℚ → ℚ
  | 0, x => x
  | n + 1, x => step (w n) (run w n x)

/-- The intercept `I = 1 + ∑_{even positions i} 3^(r_i) (2/3)^i - 3^r (2/3)^p`. -/
def I (w : ℕ → Bool) (p : ℕ) : ℚ :=
  1 + ∑ i ∈ range p, (if w i then (3 : ℚ) ^ r w i * (2 / 3) ^ i else 0) - 3 ^ r w p * (2 / 3) ^ p

theorem r_le (w : ℕ → Bool) : ∀ n, r w n ≤ n
  | 0 => le_rfl
  | n + 1 => by have := r_le w n; simp only [r]; split_ifs <;> omega

theorem run_eq (w : ℕ → Bool) : ∀ (p : ℕ) (x : ℚ),
    run w p x = 3 ^ (p - r w p) / 2 ^ p * (x + I w p)
  | 0, x => by simp [run, I, r]
  | p + 1, x => by
    have ih := run_eq w p x
    have hr := r_le w p
    have h3 : (3 : ℚ) ^ p = 3 ^ (p - r w p) * 3 ^ r w p := by
      rw [← pow_add]; congr 1; omega
    have e23 : ((2 : ℚ) / 3) ^ p = 2 ^ p / (3 ^ (p - r w p) * 3 ^ r w p) := by rw [div_pow, h3]
    simp only [run, I, r, sum_range_succ] at ih ⊢
    rw [ih]
    set S := ∑ i ∈ range p, (if w i = true then (3 : ℚ) ^ r w i * (2 / 3) ^ i else 0)
    have hA : (0 : ℚ) < 3 ^ (p - r w p) := by positivity
    have hR : (0 : ℚ) < 3 ^ r w p := by positivity
    cases hw : w p
    · simp only [step, Bool.false_eq_true, if_false, add_zero]
      rw [show p + 1 - r w p = (p - r w p) + 1 by omega, pow_succ (3 : ℚ) (p - r w p),
        pow_succ (2 : ℚ) p, pow_succ ((2 : ℚ) / 3) p, e23]
      field_simp
      ring
    · simp only [step, if_true]
      rw [show p + 1 - (r w p + 1) = p - r w p by omega, pow_succ (3 : ℚ) (r w p),
        pow_succ (2 : ℚ) p, pow_succ ((2 : ℚ) / 3) p, e23]
      field_simp
      ring

/-- (b) BZ identity: with `I_B = 1 + S_B - 2^p₂/3^a₂`, `I_Z = 1 + 9 LHS - 2^p₂/3^(a₂+13)` and the
tau equation `S_B = 6 + 3^15 (LHS - 1)`, one has `I_B - 7 = 3^13 (I_Z - 10)`. -/
theorem bz_identity {S_B LHS I_B I_Z : ℚ} {p₂ a₂ : ℕ}
    (hB : I_B = 1 + S_B - 2 ^ p₂ / 3 ^ a₂)
    (hZ : I_Z = 1 + 9 * LHS - 2 ^ p₂ / 3 ^ (a₂ + 13))
    (htau : S_B = 6 + 3 ^ 15 * (LHS - 1)) :
    I_B - 7 = 3 ^ 13 * (I_Z - 10) := by
  rw [hB, hZ, htau, pow_add]
  field_simp
  ring

end CollatzConjecture.WordIntercept
