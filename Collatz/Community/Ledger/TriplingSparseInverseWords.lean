import Mathlib

namespace CollatzConjecture.TriplingSparseInverseWords

def odds : List Bool → ℕ
  | [] => 0
  | false::w => odds w
  | true::w => odds w + 1

def evens : List Bool → ℕ
  | [] => 0
  | false::w => evens w + 1
  | true::w => evens w

def inverse : List Bool → ℚ → ℚ
  | [], x => x
  | false::w, x => 2 * inverse w x
  | true::w, x => (2 * inverse w x - 1) / 3

theorem length_sum (w : List Bool) : w.length = odds w + evens w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [List.length_cons,odds,evens,ih] <;> omega

theorem signed_bounds (w : List Bool) :
    -(2:ℚ)^(evens w) ≤ inverse w (-1) ∧ inverse w (-1) ≤ -1 := by
  induction w with
  | nil => norm_num [evens,inverse]
  | cons b w ih =>
    obtain ⟨hl,hu⟩ := ih
    cases b
    · simp only [evens,inverse,pow_succ]
      constructor <;> linarith
    · simp only [evens,inverse]
      constructor <;> linarith

theorem displacement (w : List Bool) (x y : ℚ) :
    (3:ℚ)^(odds w) * (inverse w x - inverse w y) = 2^w.length*(x-y) := by
  induction w with
  | nil => simp [odds,inverse]
  | cons b w ih =>
    cases b <;> simp only [odds,inverse,List.length_cons,pow_succ] <;>
      linear_combination 2 * ih

theorem suffix_seed (w : List Bool) (Y : ℤ)
    (repr : (Y:ℚ) = 102 * (3:ℚ)^(evens w) + inverse w (-1)) :
    0 < Y ∧ ((Y ≤ 152) → evens w = 0 ∧ Y = 101) := by
  obtain ⟨lo,hi⟩ := signed_bounds w
  have powcmp (e : ℕ) : (2:ℚ)^e ≤ (3:ℚ)^e := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have po : 0 < (3:ℚ)^(evens w) := by positivity
  have cm := powcmp (evens w)
  constructor
  · exact_mod_cast (show (0:ℚ)<Y by linarith)
  · intro bound
    have ub : (Y:ℚ)≤152 := by exact_mod_cast bound
    cases eh : evens w with
    | zero =>
      rw [eh] at lo repr
      norm_num at lo repr
      exact ⟨rfl, by exact_mod_cast (show (Y:ℚ)=101 by linarith)⟩
    | succ e =>
      rw [eh,pow_succ] at repr lo
      have base : (1:ℚ)≤3^e := one_le_pow₀ (by norm_num)
      have cmp := powcmp e
      exfalso
      linarith

end CollatzConjecture.TriplingSparseInverseWords
