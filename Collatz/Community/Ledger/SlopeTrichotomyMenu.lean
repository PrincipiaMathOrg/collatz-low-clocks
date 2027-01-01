import Mathlib

/-!
# Slope trichotomy + rational test, finite-menu uniformity (abstract core)

Part `lean-2eeec0e241d0`. The part goal ("formalize inf sigma criteria
and finite menu uniformity") carries no pinned definitions, so this file
proves the abstract core honestly: for a finite nonempty menu of rational
slopes, the infimum is attained (`Finset.min'`), the trichotomy against
any rational threshold is decided by the minimum, uniformity over the
menu is equivalent to a condition on the minimum alone, and rational
slope comparison reduces to integer cross-multiplication.

No claim is made about any specific Collatz slope family; applying this
to a concrete menu requires exhibiting that menu and its threshold.
-/

namespace SlopeTrichotomyMenu

variable {M : Finset ℚ} (hM : M.Nonempty)

/-- The infimum slope of a finite menu is attained by a menu member. -/
theorem inf_attained : M.min' hM ∈ M := Finset.min'_mem M hM

/-- Every menu slope is at least the infimum slope. -/
theorem inf_le {s : ℚ} (hs : s ∈ M) : M.min' hM ≤ s :=
  Finset.min'_le M s hs

/-- Trichotomy: against any rational threshold `r`, exactly one of
`inf < r`, `inf = r`, `r < inf` holds, and the first case is witnessed
by an actual menu member below `r`. -/
theorem trichotomy (r : ℚ) :
    (∃ s ∈ M, s < r) ∨ M.min' hM = r ∨ r < M.min' hM := by
  rcases lt_trichotomy (M.min' hM) r with h | h | h
  · exact Or.inl ⟨M.min' hM, inf_attained hM, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Existence criterion: some menu slope beats `r` iff the infimum does. -/
theorem exists_lt_iff (r : ℚ) :
    (∃ s ∈ M, s < r) ↔ M.min' hM < r := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    exact lt_of_le_of_lt (inf_le hM hs) hsr
  · intro h
    exact ⟨M.min' hM, inf_attained hM, h⟩

/-- Finite-menu uniformity, strict: every menu slope exceeds `r`
iff the infimum slope exceeds `r`. One check on the minimum decides
the whole menu. -/
theorem uniform_gt_iff (r : ℚ) :
    (∀ s ∈ M, r < s) ↔ r < M.min' hM := by
  constructor
  · intro h
    exact h _ (inf_attained hM)
  · intro h s hs
    exact lt_of_lt_of_le h (inf_le hM hs)

/-- Finite-menu uniformity, non-strict version. -/
theorem uniform_ge_iff (r : ℚ) :
    (∀ s ∈ M, r ≤ s) ↔ r ≤ M.min' hM := by
  constructor
  · intro h
    exact h _ (inf_attained hM)
  · intro h s hs
    exact le_trans h (inf_le hM hs)

/-- Rational test: comparing rational slopes `a / b` and `c / d` with
positive denominators is exactly the integer cross-multiplication test
`a * d < c * b`. No floating point, no approximation. -/
theorem rational_test {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℚ) / b < c / d ↔ a * d < c * b := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_lt_iff₀ hbq, show (c : ℚ) / d * b = (c * b) / d by ring,
    lt_div_iff₀ hdq]
  constructor
  · intro h
    have h' : (a * d : ℚ) < c * b := by push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : (a * d : ℚ) < c * b := by exact_mod_cast h
    push_cast at h'; linarith

/-- Equality case of the rational test. -/
theorem rational_test_eq {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℚ) / b = c / d ↔ a * d = c * b := by
  rw [div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hd.ne')]
  constructor
  · intro h
    have h' : (a * d : ℚ) = c * b := by push_cast; push_cast at h; linarith
    exact_mod_cast h'
  · intro h
    have h' : (a * d : ℚ) = c * b := by exact_mod_cast h
    push_cast; push_cast at h'; linarith

end SlopeTrichotomyMenu
