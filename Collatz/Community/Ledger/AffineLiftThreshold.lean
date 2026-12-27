import Mathlib

/-!
# Affine lifts `2^e y = 3^o x + A`: exact residue class and exact descent threshold

Every block of `o` odd and `e` total halving letters acts on its residue class as
`y = (3^o x + A) / 2^e`.  This file gives the two exact facts used by the target mechanism.

* `lift_mod_const`: all outputs `y` of the same affine block agree mod `3^o`
  (the residue of `y` mod `3^o` is a constant of `(A, e, o)`, independent of the input `x`).
* `lift_iff` (two-sided): `y` is an output of the block iff `A ≤ 2^e y` and
  `2^e y ≡ A [MOD 3^o]`.  So the outputs fill exactly one residue class mod `3^o`
  (above the floor `A / 2^e`), no more and no less.
* `descent_iff` (no hypothesis): `y < x ↔ 3^o x + A < 2^e x`.
* `descent_threshold` (`3^o < 2^e`): `y < x ↔ A < (2^e - 3^o) x`, i.e. the exact threshold is
  `x > A / (2^e - 3^o)`; `fixed_iff`: `y = x ↔ A = (2^e - 3^o) x`.
* `no_descent` (`2^e ≤ 3^o`): `x ≤ y` always.
-/

namespace CollatzConjecture.AffineLiftThreshold

/-- Outputs of one affine block are congruent mod `3^o`. -/
theorem lift_mod_const {e o A x y x' y' : ℕ}
    (h : 2^e*y = 3^o*x + A) (h' : 2^e*y' = 3^o*x' + A) : y ≡ y' [MOD 3^o] := by
  have cop : Nat.gcd (3^o) (2^e) = 1 := Nat.Coprime.pow _ _ (by norm_num)
  have h1 : 2^e*y ≡ 2^e*y' [MOD 3^o] := by
    rw [h, h']
    exact Nat.ModEq.add_right _ (by simp [Nat.ModEq, Nat.mul_mod_right])
  exact Nat.ModEq.cancel_left_of_coprime cop h1

/-- Exact image of an affine block: one residue class mod `3^o`, above the floor. -/
theorem lift_iff {e o A y : ℕ} :
    (∃ x, 2^e*y = 3^o*x + A) ↔ A ≤ 2^e*y ∧ 2^e*y ≡ A [MOD 3^o] := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨by omega, ?_⟩
    rw [hx]
    calc 3^o*x + A ≡ 0 + A [MOD 3^o] :=
          Nat.ModEq.add_right _ (by simp [Nat.ModEq, Nat.mul_mod_right])
      _ = A := zero_add A
  · rintro ⟨hle, hm⟩
    have hd : 3^o ∣ 2^e*y - A := (Nat.modEq_iff_dvd' hle).mp hm.symm
    obtain ⟨x, hx⟩ := hd
    exact ⟨x, by omega⟩

/-- Descent, with no hypothesis on the exponents. -/
theorem descent_iff {e o A x y : ℕ} (h : 2^e*y = 3^o*x + A) :
    y < x ↔ 3^o*x + A < 2^e*x := by
  rw [← h]
  constructor
  · intro hl; exact Nat.mul_lt_mul_of_pos_left hl (by positivity)
  · intro hl; exact Nat.lt_of_mul_lt_mul_left hl

/-- Exact descent threshold when `3^o < 2^e`. -/
theorem descent_threshold {e o A x y : ℕ} (h : 2^e*y = 3^o*x + A) (hc : 3^o < 2^e) :
    y < x ↔ A < (2^e - 3^o)*x := by
  rw [descent_iff h, Nat.sub_mul]
  have : 3^o*x ≤ 2^e*x := Nat.mul_le_mul_right _ hc.le
  omega

/-- Exact fixed point when `3^o < 2^e`. -/
theorem fixed_iff {e o A x y : ℕ} (h : 2^e*y = 3^o*x + A) (hc : 3^o < 2^e) :
    y = x ↔ A = (2^e - 3^o)*x := by
  rw [Nat.sub_mul]
  have : 3^o*x ≤ 2^e*x := Nat.mul_le_mul_right _ hc.le
  constructor
  · rintro rfl; omega
  · intro hA
    have : 2^e*y = 2^e*x := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this

/-- No descent is possible when `2^e ≤ 3^o`. -/
theorem no_descent {e o A x y : ℕ} (h : 2^e*y = 3^o*x + A) (hc : 2^e ≤ 3^o) : x ≤ y := by
  by_contra hl'
  have hl : y < x := not_le.mp hl'
  have := (descent_iff h).mp hl
  have : 2^e*x ≤ 3^o*x := Nat.mul_le_mul_right _ hc
  omega

/-- The real-valued threshold: for `3^o < 2^e`, `y < x ↔ A/(2^e-3^o) < x`. -/
theorem descent_threshold_real {e o A x y : ℕ} (h : 2^e*y = 3^o*x + A) (hc : 3^o < 2^e) :
    y < x ↔ (A:ℝ)/((2:ℝ)^e - 3^o) < x := by
  have hpos : (0:ℝ) < (2:ℝ)^e - 3^o := by
    have : ((3^o:ℕ):ℝ) < ((2^e:ℕ):ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  rw [descent_threshold h hc, div_lt_iff₀ hpos]
  have hc' : ((2^e - 3^o : ℕ):ℝ) = (2:ℝ)^e - 3^o := by
    rw [Nat.cast_sub hc.le]; push_cast; ring
  constructor
  · intro hl
    have : ((A:ℕ):ℝ) < (((2^e - 3^o)*x : ℕ):ℝ) := by exact_mod_cast hl
    push_cast [Nat.cast_sub hc.le] at this; linarith
  · intro hl
    have : ((A:ℕ):ℝ) < (((2^e - 3^o)*x : ℕ):ℝ) := by
      push_cast [Nat.cast_sub hc.le]; linarith
    exact_mod_cast this

end CollatzConjecture.AffineLiftThreshold

#print axioms CollatzConjecture.AffineLiftThreshold.lift_iff
#print axioms CollatzConjecture.AffineLiftThreshold.descent_threshold_real
