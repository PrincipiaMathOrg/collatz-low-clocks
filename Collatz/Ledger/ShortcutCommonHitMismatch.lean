import Collatz.Ledger.OddRunUnits
import Collatz.Ledger.ShortcutCriticalEntryTail

/-! # An exact relative mismatch identity for unequal-clock paths -/

namespace CollatzConjecture

open Function

/-- The linear term, in the shifted coordinate, of an actual shortcut prefix. -/
noncomputable def shortcutShiftedLinearTerm (t x : ℕ) : ℝ :=
  (3 : ℝ) ^ shortcutOddCount t x * ((x : ℝ) + 1) / 2 ^ t

/-- The additive term after dividing the shifted affine numerator by its clock denominator. -/
noncomputable def shortcutShiftedNormalizedOffset (t x : ℕ) : ℝ :=
  (shortcutShiftedCorrection t x : ℝ) / 2 ^ t

theorem shortcutShiftedLinearTerm_pos (t x : ℕ) :
    0 < shortcutShiftedLinearTerm t x := by
  unfold shortcutShiftedLinearTerm
  positivity

theorem shortcutShiftedLinearTerm_add_offset (t x : ℕ) :
    shortcutShiftedLinearTerm t x + shortcutShiftedNormalizedOffset t x =
      ((shortcutStep^[t] x : ℕ) : ℝ) + 1 := by
  have ht := shortcutShifted_affine t x
  rw [shortcutSlope_eq_three_pow] at ht
  have h : (2 : ℝ) ^ t * (((shortcutStep^[t] x : ℕ) : ℝ) + 1) =
      (3 : ℝ) ^ shortcutOddCount t x * ((x : ℝ) + 1) +
        (shortcutShiftedCorrection t x : ℝ) := by exact_mod_cast ht
  unfold shortcutShiftedLinearTerm shortcutShiftedNormalizedOffset
  rw [← add_div, ← h]
  field_simp

/-- Uniform reciprocal packing prevents the affine linear term of an escaping
    start from being arbitrarily small relative to the shifted endpoint. -/
theorem shortcutShiftedLinearTerm_controls_height_of_unbounded {x : ℕ}
    (hx : 0 < x) (hu : HasUnboundedOrbit x) (t : ℕ) :
    (((shortcutStep^[t] x : ℕ) : ℝ) + 1) ≤
      2 * Real.exp (300 * (99 / 50 : ℝ) ^ 10) * shortcutShiftedLinearTerm t x := by
  have hstates (j : ℕ) : 1 ≤ shortcutStep^[j] x := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j x
    rw [← hi]
    have hp := iterate_collatzStep_pos hx i
    omega
  have hb := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower
    (k := t) (a := 0) hx hu (fun j _ => by simpa using hstates j)
  rw [pow_zero, mul_one] at hb
  let g : ℝ := (3 : ℝ) ^ shortcutOddCount t x / 2 ^ t
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hlin : g * ((x : ℝ) + 1) = shortcutShiftedLinearTerm t x := by
    unfold g shortcutShiftedLinearTerm
    ring
  have he : (shortcutStep^[t] x : ℝ) ≤
      Real.exp (300 * (99 / 50 : ℝ) ^ 10) * shortcutShiftedLinearTerm t x := calc
    _ = Real.exp (∑ j ∈ Finset.range t, shortcutLogCorrection (shortcutStep^[j] x)) *
        (g * (x : ℝ)) := by rw [shortcutHeight_eq_coefficient_mul_exp hx t]; unfold g; ring
    _ ≤ Real.exp (300 * (99 / 50 : ℝ) ^ 10) * (g * (x : ℝ)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (by positivity)
    _ ≤ _ := by
      rw [← hlin]
      gcongr
      linarith
  have h1 : (1 : ℝ) ≤ (shortcutStep^[t] x : ℝ) := by exact_mod_cast hstates t
  linarith only [he, h1]

/-- The ratio of the linear terms uses just two signed clock differences and
    the rational ratio of the shifted inputs. -/
theorem shortcutShiftedLinearTerm_ratio (s t a b : ℕ) :
    shortcutShiftedLinearTerm s a / shortcutShiftedLinearTerm t b =
      ((2 : ℝ) ^ ((t : ℤ) - (s : ℤ))) *
        ((3 : ℝ) ^ ((shortcutOddCount s a : ℤ) - (shortcutOddCount t b : ℤ))) *
        (((a : ℝ) + 1) / ((b : ℝ) + 1)) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  simp only [zpow_natCast]
  unfold shortcutShiftedLinearTerm
  field_simp

/-- At an actual common hit the absolute offset mismatch is the relative
    difference of the linear terms multiplied by the second linear term. -/
theorem shortcutShiftedOffset_commonHit_abs_eq {s t a b : ℕ}
    (hhit : shortcutStep^[s] a = shortcutStep^[t] b) :
    |shortcutShiftedNormalizedOffset t b - shortcutShiftedNormalizedOffset s a| =
      shortcutShiftedLinearTerm t b *
        |shortcutShiftedLinearTerm s a / shortcutShiftedLinearTerm t b - 1| := by
  have hsa := shortcutShiftedLinearTerm_add_offset s a
  have htb := shortcutShiftedLinearTerm_add_offset t b
  rw [hhit] at hsa
  have hdiff : shortcutShiftedNormalizedOffset t b - shortcutShiftedNormalizedOffset s a =
      shortcutShiftedLinearTerm s a - shortcutShiftedLinearTerm t b := by linarith
  have hpos := shortcutShiftedLinearTerm_pos t b
  calc
    _ = |shortcutShiftedLinearTerm t b *
        (shortcutShiftedLinearTerm s a / shortcutShiftedLinearTerm t b - 1)| := by
      rw [hdiff]
      congr 1
      field_simp [hpos.ne']
    _ = _ := by rw [abs_mul, abs_of_pos hpos]

/-- A relative separation input, for example a linear-form estimate, transfers
    to an absolute mismatch lower bound along actual paths. -/
theorem shortcutShiftedOffset_commonHit_lower {s t a b : ℕ} {c η : ℝ}
    (hhit : shortcutStep^[s] a = shortcutStep^[t] b) (hη : 0 ≤ η)
    (hlinear : c * (((shortcutStep^[t] b : ℕ) : ℝ) + 1) ≤ shortcutShiftedLinearTerm t b)
    (hrelative : η ≤
      |((2 : ℝ) ^ ((t : ℤ) - (s : ℤ))) *
        ((3 : ℝ) ^ ((shortcutOddCount s a : ℤ) - (shortcutOddCount t b : ℤ))) *
        (((a : ℝ) + 1) / ((b : ℝ) + 1)) - 1|) :
    c * (((shortcutStep^[t] b : ℕ) : ℝ) + 1) * η ≤
      |shortcutShiftedNormalizedOffset t b - shortcutShiftedNormalizedOffset s a| := by
  rw [shortcutShiftedOffset_commonHit_abs_eq hhit, shortcutShiftedLinearTerm_ratio]
  exact mul_le_mul hlinear hrelative hη (shortcutShiftedLinearTerm_pos t b).le

#print axioms shortcutShiftedLinearTerm_pos
#print axioms shortcutShiftedLinearTerm_add_offset
#print axioms shortcutShiftedLinearTerm_controls_height_of_unbounded
#print axioms shortcutShiftedLinearTerm_ratio
#print axioms shortcutShiftedOffset_commonHit_abs_eq
#print axioms shortcutShiftedOffset_commonHit_lower

end CollatzConjecture
