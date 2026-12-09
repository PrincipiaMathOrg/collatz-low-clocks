import Collatz.Ledger.PhysicalOddCountLower
import Collatz.Ledger.ShortcutEndpointHarmonic

/-! # Signed harmonic weights at actual shortcut endpoints -/

namespace CollatzConjecture

open Finset Function

/-- For odd `q`, halve the even member of the pair `a`, `a + q`. -/
def shortcutEvenEndpointHalf (a q : ℕ) : ℕ :=
  (a + if Even a then 0 else q) / 2

theorem twice_shortcutEvenEndpointHalf (a q : ℕ) (hq : Odd q) :
    2 * shortcutEvenEndpointHalf a q = a + if Even a then 0 else q := by
  unfold shortcutEvenEndpointHalf
  by_cases ha : Even a
  · simp only [ite_eq_left ha, add_zero]
    obtain ⟨b, hb⟩ := ha
    omega
  · simp only [ite_eq_right ha]
    have haOdd : Odd a := Nat.not_even_iff_odd.mp ha
    obtain ⟨b, hb⟩ := haOdd
    obtain ⟨c, hc⟩ := hq
    omega

/-- The halved even child is the positive representative at the same ternary modulus. -/
theorem shortcutEvenEndpointHalf_rep {a q : ℕ} (ha : 0 < a) (haq : a ≤ q) (hq : Odd q) :
    0 < shortcutEvenEndpointHalf a q ∧ shortcutEvenEndpointHalf a q ≤ q ∧
      2 * shortcutEvenEndpointHalf a q ≡ a [MOD q] := by
  have h := twice_shortcutEvenEndpointHalf a q hq
  by_cases he : Even a
  · simp only [ite_eq_left he, add_zero] at h
    refine ⟨by omega, by omega, ?_⟩
    rw [h]
  · simp only [ite_eq_right he] at h
    refine ⟨by omega, by omega, ?_⟩
    rw [h, Nat.ModEq, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

/-- At one endpoint the centered parity weight is a reciprocal difference plus an odd remainder. -/
theorem shortcutEndpointCenteredReciprocal {a q : ℕ} (ha : 0 < a) (hq : Odd q) :
    (1 / (a : ℝ)) * (if Even a then -(1 / 2 : ℝ) else 1 / 2) =
      (1 / (a : ℝ) - 1 / (shortcutEvenEndpointHalf a q : ℝ)) / 2 +
        if Even a then 0 else 1 / ((a : ℝ) + q) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hqR : (0 : ℝ) ≤ q := by positivity
  have h := twice_shortcutEvenEndpointHalf a q hq
  by_cases he : Even a
  · simp only [ite_eq_left he, add_zero] at h ⊢
    have hR : 2 * (shortcutEvenEndpointHalf a q : ℝ) = a := by exact_mod_cast h
    have hhalf : (shortcutEvenEndpointHalf a q : ℝ) = (a : ℝ) / 2 := by linarith
    rw [hhalf]
    field_simp
    norm_num
  · simp only [ite_eq_right he] at h ⊢
    have hR : 2 * (shortcutEvenEndpointHalf a q : ℝ) = (a : ℝ) + q := by exact_mod_cast h
    have hhalf : (shortcutEvenEndpointHalf a q : ℝ) = ((a : ℝ) + q) / 2 := by linarith
    have hsum : (0 : ℝ) < (a : ℝ) + q := by linarith
    rw [hhalf]
    field_simp
    ring

/-- The signed endpoint statistic on the positive dyadic representatives. -/
noncomputable def shortcutEndpointOddContrast (t : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (2^t), shortcutSurvival t n / (n : ℝ) *
    (if Even (shortcutStep^[t] n) then -(1 / 2 : ℝ) else 1 / 2)

/-- The endpoint harmonic sum after multiplication by the inverse of two on each ternary modulus. -/
noncomputable def shortcutEvenEndpointHarmonicSum (t : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (2^t),
    let q : ℕ := 3^shortcutOddCount t n
    ((q : ℝ) / (2 : ℝ)^t) / (shortcutEvenEndpointHalf (shortcutStep^[t] n) q : ℝ)

/-- The bounded remainder of the signed endpoint statistic. -/
noncomputable def shortcutEndpointOddContrastRemainder (t : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (2^t),
    if Even (shortcutStep^[t] n) then 0 else
      ((3 : ℝ)^shortcutOddCount t n / (2 : ℝ)^t) /
        ((shortcutStep^[t] n : ℝ) + (3 : ℝ)^shortcutOddCount t n)

/-- An exact signed comparison of reciprocal endpoint sums. -/
theorem shortcutEndpointOddContrast_eq_harmonic_difference (t : ℕ) :
    shortcutEndpointOddContrast t =
      (shortcutEndpointHarmonicSum t - shortcutEvenEndpointHarmonicSum t) / 2 +
        shortcutEndpointOddContrastRemainder t := by
  unfold shortcutEndpointOddContrast shortcutEndpointHarmonicSum harmonicSum
    shortcutEvenEndpointHarmonicSum shortcutEndpointOddContrastRemainder
  rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  let a := shortcutStep^[t] n
  let q := 3^shortcutOddCount t n
  have hnPos : 0 < n := (mem_Icc.mp hn).1
  have ha : 0 < a := by
    obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate t n
    change 0 < shortcutStep^[t] n
    rw [← hj]
    exact iterate_collatzStep_pos hnPos j
  have hq : Odd q := by
    exact (show Odd (3 : ℕ) by decide).pow
  have hh := shortcutEndpointCenteredReciprocal ha hq
  have hqCast : (q : ℝ) = (3 : ℝ)^shortcutOddCount t n := by simp [q]
  rw [shortcutSurvival_div_eq_endpoint t hnPos, ← hqCast]
  change ((q : ℝ) / (2 : ℝ)^t) / (a : ℝ) *
      (if Even a then -(1 / 2 : ℝ) else 1 / 2) =
    (((q : ℝ) / (2 : ℝ)^t) / (a : ℝ) -
      ((q : ℝ) / (2 : ℝ)^t) / (shortcutEvenEndpointHalf a q : ℝ)) / 2 +
    if Even a then 0 else ((q : ℝ) / (2 : ℝ)^t) / ((a : ℝ) + q)
  by_cases he : Even a
  · simp only [ite_eq_left he, add_zero] at hh ⊢
    linear_combination ((q : ℝ) / (2 : ℝ)^t) * hh
  · simp only [ite_eq_right he] at hh ⊢
    linear_combination ((q : ℝ) / (2 : ℝ)^t) * hh

/-- The odd remainder contributes at most one over the entire dyadic block. -/
theorem shortcutEndpointOddContrastRemainder_bounds (t : ℕ) :
    0 ≤ shortcutEndpointOddContrastRemainder t ∧ shortcutEndpointOddContrastRemainder t ≤ 1 := by
  unfold shortcutEndpointOddContrastRemainder
  constructor
  · apply Finset.sum_nonneg
    intro n _
    split <;> positivity
  · calc
      _ ≤ ∑ _n ∈ Icc 1 (2^t), 1 / (2 : ℝ)^t := by
        apply Finset.sum_le_sum
        intro n _
        split
        · positivity
        · have hq : (0 : ℝ) < (3 : ℝ)^shortcutOddCount t n := by positivity
          have ha : (0 : ℝ) ≤ (shortcutStep^[t] n : ℝ) := by positivity
          have hd : (0 : ℝ) < (2 : ℝ)^t := by positivity
          rw [div_le_div_iff₀ (by linarith :
            0 < (shortcutStep^[t] n : ℝ) + (3 : ℝ)^shortcutOddCount t n) hd]
          rw [div_mul_cancel₀ _ hd.ne', one_mul]
          linarith
      _ = 1 := by simp [Nat.card_Icc, div_eq_mul_inv]

#print axioms twice_shortcutEvenEndpointHalf
#print axioms shortcutEvenEndpointHalf_rep
#print axioms shortcutEndpointCenteredReciprocal
#print axioms shortcutEndpointOddContrast_eq_harmonic_difference
#print axioms shortcutEndpointOddContrastRemainder_bounds

end CollatzConjecture
