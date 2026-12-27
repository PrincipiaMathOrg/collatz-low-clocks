import Mathlib.Tactic

/-!
# Multiplicative renormalisation perturbation (abstract row form)

A nonnegative row `x` is perturbed relatively,
`(1-eps) * x i ≤ x' i ≤ (1+eps) * x i` with `0 ≤ eps < 1`, then
row-normalised, then renormalised over a column subset.  With
`r = (1+eps)/(1-eps)`: zeros are preserved, the normalised entries
satisfy `Pb' ≤ r * Pb` and `Pb ≤ r * Pb'` entrywise (so the ratio lies
in `[1/r, r]` where `Pb > 0`), `|Pb' - Pb| ≤ r - 1`, and the two-stage
renormalisation satisfies `|renorm Pb' - renorm Pb| ≤ r^2 - 1`
entrywise.  No census values or persistence is proved.
-/

namespace RenormPerturbation

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Normalise `x` over the finset `s`. -/
noncomputable def normOver (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  x i / ∑ j ∈ s, x j

theorem normOver_nonneg {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ normOver s x i :=
  div_nonneg (hx i) (Finset.sum_nonneg fun j _ => hx j)

theorem normOver_le_one {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {i : ι} (hi : i ∈ s) : normOver s x i ≤ 1 := by
  unfold normOver
  rcases eq_or_lt_of_le (Finset.sum_nonneg (s := s) fun j _ => hx j) with h | h
  · rw [← h]; simp
  · rw [div_le_one h]
    exact Finset.single_le_sum (fun j _ => hx j) hi

/-- Core two-sided comparison: if `y' ≤ c * y` and `y ≤ c * y'`
entrywise with `c ≥ 1`, renormalising over `s` moves entries by at
most `c^2 - 1`. -/
theorem normOver_abs_le {s : Finset ι} {y y' : ι → ℝ} {c : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hy' : ∀ i, 0 ≤ y' i) (hc : 1 ≤ c)
    (hrel : ∀ i, y' i ≤ c * y i ∧ y i ≤ c * y' i)
    (hS : 0 < ∑ j ∈ s, y j) {i : ι} (hi : i ∈ s) :
    |normOver s y' i - normOver s y i| ≤ c ^ 2 - 1 := by
  have hc0 : (0:ℝ) < c := lt_of_lt_of_le one_pos hc
  have hS' : 0 < ∑ j ∈ s, y' j := by
    have h1 : ∑ j ∈ s, y j ≤ c * ∑ j ∈ s, y' j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hrel j).2
    have h2 : (∑ j ∈ s, y j) / c ≤ ∑ j ∈ s, y' j := by
      rw [div_le_iff₀ hc0]; linarith [h1]
    linarith [div_pos hS hc0]
  have hupper : normOver s y' i ≤ c ^ 2 * normOver s y i := by
    unfold normOver
    have h1 : ∑ j ∈ s, y j ≤ c * ∑ j ∈ s, y' j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hrel j).2
    rw [div_le_iff₀ hS']
    calc y' i ≤ c * y i := (hrel i).1
      _ = c ^ 2 * (y i / ∑ j ∈ s, y j) * (∑ j ∈ s, y j) / c := by
          field_simp
      _ ≤ c ^ 2 * (y i / ∑ j ∈ s, y j) * (∑ j ∈ s, y' j) := by
          have hnn : 0 ≤ c ^ 2 * (y i / ∑ j ∈ s, y j) := by
            apply mul_nonneg (sq_nonneg c)
            exact div_nonneg (hy i) hS.le
          have h2 : (∑ j ∈ s, y j) / c ≤ ∑ j ∈ s, y' j := by
            rw [div_le_iff₀ hc0]; linarith [h1]
          calc c ^ 2 * (y i / ∑ j ∈ s, y j) * (∑ j ∈ s, y j) / c
              = (c ^ 2 * (y i / ∑ j ∈ s, y j)) * ((∑ j ∈ s, y j) / c) := by
                ring
            _ ≤ (c ^ 2 * (y i / ∑ j ∈ s, y j)) * (∑ j ∈ s, y' j) :=
                mul_le_mul_of_nonneg_left h2 hnn
  have hlower : normOver s y i ≤ c ^ 2 * normOver s y' i := by
    unfold normOver
    have h1 : ∑ j ∈ s, y' j ≤ c * ∑ j ∈ s, y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hrel j).1
    rw [div_le_iff₀ hS]
    calc y i ≤ c * y' i := (hrel i).2
      _ = c ^ 2 * (y' i / ∑ j ∈ s, y' j) * (∑ j ∈ s, y' j) / c := by
          field_simp
      _ ≤ c ^ 2 * (y' i / ∑ j ∈ s, y' j) * (∑ j ∈ s, y j) := by
          have hnn : 0 ≤ c ^ 2 * (y' i / ∑ j ∈ s, y' j) := by
            apply mul_nonneg (sq_nonneg c)
            exact div_nonneg (hy' i) hS'.le
          have h2 : (∑ j ∈ s, y' j) / c ≤ ∑ j ∈ s, y j := by
            rw [div_le_iff₀ hc0]; linarith [h1]
          calc c ^ 2 * (y' i / ∑ j ∈ s, y' j) * (∑ j ∈ s, y' j) / c
              = (c ^ 2 * (y' i / ∑ j ∈ s, y' j)) * ((∑ j ∈ s, y' j) / c) := by
                ring
            _ ≤ (c ^ 2 * (y' i / ∑ j ∈ s, y' j)) * (∑ j ∈ s, y j) :=
                mul_le_mul_of_nonneg_left h2 hnn
  have hz : normOver s y i ≤ 1 := normOver_le_one hy hi
  have hz' : normOver s y' i ≤ 1 := normOver_le_one hy' hi
  have hznn : 0 ≤ normOver s y i := normOver_nonneg hy i
  have hz'nn : 0 ≤ normOver s y' i := normOver_nonneg hy' i
  have hc2 : (1:ℝ) ≤ c ^ 2 := one_le_pow₀ hc
  rw [abs_sub_le_iff]
  constructor
  · have h1 : normOver s y' i - normOver s y i
        ≤ (c ^ 2 - 1) * normOver s y i := by linarith [hupper]
    have h2 : (c ^ 2 - 1) * normOver s y i ≤ c ^ 2 - 1 := by
      have := mul_le_mul_of_nonneg_left hz (by linarith : (0:ℝ) ≤ c ^ 2 - 1)
      simpa using this
    linarith
  · have h1 : normOver s y i - normOver s y' i
        ≤ (c ^ 2 - 1) * normOver s y' i := by linarith [hlower]
    have h2 : (c ^ 2 - 1) * normOver s y' i ≤ c ^ 2 - 1 := by
      have := mul_le_mul_of_nonneg_left hz' (by linarith : (0:ℝ) ≤ c ^ 2 - 1)
      simpa using this
    linarith

variable {x x' : ι → ℝ} {eps : ℝ}

/-- (1) Zeros are preserved under relative perturbation. -/
theorem zero_preserved (heps0 : 0 ≤ eps) (heps : eps < 1)
    (hrel : ∀ i, (1 - eps) * x i ≤ x' i ∧ x' i ≤ (1 + eps) * x i)
    (i : ι) (hx : 0 ≤ x i) : x' i = 0 ↔ x i = 0 := by
  constructor
  · intro h
    have h1 := (hrel i).1
    rw [h] at h1
    by_contra hne
    have hpos : 0 < x i := lt_of_le_of_ne hx (Ne.symm hne)
    have := mul_pos (show (0:ℝ) < 1 - eps by linarith) hpos
    linarith
  · intro h
    have h1 := (hrel i).1
    have h2 := (hrel i).2
    rw [h] at h1 h2
    simp at h1 h2
    linarith

/-- Sum comparison under relative perturbation. -/
theorem sum_bounds {s : Finset ι}
    (hrel : ∀ i, (1 - eps) * x i ≤ x' i ∧ x' i ≤ (1 + eps) * x i) :
    (1 - eps) * (∑ j ∈ s, x j) ≤ ∑ j ∈ s, x' j
      ∧ (∑ j ∈ s, x' j) ≤ (1 + eps) * (∑ j ∈ s, x j) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hrel j).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hrel j).2

/-- (2) Normalised comparison: with `r = (1+eps)/(1-eps)`,
`Pb' ≤ r * Pb`, `Pb ≤ r * Pb'`, and `|Pb' - Pb| ≤ r - 1`. -/
theorem normalised_bounds {s : Finset ι}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (hrel : ∀ i, (1 - eps) * x i ≤ x' i ∧ x' i ≤ (1 + eps) * x i)
    (hS : 0 < ∑ j ∈ s, x j) {i : ι} (hi : i ∈ s) :
    normOver s x' i ≤ ((1 + eps) / (1 - eps)) * normOver s x i
      ∧ normOver s x i ≤ ((1 + eps) / (1 - eps)) * normOver s x' i
      ∧ |normOver s x' i - normOver s x i| ≤ (1 + eps) / (1 - eps) - 1 := by
  have h1e : (0:ℝ) < 1 - eps := by linarith
  have h1pe : (0:ℝ) < 1 + eps := by linarith
  obtain ⟨hSlo, hShi⟩ := sum_bounds (s := s) hrel
  have hS' : 0 < ∑ j ∈ s, x' j := by
    have : (0:ℝ) < (1 - eps) * ∑ j ∈ s, x j := mul_pos h1e hS
    linarith
  have hr : (1:ℝ) ≤ (1 + eps) / (1 - eps) := by
    rw [le_div_iff₀ h1e]; linarith
  have hupper : normOver s x' i ≤ ((1 + eps) / (1 - eps)) * normOver s x i := by
    unfold normOver
    rw [div_le_iff₀ hS']
    calc x' i ≤ (1 + eps) * x i := (hrel i).2
      _ = ((1 + eps) / (1 - eps)) * (x i / ∑ j ∈ s, x j)
            * ((1 - eps) * ∑ j ∈ s, x j) := by
          field_simp
      _ ≤ ((1 + eps) / (1 - eps)) * (x i / ∑ j ∈ s, x j)
            * (∑ j ∈ s, x' j) := by
          apply mul_le_mul_of_nonneg_left hSlo
          apply mul_nonneg (div_nonneg h1pe.le h1e.le)
          exact div_nonneg (hx i) hS.le
  have hlower : normOver s x i ≤ ((1 + eps) / (1 - eps)) * normOver s x' i := by
    unfold normOver
    rw [div_le_iff₀ hS]
    calc x i ≤ x' i / (1 - eps) := by
          rw [le_div_iff₀ h1e]
          have h := (hrel i).1
          linarith [h]
      _ = ((1 + eps) / (1 - eps)) * (x' i / ∑ j ∈ s, x' j)
            * ((∑ j ∈ s, x' j) / (1 + eps)) := by
          field_simp
      _ ≤ ((1 + eps) / (1 - eps)) * (x' i / ∑ j ∈ s, x' j)
            * (∑ j ∈ s, x j) := by
          apply mul_le_mul_of_nonneg_left _ _
          · rw [div_le_iff₀ h1pe]
            have h := hShi
            nlinarith [h]
          · apply mul_nonneg (div_nonneg h1pe.le h1e.le)
            exact div_nonneg (hx' i) hS'.le
  refine ⟨hupper, hlower, ?_⟩
  have hz : normOver s x i ≤ 1 := normOver_le_one hx hi
  have hz' : normOver s x' i ≤ 1 := normOver_le_one hx' hi
  rw [abs_sub_le_iff]
  constructor
  · have h1 : normOver s x' i - normOver s x i
        ≤ ((1 + eps) / (1 - eps) - 1) * normOver s x i := by linarith [hupper]
    have h2 : ((1 + eps) / (1 - eps) - 1) * normOver s x i
        ≤ (1 + eps) / (1 - eps) - 1 := by
      have := mul_le_mul_of_nonneg_left hz (by linarith : (0:ℝ) ≤ (1 + eps) / (1 - eps) - 1)
      simpa using this
    linarith
  · have h1 : normOver s x i - normOver s x' i
        ≤ ((1 + eps) / (1 - eps) - 1) * normOver s x' i := by linarith [hlower]
    have h2 : ((1 + eps) / (1 - eps) - 1) * normOver s x' i
        ≤ (1 + eps) / (1 - eps) - 1 := by
      have := mul_le_mul_of_nonneg_left hz' (by linarith : (0:ℝ) ≤ (1 + eps) / (1 - eps) - 1)
      simpa using this
    linarith

/-- (3) Two-stage composition: normalise over `s`, then renormalise
over `T ⊆ s`; entrywise error at most `r^2 - 1`. -/
theorem renorm_composition {s T : Finset ι}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (hrel : ∀ i, (1 - eps) * x i ≤ x' i ∧ x' i ≤ (1 + eps) * x i)
    (hS : 0 < ∑ j ∈ s, x j) (hT : 0 < ∑ j ∈ T, normOver s x j)
    {i : ι} (hi : i ∈ T) (his : i ∈ s) :
    |normOver T (normOver s x') i - normOver T (normOver s x) i|
      ≤ ((1 + eps) / (1 - eps)) ^ 2 - 1 := by
  have h1e : (0:ℝ) < 1 - eps := by linarith
  have h1pe : (0:ℝ) < 1 + eps := by linarith
  have hr : (1:ℝ) ≤ (1 + eps) / (1 - eps) := by
    rw [le_div_iff₀ h1e]; linarith
  apply normOver_abs_le (fun j => normOver_nonneg hx j)
    (fun j => normOver_nonneg hx' j) hr _ hT hi
  intro j
  by_cases hjs : j ∈ s
  · obtain ⟨h1, h2, _⟩ := normalised_bounds hx hx' heps0 heps1 hrel hS hjs
    exact ⟨h1, h2⟩
  · -- off-support entries: both normalised values still compare via sums
    obtain ⟨hSlo, hShi⟩ := sum_bounds (s := s) hrel
    have hS' : 0 < ∑ k ∈ s, x' k := by
      have : (0:ℝ) < (1 - eps) * ∑ k ∈ s, x k := mul_pos h1e hS
      linarith
    constructor
    · unfold normOver
      rw [div_le_iff₀ hS']
      calc x' j ≤ (1 + eps) * x j := (hrel j).2
        _ = ((1 + eps) / (1 - eps)) * (x j / ∑ k ∈ s, x k)
              * ((1 - eps) * ∑ k ∈ s, x k) := by
            field_simp
        _ ≤ ((1 + eps) / (1 - eps)) * (x j / ∑ k ∈ s, x k)
              * (∑ k ∈ s, x' k) := by
            apply mul_le_mul_of_nonneg_left hSlo
            apply mul_nonneg (div_nonneg h1pe.le h1e.le)
            exact div_nonneg (hx j) hS.le
    · unfold normOver
      rw [div_le_iff₀ hS]
      calc x j ≤ x' j / (1 - eps) := by
            rw [le_div_iff₀ h1e]
            have h := (hrel j).1
            linarith [h]
        _ = ((1 + eps) / (1 - eps)) * (x' j / ∑ k ∈ s, x' k)
              * ((∑ k ∈ s, x' k) / (1 + eps)) := by
            field_simp
        _ ≤ ((1 + eps) / (1 - eps)) * (x' j / ∑ k ∈ s, x' k)
              * (∑ k ∈ s, x k) := by
            apply mul_le_mul_of_nonneg_left _ _
            · rw [div_le_iff₀ h1pe]
              nlinarith [hShi]
            · apply mul_nonneg (div_nonneg h1pe.le h1e.le)
              exact div_nonneg (hx' j) hS'.le

/-- (4) Numeric corollary: `eps ≤ 4.27e-6` gives `r^2 - 1 ≤ 1.71e-5`. -/
theorem numeric_eta (heps0 : 0 ≤ eps) (heps : eps ≤ 427 / 100000000) :
    ((1 + eps) / (1 - eps)) ^ 2 - 1 ≤ 171 / 10000000 := by
  have heps1 : eps < 1 := by linarith
  have h1e : (0:ℝ) < 1 - eps := by linarith
  have hmono : (1 + eps) / (1 - eps)
      ≤ (1 + 427 / 100000000) / (1 - 427 / 100000000) := by
    have hcoef : (1 + 427 / 100000000 : ℝ) / (1 - 427 / 100000000)
        = 100000427 / 99999573 := by norm_num
    rw [div_le_iff₀ h1e, hcoef]
    have h := mul_le_mul_of_nonneg_right heps
      (show (0:ℝ) ≤ 200000000 / 99999573 by norm_num)
    have hval : (427 / 100000000 : ℝ) * (200000000 / 99999573)
        = 854 / 99999573 := by norm_num
    have hexp : (100000427 / 99999573 : ℝ) * (1 - eps)
        = 100000427 / 99999573 - eps * (100000427 / 99999573) := by ring
    rw [hexp]
    have hsum : eps + eps * (100000427 / 99999573 : ℝ)
        = eps * (200000000 / 99999573) := by ring
    have hratio : (100000427 / 99999573 : ℝ) = 1 + 854 / 99999573 := by
      norm_num
    linarith [h, hval, hsum, hratio]
  have hnn : (0:ℝ) ≤ (1 + eps) / (1 - eps) :=
    div_nonneg (by linarith) h1e.le
  have hsq : ((1 + eps) / (1 - eps)) ^ 2
      ≤ ((1 + 427 / 100000000) / (1 - 427 / 100000000)) ^ 2 :=
    pow_le_pow_left₀ hnn hmono 2
  have hnum : ((1 + 427 / 100000000 : ℝ) / (1 - 427 / 100000000)) ^ 2 - 1
      ≤ 171 / 10000000 := by norm_num
  linarith


end RenormPerturbation
