import Mathlib

namespace CollatzConjecture.JensenRefinementDefect

open Finset

/-- Positive part of a real number. -/
noncomputable def posPart (x : ℝ) : ℝ := max 0 x

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_left hx

theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_right hx

theorem posPart_pos {x : ℝ} : 0 < posPart x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    push Not at hx
    rw [posPart_of_nonpos hx] at h
    exact lt_irrefl 0 h
  · intro h
    rw [posPart_of_nonneg h.le]
    exact h

theorem sub_eq_posPart_sub_posPart_neg (x : ℝ) :
    x = posPart x - posPart (-x) := by
  by_cases hx : 0 ≤ x
  · rw [posPart_of_nonneg hx, posPart_of_nonpos (by linarith)]
    ring
  · push Not at hx
    rw [posPart_of_nonpos hx.le, posPart_of_nonneg (by linarith : (0:ℝ) ≤ -x)]
    ring

/-- Per-cell Jensen inequality for the positive part, in unnormalised form.
`Φ = ∑ φ` is the total subcell weight and `rbar` the `φ`-weighted average
residual.  The proof is the exact decomposition `D = P - N` where
`P = ∑ φ (r-B)₊`, `N = ∑ φ (B-r)₊`, so `Φ (rbar-B)₊ = max 0 D ≤ P`. -/
theorem cell_posPart_le {κ : Type*} (t : Finset κ) (φ r : κ → ℝ) (B : ℝ)
    (hφ : ∀ j ∈ t, 0 < φ j) (ht : t.Nonempty) :
    (∑ j ∈ t, φ j) * posPart ((∑ j ∈ t, φ j * r j) / (∑ j ∈ t, φ j) - B)
      ≤ ∑ j ∈ t, φ j * posPart (r j - B) := by
  set Φ := ∑ j ∈ t, φ j with hΦdef
  have hΦ : 0 < Φ := Finset.sum_pos hφ ht
  set P := ∑ j ∈ t, φ j * posPart (r j - B) with hPdef
  set N := ∑ j ∈ t, φ j * posPart (B - r j) with hNdef
  have hP : 0 ≤ P :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hφ j hj).le (posPart_nonneg _)
  have hN : 0 ≤ N :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hφ j hj).le (posPart_nonneg _)
  have hD : (∑ j ∈ t, φ j * r j) - Φ * B = P - N := by
    rw [hPdef, hNdef, ← Finset.sum_sub_distrib]
    rw [hΦdef, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := sub_eq_posPart_sub_posPart_neg (r j - B)
    have hneg : -(r j - B) = B - r j := by ring
    rw [hneg] at h
    have h2 := congrArg (fun x => φ j * x) h
    linarith [h2]
  have havg : (∑ j ∈ t, φ j * r j) / Φ - B = (P - N) / Φ := by
    field_simp
    linarith [hD]
  rw [havg]
  by_cases hPN : 0 ≤ P - N
  · rw [posPart_of_nonneg (by positivity : (0:ℝ) ≤ (P - N) / Φ)]
    rw [mul_div_cancel₀ _ hΦ.ne']
    linarith
  · push Not at hPN
    rw [posPart_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg hPN.le hΦ.le)]
    simp [hP]

/-- Per-cell equality holds iff the subcell residuals do not strictly
straddle `B`. -/
theorem cell_posPart_eq_iff {κ : Type*} (t : Finset κ) (φ r : κ → ℝ) (B : ℝ)
    (hφ : ∀ j ∈ t, 0 < φ j) (ht : t.Nonempty) :
    (∑ j ∈ t, φ j) * posPart ((∑ j ∈ t, φ j * r j) / (∑ j ∈ t, φ j) - B)
        = ∑ j ∈ t, φ j * posPart (r j - B)
      ↔ ¬ ((∃ j ∈ t, r j < B) ∧ (∃ k ∈ t, B < r k)) := by
  set Φ := ∑ j ∈ t, φ j with hΦdef
  have hΦ : 0 < Φ := Finset.sum_pos hφ ht
  set P := ∑ j ∈ t, φ j * posPart (r j - B) with hPdef
  set N := ∑ j ∈ t, φ j * posPart (B - r j) with hNdef
  have hP : 0 ≤ P :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hφ j hj).le (posPart_nonneg _)
  have hN : 0 ≤ N :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hφ j hj).le (posPart_nonneg _)
  have hD : (∑ j ∈ t, φ j * r j) - Φ * B = P - N := by
    rw [hPdef, hNdef, ← Finset.sum_sub_distrib]
    rw [hΦdef, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := sub_eq_posPart_sub_posPart_neg (r j - B)
    have hneg : -(r j - B) = B - r j := by ring
    rw [hneg] at h
    have h2 := congrArg (fun x => φ j * x) h
    linarith [h2]
  have havg : (∑ j ∈ t, φ j * r j) / Φ - B = (P - N) / Φ := by
    field_simp
    linarith [hD]
  have hP0 : P = 0 ↔ ∀ j ∈ t, r j ≤ B := by
    constructor
    · intro h j hj
      by_contra hr
      push Not at hr
      have hterm : 0 < φ j * posPart (r j - B) :=
        mul_pos (hφ j hj) (posPart_pos.mpr (by linarith))
      have hle : φ j * posPart (r j - B) ≤ P :=
        Finset.single_le_sum
          (fun i hi => mul_nonneg (hφ i hi).le (posPart_nonneg _)) hj
      linarith
    · intro h
      apply Finset.sum_eq_zero
      intro j hj
      rw [posPart_of_nonpos (by linarith [h j hj] : r j - B ≤ 0)]
      ring
  have hN0 : N = 0 ↔ ∀ j ∈ t, B ≤ r j := by
    constructor
    · intro h j hj
      by_contra hr
      push Not at hr
      have hterm : 0 < φ j * posPart (B - r j) :=
        mul_pos (hφ j hj) (posPart_pos.mpr (by linarith))
      have hle : φ j * posPart (B - r j) ≤ N :=
        Finset.single_le_sum
          (fun i hi => mul_nonneg (hφ i hi).le (posPart_nonneg _)) hj
      linarith
    · intro h
      apply Finset.sum_eq_zero
      intro j hj
      rw [posPart_of_nonpos (by linarith [h j hj] : B - r j ≤ 0)]
      ring
  have hmain : Φ * posPart ((P - N) / Φ) = P ↔ P = 0 ∨ N = 0 := by
    by_cases hPN : 0 ≤ P - N
    · rw [posPart_of_nonneg (by positivity : (0:ℝ) ≤ (P - N) / Φ),
        mul_div_cancel₀ _ hΦ.ne']
      constructor
      · intro h; right; linarith
      · rintro (h | h) <;> linarith
    · push Not at hPN
      rw [posPart_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hPN.le hΦ.le)]
      simp only [mul_zero]
      constructor
      · intro h; left; exact h.symm
      · rintro (h | h)
        · exact h.symm
        · linarith
  rw [havg]
  constructor
  · intro h
    rw [hmain] at h
    rintro ⟨⟨j, hj, hrj⟩, ⟨k, hk, hrk⟩⟩
    rcases h with hPz | hNz
    · exact absurd (hP0.mp hPz k hk) (by linarith)
    · exact absurd (hN0.mp hNz j hj) (by linarith)
  · intro h
    rw [hmain]
    by_cases hall : ∀ j ∈ t, r j ≤ B
    · left; exact hP0.mpr hall
    · right
      apply hN0.mpr
      intro j hj
      by_contra hr
      push Not at hr
      apply h
      constructor
      · exact ⟨j, hj, hr⟩
      · push Not at hall
        obtain ⟨k, hk, hrk⟩ := hall
        exact ⟨k, hk, hrk⟩

/-- Global Jensen refinement inequality: refining coarse cells into subcells
cannot lower the defect functional
`E = ∑ᵢ wᵢ (rᵢ - B)₊` when coarse residuals are `φ`-weighted averages of
subcell residuals.  No census constants; `w` need only be nonnegative
(the normalisation `∑ w = 1` is not used). -/
theorem E_coarse_le_E_sub {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ)
    (φ r : ι → κ → ℝ) (w : ι → ℝ) (B : ℝ)
    (hφ : ∀ i ∈ s, ∀ j ∈ t i, 0 < φ i j)
    (ht : ∀ i ∈ s, (t i).Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * posPart
        ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
      ≤ ∑ i ∈ s, w i *
          ((∑ j ∈ t i, φ i j * posPart (r i j - B)) / (∑ j ∈ t i, φ i j)) := by
  apply Finset.sum_le_sum
  intro i hi
  have hΦ : 0 < ∑ j ∈ t i, φ i j := Finset.sum_pos (hφ i hi) (ht i hi)
  have hcell := cell_posPart_le (t i) (φ i) (r i) B (hφ i hi) (ht i hi)
  have hdiv : posPart
        ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
      ≤ (∑ j ∈ t i, φ i j * posPart (r i j - B)) / (∑ j ∈ t i, φ i j) := by
    rw [le_div_iff₀ hΦ]
    calc posPart ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
          * (∑ j ∈ t i, φ i j)
        = (∑ j ∈ t i, φ i j) * posPart
            ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B) := by ring
      _ ≤ ∑ j ∈ t i, φ i j * posPart (r i j - B) := hcell
  exact mul_le_mul_of_nonneg_left hdiv (hw i hi)

/-- Equality in the global refinement inequality holds iff no
positive-weight coarse cell has subcell residuals strictly straddling `B`. -/
theorem E_coarse_eq_E_sub_iff {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ)
    (φ r : ι → κ → ℝ) (w : ι → ℝ) (B : ℝ)
    (hφ : ∀ i ∈ s, ∀ j ∈ t i, 0 < φ i j)
    (ht : ∀ i ∈ s, (t i).Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * posPart
        ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
      = ∑ i ∈ s, w i *
          ((∑ j ∈ t i, φ i j * posPart (r i j - B)) / (∑ j ∈ t i, φ i j)))
      ↔ ∀ i ∈ s, 0 < w i →
          ¬ ((∃ j ∈ t i, r i j < B) ∧ (∃ k ∈ t i, B < r i k)) := by
  have hterm : ∀ i ∈ s,
      w i * posPart ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
        ≤ w i * ((∑ j ∈ t i, φ i j * posPart (r i j - B))
            / (∑ j ∈ t i, φ i j)) := by
    intro i hi
    have hΦ : 0 < ∑ j ∈ t i, φ i j := Finset.sum_pos (hφ i hi) (ht i hi)
    have hcell := cell_posPart_le (t i) (φ i) (r i) B (hφ i hi) (ht i hi)
    have hdiv : posPart
          ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
        ≤ (∑ j ∈ t i, φ i j * posPart (r i j - B)) / (∑ j ∈ t i, φ i j) := by
      rw [le_div_iff₀ hΦ]
      calc posPart ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
            * (∑ j ∈ t i, φ i j)
          = (∑ j ∈ t i, φ i j) * posPart
              ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B) := by ring
        _ ≤ ∑ j ∈ t i, φ i j * posPart (r i j - B) := hcell
    exact mul_le_mul_of_nonneg_left hdiv (hw i hi)
  constructor
  · intro h i hi hwi
    have heq := (Finset.sum_eq_sum_iff_of_le hterm).mp h i hi
    have hcell_eq : posPart
          ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
        = (∑ j ∈ t i, φ i j * posPart (r i j - B)) / (∑ j ∈ t i, φ i j) :=
      mul_left_cancel₀ hwi.ne' heq
    have hΦ : 0 < ∑ j ∈ t i, φ i j := Finset.sum_pos (hφ i hi) (ht i hi)
    have hunnorm : (∑ j ∈ t i, φ i j) * posPart
          ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
        = ∑ j ∈ t i, φ i j * posPart (r i j - B) := by
      rw [hcell_eq, mul_div_cancel₀ _ hΦ.ne']
    exact (cell_posPart_eq_iff (t i) (φ i) (r i) B (hφ i hi) (ht i hi)).mp
      hunnorm
  · intro h
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hwi : w i = 0
    · rw [hwi]; ring
    · have hwi' : 0 < w i := lt_of_le_of_ne (hw i hi) (Ne.symm hwi)
      have hunnorm := (cell_posPart_eq_iff (t i) (φ i) (r i) B
        (hφ i hi) (ht i hi)).mpr (h i hi hwi')
      have hΦ : 0 < ∑ j ∈ t i, φ i j := Finset.sum_pos (hφ i hi) (ht i hi)
      have hcell_eq : posPart
            ((∑ j ∈ t i, φ i j * r i j) / (∑ j ∈ t i, φ i j) - B)
          = (∑ j ∈ t i, φ i j * posPart (r i j - B)) / (∑ j ∈ t i, φ i j) := by
        rw [← hunnorm, mul_div_cancel_left₀ _ hΦ.ne']
      rw [hcell_eq]

end CollatzConjecture.JensenRefinementDefect
