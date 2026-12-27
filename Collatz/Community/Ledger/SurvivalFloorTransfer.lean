import Mathlib

/-!
# Sharp survival-floor transfer and the amplification/composition dichotomy

Source: n-84200ff8c5 (abstract finite-row package); part lean-784eb2b061da. Rows `i ∈ F`, survival
`S i > 0`, signed mass `x i`, ratio `r i = |x i| / S i`. Pointwise bounds replace `max`.
Census, persistence and gamma are not asserted.
-/

namespace SurvivalFloorTransfer

/-- The ratio `r = |x| / S`. -/
noncomputable def ratio (S x : ℝ) : ℝ := |x| / S

/-- **(1)** `S · r = |x|`. -/
theorem mul_ratio {S : ℝ} (x : ℝ) (hS : 0 < S) : S * ratio S x = |x| := by
  unfold ratio
  field_simp

/-- **(2) Transfer.** A survival floor `s` and a mass bound `w` give `r i ≤ w / s` on every row. -/
theorem ratio_le {ι : Type*} (F : Finset ι) (S x : ι → ℝ) {s w : ℝ} (hs : 0 < s)
    (hS : ∀ i ∈ F, s ≤ S i) (hx : ∀ i ∈ F, |x i| ≤ w) :
    ∀ i ∈ F, ratio (S i) (x i) ≤ w / s := by
  intro i hi
  have hSi : 0 < S i := lt_of_lt_of_le hs (hS i hi)
  unfold ratio
  rw [div_le_div_iff₀ hSi hs]
  have h1 := hS i hi
  have h2 := hx i hi
  have h0 := abs_nonneg (x i)
  nlinarith

/-- **(2) Sharpness.** A single row with `S = s`, `x = w ≥ 0` attains `r = w / s`. -/
theorem ratio_sharp {s w : ℝ} (hw : 0 ≤ w) : ratio s w = w / s := by
  unfold ratio
  rw [abs_of_nonneg hw]

/-- **(2) Floor necessity.** If `0 < s < w / D` the row `S = s`, `x = w` has `r > D`. -/
theorem floor_necessary {s w D : ℝ} (hs : 0 < s) (hD : 0 < D) (hw : 0 < w) (hsw : s < w / D) :
    D < ratio s w := by
  rw [ratio_sharp hw.le, lt_div_iff₀ hs]
  have := (lt_div_iff₀ hD).mp hsw
  linarith

/-- **(3) No finite transfer without a floor.** -/
theorem no_transfer_without_floor (C : ℝ) (hC : 0 < C) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / C ∧ C / 1000 < (1 / 1000) / S := by
  refine ⟨1 / (2 * C), by positivity, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hC (by linarith)
  · have h : (1 / 1000 : ℝ) / (1 / (2 * C)) = C / 500 := by
      rw [div_div_eq_mul_div, div_one]; ring
    rw [h]
    linarith

/-- **(4) Classification.** With `D, Sp, S > 0` and `|x| / S > D`, exactly one of amplification
(`|x| ≤ D·Sp ∧ S < |x| / D`) and composition (`D·Sp < |x|`) holds. -/
theorem dichotomy {D Sp S x : ℝ} (hD : 0 < D) (_hSp : 0 < Sp) (hS : 0 < S)
    (h : D < |x| / S) :
    ((|x| ≤ D * Sp ∧ S < |x| / D) ∧ ¬ (D * Sp < |x|)) ∨
      ((D * Sp < |x|) ∧ ¬ (|x| ≤ D * Sp ∧ S < |x| / D)) := by
  have hSx : S < |x| / D := by
    rw [lt_div_iff₀ hD]
    have := (lt_div_iff₀ hS).mp h
    linarith
  by_cases hc : |x| ≤ D * Sp
  · exact Or.inl ⟨⟨hc, hSx⟩, not_lt.mpr hc⟩
  · exact Or.inr ⟨not_le.mp hc, fun h' => hc h'.1⟩

/-- **(4)** Exhaustive form. -/
theorem dichotomy_exhaustive {D Sp S x : ℝ} (hD : 0 < D) (hSp : 0 < Sp) (hS : 0 < S)
    (h : D < |x| / S) :
    (|x| ≤ D * Sp ∧ S < |x| / D) ∨ D * Sp < |x| := by
  rcases dichotomy hD hSp hS h with h1 | h1
  · exact Or.inl h1.1
  · exact Or.inr h1.1

/-- **(4)** Exclusive form. -/
theorem dichotomy_exclusive {D Sp x S : ℝ} :
    ¬ ((|x| ≤ D * Sp ∧ S < |x| / D) ∧ D * Sp < |x|) := by
  rintro ⟨⟨h1, _⟩, h2⟩
  linarith

/-- Instance `D = 1/80 = 0.0125` of the classification. -/
theorem dichotomy_0125 {Sp S x : ℝ} (hSp : 0 < Sp) (hS : 0 < S) (h : (1 / 80 : ℝ) < |x| / S) :
    (|x| ≤ 1 / 80 * Sp ∧ S < |x| / (1 / 80)) ∨ 1 / 80 * Sp < |x| :=
  dichotomy_exhaustive (by norm_num) hSp hS h

end SurvivalFloorTransfer
