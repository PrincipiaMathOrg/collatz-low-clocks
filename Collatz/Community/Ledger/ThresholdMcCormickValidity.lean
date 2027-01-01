import Mathlib

/-!
Threshold identity + McCormick validity (lean-040fc3ccb8da, thinking-d).
Abstract packaging only, no census objects:
(1) level <= t iff F_t <= 0 for positive weights (nonempty index set:
    for empty s, level = 0/0 = 0 and F_t = 0, so the iff fails for t < 0).
(2) The four McCormick envelope inequalities for w = x * y on a box.
(3) Capped-simplex extreme: a threshold (greedy-fill / water-filling)
    feasible point maximises a linear objective over the capped simplex;
    existence of the greedy point is an explicit hypothesis, optimality
    is proved.  Bounds al_b / R <= alpha_b <= R * al_b are a corollary.
Guard: the descriptive pin26 certification is NOT Lean-established by
this file; no identification with census/route objects is made.
-/

namespace Collatz.Community.Ledger.ThresholdMcCormickValidity

open Finset

/-- Weighted level: numerator sum w_i U_i max(0,N_i) over
denominator sum w_i U_i ph_i. -/
noncomputable def level {ι : Type*} (s : Finset ι) (w U ph N : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * U i * max 0 (N i)) / (∑ i ∈ s, w i * U i * ph i)

/-- Threshold form F_t = sum w_i U_i (max(0,N_i) - t * ph_i). -/
noncomputable def thresholdForm {ι : Type*} (s : Finset ι)
    (w U ph N : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, w i * U i * (max 0 (N i) - t * ph i)

theorem denominator_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w U ph : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hU : ∀ i ∈ s, 0 < U i)
    (hph : ∀ i ∈ s, 0 < ph i) :
    0 < ∑ i ∈ s, w i * U i * ph i := by
  apply Finset.sum_pos _ hs
  intro i hi
  exact mul_pos (mul_pos (hw i hi) (hU i hi)) (hph i hi)

theorem thresholdForm_eq {ι : Type*} (s : Finset ι) (w U ph N : ι → ℝ)
    (t : ℝ) :
    thresholdForm s w U ph N t =
      (∑ i ∈ s, w i * U i * max 0 (N i)) -
        t * (∑ i ∈ s, w i * U i * ph i) := by
  unfold thresholdForm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- (1) Threshold identity: level <= t iff F_t <= 0. -/
theorem level_le_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w U ph N : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hU : ∀ i ∈ s, 0 < U i)
    (hph : ∀ i ∈ s, 0 < ph i) (t : ℝ) :
    level s w U ph N ≤ t ↔ thresholdForm s w U ph N t ≤ 0 := by
  have hden : 0 < ∑ i ∈ s, w i * U i * ph i :=
    denominator_pos hs hw hU hph
  rw [thresholdForm_eq]
  unfold level
  rw [div_le_iff₀ hden]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Strict companion: F_t < 0 implies level < t. -/
theorem level_lt_of_thresholdForm_neg {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {w U ph N : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hU : ∀ i ∈ s, 0 < U i)
    (hph : ∀ i ∈ s, 0 < ph i) {t : ℝ}
    (hF : thresholdForm s w U ph N t < 0) :
    level s w U ph N < t := by
  have hden : 0 < ∑ i ∈ s, w i * U i * ph i :=
    denominator_pos hs hw hU hph
  rw [thresholdForm_eq] at hF
  unfold level
  rw [div_lt_iff₀ hden]
  linarith

/-- (2) McCormick envelope validity: the four linear inequalities
for w = x * y when x ∈ [xl, xu] and y ∈ [yl, yu]. -/
theorem mccormick {x y xl xu yl yu : ℝ}
    (hxl : xl ≤ x) (hxu : x ≤ xu) (hyl : yl ≤ y) (hyu : y ≤ yu) :
    xl * y + yl * x - xl * yl ≤ x * y ∧
    xu * y + yu * x - xu * yu ≤ x * y ∧
    x * y ≤ xl * y + yu * x - xl * yu ∧
    x * y ≤ xu * y + yl * x - xu * yl := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hyl),
      mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hyu),
      mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hyu),
      mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hyl)]

/-- (3) Capped-simplex extreme, threshold form: if alpha is feasible
(lo <= alpha <= hi, sum alpha = 1) and is a greedy-fill point at
threshold lam (coef above lam filled to hi, coef below lam left at lo),
then alpha maximises sum coef * beta over all feasible beta. -/
theorem cappedSimplex_max_of_threshold {ι : Type*} (s : Finset ι)
    {coef lo hi alpha : ι → ℝ} {lam : ℝ}
    (halpha_lo : ∀ i ∈ s, lo i ≤ alpha i)
    (halpha_hi : ∀ i ∈ s, alpha i ≤ hi i)
    (halpha_sum : ∑ i ∈ s, alpha i = 1)
    (hfill_hi : ∀ i ∈ s, lam < coef i → alpha i = hi i)
    (hfill_lo : ∀ i ∈ s, coef i < lam → alpha i = lo i)
    {beta : ι → ℝ}
    (hbeta_lo : ∀ i ∈ s, lo i ≤ beta i)
    (hbeta_hi : ∀ i ∈ s, beta i ≤ hi i)
    (hbeta_sum : ∑ i ∈ s, beta i = 1) :
    ∑ i ∈ s, coef i * beta i ≤ ∑ i ∈ s, coef i * alpha i := by
  have hterm : ∀ i ∈ s,
      coef i * beta i - coef i * alpha i ≤ lam * (beta i - alpha i) := by
    intro i hi
    have hprod : (coef i - lam) * (beta i - alpha i) ≤ 0 := by
      rcases lt_trichotomy (coef i) lam with h | h | h
      · have h1 : coef i - lam ≤ 0 := by linarith
        have h2 : 0 ≤ beta i - alpha i := by
          rw [hfill_lo i hi h]; linarith [hbeta_lo i hi]
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
      · rw [h]; simp
      · have h1 : 0 ≤ coef i - lam := by linarith
        have h2 : beta i - alpha i ≤ 0 := by
          rw [hfill_hi i hi h]; linarith [hbeta_hi i hi]
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    nlinarith [hprod]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum
  have hlam : ∑ i ∈ s, lam * (beta i - alpha i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hbeta_sum, halpha_sum]
    simp
  rw [hlam] at hsum
  linarith [hsum]

/-- Existence form: given a greedy-fill (threshold) feasible point as an
explicit hypothesis, a maximiser of the linear objective over the
capped simplex exists and is that point.  Construction of the greedy
point itself is the hypothesis, per the delegate goal. -/
theorem cappedSimplex_exists_max {ι : Type*} (s : Finset ι)
    {coef lo hi alpha : ι → ℝ} {lam : ℝ}
    (halpha_lo : ∀ i ∈ s, lo i ≤ alpha i)
    (halpha_hi : ∀ i ∈ s, alpha i ≤ hi i)
    (halpha_sum : ∑ i ∈ s, alpha i = 1)
    (hfill_hi : ∀ i ∈ s, lam < coef i → alpha i = hi i)
    (hfill_lo : ∀ i ∈ s, coef i < lam → alpha i = lo i) :
    ∃ alpha' : ι → ℝ,
      (∀ i ∈ s, lo i ≤ alpha' i) ∧ (∀ i ∈ s, alpha' i ≤ hi i) ∧
      (∑ i ∈ s, alpha' i = 1) ∧
      ∀ beta : ι → ℝ, (∀ i ∈ s, lo i ≤ beta i) →
        (∀ i ∈ s, beta i ≤ hi i) → (∑ i ∈ s, beta i = 1) →
        ∑ i ∈ s, coef i * beta i ≤ ∑ i ∈ s, coef i * alpha' i :=
  ⟨alpha, halpha_lo, halpha_hi, halpha_sum,
    fun beta hlo hhi hsum =>
      cappedSimplex_max_of_threshold s halpha_lo halpha_hi halpha_sum
        hfill_hi hfill_lo hlo hhi hsum⟩

/-- Capped bounds al_b / R <= alpha_b <= R * al_b (al_b > 0, R >= 1)
specialisation of the threshold extreme principle. -/
theorem cappedSimplex_max_cappedBounds {ι : Type*} (s : Finset ι)
    {coef al alpha beta : ι → ℝ} {R lam : ℝ}
    (halpha_lo : ∀ i ∈ s, al i / R ≤ alpha i)
    (halpha_hi : ∀ i ∈ s, alpha i ≤ R * al i)
    (halpha_sum : ∑ i ∈ s, alpha i = 1)
    (hfill_hi : ∀ i ∈ s, lam < coef i → alpha i = R * al i)
    (hfill_lo : ∀ i ∈ s, coef i < lam → alpha i = al i / R)
    (hbeta_lo : ∀ i ∈ s, al i / R ≤ beta i)
    (hbeta_hi : ∀ i ∈ s, beta i ≤ R * al i)
    (hbeta_sum : ∑ i ∈ s, beta i = 1) :
    ∑ i ∈ s, coef i * beta i ≤ ∑ i ∈ s, coef i * alpha i :=
  cappedSimplex_max_of_threshold s halpha_lo halpha_hi halpha_sum
    hfill_hi hfill_lo hbeta_lo hbeta_hi hbeta_sum

/-- The capped interval is nonempty when al > 0 and R >= 1. -/
theorem cappedBounds_le {al R : ℝ} (hal : 0 < al) (hR : 1 ≤ R) :
    al / R ≤ R * al := by
  have hRpos : 0 < R := by linarith
  rw [div_le_iff₀ hRpos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hR) (le_of_lt hal),
    mul_le_mul_of_nonneg_right hR (le_of_lt hal)]

end Collatz.Community.Ledger.ThresholdMcCormickValidity
