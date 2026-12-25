import Mathlib

namespace CollatzConjecture.ExcursionTailML

/- Abstract conditional core for lean-103333a1101c
(excursion tail + renewal conditional on ML).

The ML fiber-mixing input is an explicit hypothesis: for every
starting state `s` and length `l > 0`,
`Prob s l ≤ κ * U s / Real.sqrt l`.
Nothing here proves ML, identifies `Prob`/`U` with the frozen-pair
chain, or proves the sharp asymptotic; those are unproved links.
What is proved from the hypothesis alone:
(1) the stated tail bound itself, in `κ * U s / sqrt l` form;
(2) quadratic scaling: at length `m^2 * l` the bound gains `1 / m`;
(3) an `m`-excursion union bound `m * κ / sqrt x` when `U s ≤ 1`;
(4) a renewal convolution bound: if a renewal mass at length `l`
is a sum of `n` terms each bounded by the tail bound at `l`, it is
at most `n * κ * U s / sqrt l`;
(5) monotonicity of the bound in `l`. -/

/-- ML hypothesis, as a predicate on the abstract tail function. -/
def MLHypothesis (Prob : ℕ → ℝ → ℝ) (U : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ s : ℕ, ∀ l : ℝ, 0 < l → Prob s l ≤ κ * U s / Real.sqrt l

theorem tail_bound_of_ML {Prob : ℕ → ℝ → ℝ} {U : ℕ → ℝ} {κ : ℝ}
    (hML : MLHypothesis Prob U κ) (s : ℕ) {l : ℝ} (hl : 0 < l) :
    Prob s l ≤ κ * U s / Real.sqrt l :=
  hML s l hl

theorem tail_scaling {Prob : ℕ → ℝ → ℝ} {U : ℕ → ℝ} {κ : ℝ}
    (hML : MLHypothesis Prob U κ) (s : ℕ) {l m : ℝ}
    (hl : 0 < l) (hm : 0 < m) :
    Prob s (m ^ 2 * l) ≤ (κ * U s / m) / Real.sqrt l := by
  have h := hML s (m ^ 2 * l) (by positivity)
  have hsqrt : Real.sqrt (m ^ 2 * l) = m * Real.sqrt l := by
    rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  rw [hsqrt] at h
  refine h.trans_eq ?_
  field_simp

theorem excursion_union_bound {Prob : ℕ → ℝ → ℝ} {U : ℕ → ℝ} {κ : ℝ}
    (hML : MLHypothesis Prob U κ) (hκ : 0 ≤ κ)
    {m : ℕ} {x : ℝ} (hx : 0 < x)
    (hU : ∀ s : ℕ, U s ≤ 1) :
    (∑ s ∈ Finset.range m, Prob s x) ≤ m * κ / Real.sqrt x := by
  have hterm : ∀ s ∈ Finset.range m, Prob s x ≤ κ / Real.sqrt x := by
    intro s _
    refine (hML s x hx).trans ?_
    apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr hx).le
    · calc κ * U s ≤ κ * 1 := by
            apply mul_le_mul_of_nonneg_left (hU s) hκ
        _ = κ := mul_one κ
  calc (∑ s ∈ Finset.range m, Prob s x)
      ≤ ∑ _s ∈ Finset.range m, κ / Real.sqrt x :=
        Finset.sum_le_sum hterm
    _ = m * κ / Real.sqrt x := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

theorem renewal_bound {Prob : ℕ → ℝ → ℝ} {U : ℕ → ℝ} {κ : ℝ}
    (hML : MLHypothesis Prob U κ) (s : ℕ) {l : ℝ} (hl : 0 < l)
    {n : ℕ} {terms : ℕ → ℝ}
    (hterms : ∀ i ∈ Finset.range n, terms i ≤ Prob s l) :
    (∑ i ∈ Finset.range n, terms i) ≤ n * (κ * U s / Real.sqrt l) := by
  calc (∑ i ∈ Finset.range n, terms i)
      ≤ ∑ _i ∈ Finset.range n, κ * U s / Real.sqrt l := by
        apply Finset.sum_le_sum
        intro i hi
        exact (hterms i hi).trans (hML s l hl)
    _ = n * (κ * U s / Real.sqrt l) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem bound_antitone {κ U : ℝ} (hκU : 0 ≤ κ * U)
    {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (h : l₁ ≤ l₂) :
    κ * U / Real.sqrt l₂ ≤ κ * U / Real.sqrt l₁ := by
  apply div_le_div_of_nonneg_left hκU (Real.sqrt_pos.mpr hl₁)
  exact Real.sqrt_le_sqrt h

theorem tail_bound_of_ML_nonneg {Prob : ℕ → ℝ → ℝ} {U : ℕ → ℝ} {κ : ℝ}
    (hML : MLHypothesis Prob U κ) (hκ : 0 ≤ κ) (hU : ∀ s, 0 ≤ U s)
    (s : ℕ) {l : ℝ} (hl : 0 < l) (hProb : 0 ≤ Prob s l) :
    Prob s l ≤ κ * U s / Real.sqrt l ∧ 0 ≤ κ * U s / Real.sqrt l := by
  refine ⟨hML s l hl, ?_⟩
  exact div_nonneg (mul_nonneg hκ (hU s)) (Real.sqrt_nonneg l)

end CollatzConjecture.ExcursionTailML
