import Mathlib

/-!
# Weighted channel-ratio finite differences and the weight-drift bound

Source: thinking-c 0f3f slice 1, part lean-653793d911da.

Finite channels `i ∈ s`, weights `w i, w' i`, rates `r i = N i / D i`, `r' i = N' i / D' i`.

* `rate_sub`: `N'/D' - N/D = (N' - N)/D' - N (D' - D)/(D D')` for `D, D' ≠ 0`.
* `decomposition` (a): for any constant `c`,
  `∑ w'(c - r') - ∑ w(c - r) = ∑ (w' - w)(c - r) - ∑ w' [(N' - N)/D' - N (D' - D)/(D D')]`.
  Only `D i ≠ 0` and `D' i ≠ 0` are used; no condition on the weights.
  `decomposition_of_pos` states it under the part's hypotheses (`w, w' ≥ 0` summing to `1`,
  `D, D' > 0`).
* `abs_sum_mul_le_of_sum_eq_zero`: if `∑ c = 0` then `|∑ c d| ≤ (max d - min d)/2 · ∑ |c|`.
* `weight_drift_le` (b): if `∑ w' = ∑ w` then
  `|∑ (w' - w) d| ≤ (max d - min d)/2 · ∑ |w' - w|`; `weight_drift_le_of_prob` states it for
  two probability vectors. `weight_drift_sharp`: equality for two channels.
* `weight_drift_le_spread`: for probability vectors, `|∑ (w' - w) d| ≤ max d - min d`
  (with `sum_abs_sub_le_two`: `∑ |w' - w| ≤ 2`).
-/

namespace WeightedRatioDrift

open Finset

/-- Finite difference of a ratio. -/
theorem rate_sub (N N' D D' : ℝ) (hD : D ≠ 0) (hD' : D' ≠ 0) :
    N' / D' - N / D = (N' - N) / D' - N * (D' - D) / (D * D') := by
  field_simp
  ring

/-- Rate form: `∑ w'(c - r') - ∑ w(c - r) = ∑ (w' - w)(c - r) - ∑ w' (r' - r)`. -/
theorem decomposition_rates {ι : Type*} (s : Finset ι) (w w' r r' : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, w' i * (c - r' i) - ∑ i ∈ s, w i * (c - r i) =
      ∑ i ∈ s, (w' i - w i) * (c - r i) - ∑ i ∈ s, w' i * (r' i - r i) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

/-- **(a) Exact decomposition.** -/
theorem decomposition {ι : Type*} (s : Finset ι) (w w' N N' D D' : ι → ℝ) (c : ℝ)
    (hD : ∀ i ∈ s, D i ≠ 0) (hD' : ∀ i ∈ s, D' i ≠ 0) :
    ∑ i ∈ s, w' i * (c - N' i / D' i) - ∑ i ∈ s, w i * (c - N i / D i) =
      ∑ i ∈ s, (w' i - w i) * (c - N i / D i) -
        ∑ i ∈ s, w' i * ((N' i - N i) / D' i - N i * (D' i - D i) / (D i * D' i)) := by
  rw [decomposition_rates]
  congr 1
  exact sum_congr rfl (fun i hi => by rw [rate_sub _ _ _ _ (hD i hi) (hD' i hi)])

/-- (a) under the part's hypotheses: probability weights and positive denominators. -/
theorem decomposition_of_pos {ι : Type*} (s : Finset ι) (w w' N N' D D' : ι → ℝ) (c : ℝ)
    (_hw : ∀ i ∈ s, 0 ≤ w i) (_hw' : ∀ i ∈ s, 0 ≤ w' i) (_hw1 : ∑ i ∈ s, w i = 1)
    (_hw1' : ∑ i ∈ s, w' i = 1) (hD : ∀ i ∈ s, 0 < D i) (hD' : ∀ i ∈ s, 0 < D' i) :
    ∑ i ∈ s, w' i * (c - N' i / D' i) - ∑ i ∈ s, w i * (c - N i / D i) =
      ∑ i ∈ s, (w' i - w i) * (c - N i / D i) -
        ∑ i ∈ s, w' i * ((N' i - N i) / D' i - N i * (D' i - D i) / (D i * D' i)) :=
  decomposition s w w' N N' D D' c (fun i hi => (hD i hi).ne') (fun i hi => (hD' i hi).ne')

/-- Zero-sum coefficients see only the oscillation of `d`:
`∑ c = 0 → |∑ c d| ≤ (sup d - inf d)/2 · ∑ |c|`. -/
theorem abs_sum_mul_le_of_sum_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (c d : ι → ℝ) (hc : ∑ i ∈ s, c i = 0) :
    |∑ i ∈ s, c i * d i| ≤ (s.sup' hs d - s.inf' hs d) / 2 * ∑ i ∈ s, |c i| := by
  set m := (s.sup' hs d + s.inf' hs d) / 2 with hm
  have hcen : ∑ i ∈ s, c i * d i = ∑ i ∈ s, c i * (d i - m) := by
    have h : ∑ i ∈ s, c i * (d i - m) = ∑ i ∈ s, c i * d i - (∑ i ∈ s, c i) * m := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    rw [h, hc, zero_mul, sub_zero]
  have hd : ∀ i ∈ s, |d i - m| ≤ (s.sup' hs d - s.inf' hs d) / 2 := by
    intro i hi
    have h1 : d i ≤ s.sup' hs d := le_sup' d hi
    have h2 : s.inf' hs d ≤ d i := inf'_le d hi
    rw [abs_le]
    constructor <;> linarith
  rw [hcen]
  calc |∑ i ∈ s, c i * (d i - m)| ≤ ∑ i ∈ s, |c i * (d i - m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |c i| * ((s.sup' hs d - s.inf' hs d) / 2) := by
        refine sum_le_sum (fun i hi => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hd i hi) (abs_nonneg _)
    _ = (s.sup' hs d - s.inf' hs d) / 2 * ∑ i ∈ s, |c i| := by rw [← sum_mul]; ring

/-- **(b) Weight-drift bound.** Only equal total weight is needed. -/
theorem weight_drift_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (w w' d : ι → ℝ)
    (hsum : ∑ i ∈ s, w' i = ∑ i ∈ s, w i) :
    |∑ i ∈ s, (w' i - w i) * d i| ≤
      (s.sup' hs d - s.inf' hs d) / 2 * ∑ i ∈ s, |w' i - w i| :=
  abs_sum_mul_le_of_sum_eq_zero hs (fun i => w' i - w i) d
    (by rw [sum_sub_distrib, hsum, sub_self])

/-- (b) for two probability vectors. -/
theorem weight_drift_le_of_prob {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (w w' d : ι → ℝ)
    (hw1 : ∑ i ∈ s, w i = 1) (hw1' : ∑ i ∈ s, w' i = 1) :
    |∑ i ∈ s, (w' i - w i) * d i| ≤
      (s.sup' hs d - s.inf' hs d) / 2 * ∑ i ∈ s, |w' i - w i| :=
  weight_drift_le hs w w' d (by rw [hw1, hw1'])

/-- Two probability vectors are at `ℓ¹` distance at most `2`. -/
theorem sum_abs_sub_le_two {ι : Type*} (s : Finset ι) (w w' : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ i ∈ s, 0 ≤ w' i) (hw1 : ∑ i ∈ s, w i = 1)
    (hw1' : ∑ i ∈ s, w' i = 1) :
    ∑ i ∈ s, |w' i - w i| ≤ 2 := by
  calc ∑ i ∈ s, |w' i - w i| ≤ ∑ i ∈ s, (w' i + w i) :=
        sum_le_sum (fun i hi => abs_le.mpr ⟨by linarith [hw i hi, hw' i hi],
          by linarith [hw i hi, hw' i hi]⟩)
    _ = 2 := by rw [sum_add_distrib, hw1, hw1']; norm_num

/-- **Spread corollary.** For probability weights, a reweighting moves `∑ w d` by at most the
spread of `d`: `|∑ (w' - w) d| ≤ max d - min d`. -/
theorem weight_drift_le_spread {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (w w' d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ i ∈ s, 0 ≤ w' i) (hw1 : ∑ i ∈ s, w i = 1)
    (hw1' : ∑ i ∈ s, w' i = 1) :
    |∑ i ∈ s, (w' i - w i) * d i| ≤ s.sup' hs d - s.inf' hs d := by
  have h2 := sum_abs_sub_le_two s w w' hw hw' hw1 hw1'
  have hosc : 0 ≤ s.sup' hs d - s.inf' hs d := by
    obtain ⟨i, hi⟩ := hs
    linarith [le_sup' d hi, inf'_le d hi]
  calc |∑ i ∈ s, (w' i - w i) * d i|
      ≤ (s.sup' hs d - s.inf' hs d) / 2 * ∑ i ∈ s, |w' i - w i| :=
        weight_drift_le_of_prob hs w w' d hw1 hw1'
    _ ≤ (s.sup' hs d - s.inf' hs d) / 2 * 2 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = s.sup' hs d - s.inf' hs d := by ring

/-- (b) is sharp: two channels, `d = (0, 1)`, `w = (1, 0)`, `w' = (0, 1)` give `1 = 1/2 · 2`. -/
theorem weight_drift_sharp :
    |∑ i : Fin 2, (![0, 1] i - ![1, 0] i) * (![0, 1] : Fin 2 → ℝ) i| =
      ((univ : Finset (Fin 2)).sup' univ_nonempty (![0, 1] : Fin 2 → ℝ) -
        (univ : Finset (Fin 2)).inf' univ_nonempty (![0, 1] : Fin 2 → ℝ)) / 2 *
        ∑ i : Fin 2, |(![0, 1] : Fin 2 → ℝ) i - ![1, 0] i| := by
  have hsup : (univ : Finset (Fin 2)).sup' univ_nonempty (![0, 1] : Fin 2 → ℝ) = 1 := by
    apply le_antisymm
    · exact sup'_le _ _ (fun i _ => by fin_cases i <;> simp)
    · exact le_sup'_of_le _ (mem_univ 1) (by simp)
  have hinf : (univ : Finset (Fin 2)).inf' univ_nonempty (![0, 1] : Fin 2 → ℝ) = 0 := by
    apply le_antisymm
    · exact inf'_le_of_le _ (mem_univ 0) (by simp)
    · exact le_inf' _ _ (fun i _ => by fin_cases i <;> simp)
  rw [hsup, hinf]
  simp [Fin.sum_univ_two]
  norm_num

#print axioms rate_sub
#print axioms decomposition
#print axioms decomposition_of_pos
#print axioms abs_sum_mul_le_of_sum_eq_zero
#print axioms weight_drift_le
#print axioms weight_drift_le_of_prob
#print axioms weight_drift_sharp
#print axioms sum_abs_sub_le_two
#print axioms weight_drift_le_spread

end WeightedRatioDrift
