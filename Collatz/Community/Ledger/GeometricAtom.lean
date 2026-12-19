import Mathlib

/-!
# Geometric atom sharp constant

Formalization of `lean-7aa4c5fd5183`: for a geometric atom
`p * (1 - p) ^ (t - 1)` with `0 < p < 1` and `t ≥ 2`,

`sup_{0 < p < 1} p (1 - p) ^ (t - 1) = (1 / t) * (1 - 1 / t) ^ (t - 1)`,

the sharp uniform constant in `sup ≤ c / t` over all `t ≥ 2` is
`c = 1 / 2` (not `1 / e`), since at `t = 2` the supremum is `1 / 4`;
and the survival probabilities `(1 - p) ^ t` have supremum `1` over
`p ∈ (0, 1)`, so there is no `c / t` decay for survival.

We parametrize by `n = t - 1 ≥ 1`, so `t = n + 1`. The bound
`1 / (e * t) ≤ sup` also holds (the `1 / e` is only the asymptotic
constant as `t → ∞`); the uniform sharp constant is `1 / 2`.

Serves the Row314 callbacks collision bound toward
`noDivergentOrbit` / `noNontrivialCycle`. Neither callback is
discharged here; Collatz is not proved.
-/

namespace GeometricAtom

open Real

/-- The geometric atom at time `t = n + 1` is maximized at `p = 1 / (n + 1)`,
with maximum value `(1 / (n + 1)) * (n / (n + 1)) ^ n`. -/
lemma atom_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (1 - x) ^ n ≤ (1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnn : (0 : ℝ) < (n : ℝ) := by linarith
  have h1x : 0 < 1 - x := by linarith
  have key : Real.log x + (n : ℝ) * Real.log (1 - x) ≤
      Real.log (1 / ((n : ℝ) + 1)) +
        (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
    have hy1 : Real.log (((n : ℝ) + 1) * x) ≤ ((n : ℝ) + 1) * x - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hn1 hx0)
    have hy2 : Real.log (((n : ℝ) + 1) * (1 - x) / (n : ℝ)) ≤
        (((n : ℝ) + 1) * (1 - x) / (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (mul_pos hn1 h1x) hnn)
    have e1 : Real.log (((n : ℝ) + 1) * x) =
        Real.log ((n : ℝ) + 1) + Real.log x :=
      Real.log_mul (ne_of_gt hn1) (ne_of_gt hx0)
    have e2 : Real.log (((n : ℝ) + 1) * (1 - x) / (n : ℝ)) =
        Real.log ((n : ℝ) + 1) + Real.log (1 - x) - Real.log (n : ℝ) := by
      rw [Real.log_div (mul_ne_zero (ne_of_gt hn1) (ne_of_gt h1x)) (ne_of_gt hnn),
        Real.log_mul (ne_of_gt hn1) (ne_of_gt h1x)]
    have e3 : Real.log (1 / ((n : ℝ) + 1)) = -Real.log ((n : ℝ) + 1) := by
      rw [one_div, Real.log_inv]
    have e4 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) =
        Real.log (n : ℝ) - Real.log ((n : ℝ) + 1) :=
      Real.log_div (ne_of_gt hnn) (ne_of_gt hn1)
    have h1' : Real.log x ≤
        ((n : ℝ) + 1) * x - 1 - Real.log ((n : ℝ) + 1) := by
      linarith [hy1, e1]
    have h2' : Real.log (1 - x) ≤
        (((n : ℝ) + 1) * (1 - x) / (n : ℝ)) - 1 -
          Real.log ((n : ℝ) + 1) + Real.log (n : ℝ) := by
      linarith [hy2, e2]
    have h2'' : (n : ℝ) * Real.log (1 - x) ≤
        ((n : ℝ) + 1) * (1 - x) - (n : ℝ) -
          (n : ℝ) * Real.log ((n : ℝ) + 1) + (n : ℝ) * Real.log (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left h2' hnn.le
      have e6 : (n : ℝ) * ((((n : ℝ) + 1) * (1 - x) / (n : ℝ)) - 1 -
            Real.log ((n : ℝ) + 1) + Real.log (n : ℝ)) =
          ((n : ℝ) + 1) * (1 - x) - (n : ℝ) -
            (n : ℝ) * Real.log ((n : ℝ) + 1) + (n : ℝ) * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hnn] <;> ring
      rwa [e6] at h
    rw [e3, e4]
    linarith [h1', h2'']
  have hloglhs : Real.log (x * (1 - x) ^ n) =
      Real.log x + (n : ℝ) * Real.log (1 - x) := by
    rw [Real.log_mul (ne_of_gt hx0) (pow_ne_zero n (ne_of_gt h1x)), Real.log_pow]
  have hrhspos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := div_pos hnn hn1
  have hlogrhs : Real.log ((1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n) =
      Real.log (1 / ((n : ℝ) + 1)) +
        (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
    rw [Real.log_mul (ne_of_gt (one_div_pos.mpr hn1))
      (pow_ne_zero n (ne_of_gt hrhspos)), Real.log_pow]
  have hexp := Real.exp_le_exp.mpr key
  rw [← hloglhs, ← hlogrhs, Real.exp_log (mul_pos hx0 (pow_pos h1x n)),
    Real.exp_log (mul_pos (one_div_pos.mpr hn1) (pow_pos hrhspos n))] at hexp
  exact hexp

/-- The supremum formula: `sup_{0 < p < 1} p (1 - p) ^ n` is attained at
`p = 1 / (n + 1)` for `n ≥ 1` (i.e. `t = n + 1 ≥ 2`). -/
lemma sup_eq {n : ℕ} (hn : 1 ≤ n) :
    sSup ((fun x : ℝ => x * (1 - x) ^ n) '' Set.Ioo 0 1) =
      (1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hmem : (1 / ((n : ℝ) + 1)) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_lt_one hn1]
      linarith
  have hval : (1 / ((n : ℝ) + 1)) * (1 - 1 / ((n : ℝ) + 1)) ^ n =
      (1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by
    congr 2
    field_simp [ne_of_gt hn1] <;> ring
  have hub : ∀ y ∈ (fun x : ℝ => x * (1 - x) ^ n) '' Set.Ioo 0 1,
      y ≤ (1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by
    rintro y ⟨x, hx, rfl⟩
    exact atom_le hn hx.1 hx.2
  have hleast : ∀ z ∈ upperBounds ((fun x : ℝ => x * (1 - x) ^ n) '' Set.Ioo 0 1),
      (1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n ≤ z := by
    intro z hz
    exact hz ⟨1 / ((n : ℝ) + 1), hmem, hval⟩
  have hLUB : IsLUB ((fun x : ℝ => x * (1 - x) ^ n) '' Set.Ioo 0 1)
      ((1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n) := ⟨hub, hleast⟩
  exact hLUB.csSup_eq ⟨_, 1 / ((n : ℝ) + 1), hmem, hval⟩

/-- Bernoulli bound `(1 + 1 / n) ^ n ≥ 2`, hence `(n / (n + 1)) ^ n ≤ 1 / 2`. -/
lemma pow_le_half {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 1)) ^ n ≤ 1 / 2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hbern : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
    have hge : (-2 : ℝ) ≤ 1 / (n : ℝ) := by
      have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith
    have h := one_add_mul_le_pow hge n
    rw [mul_one_div_cancel (ne_of_gt hnn)] at h
    linarith [h]
  have h2 : (2 : ℝ) * (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := by
    have hcast : ((n : ℝ) + 1) = (1 + 1 / (n : ℝ)) * (n : ℝ) := by
      field_simp [ne_of_gt hnn] <;> ring
    calc (2 : ℝ) * (n : ℝ) ^ n ≤ (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hbern (pow_pos hnn n).le
      _ = ((n : ℝ) + 1) ^ n := by rw [← mul_pow, ← hcast]
  rw [div_pow, div_le_iff₀ (pow_pos hn1 n)]
  linarith [h2]

/-- Uniform bound with the sharp constant `1 / 2`: every geometric atom
`x (1 - x) ^ n` is at most `(1 / 2) / (n + 1)`. -/
lemma atom_le_half {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (1 - x) ^ n ≤ (1 / 2) * (1 / ((n : ℝ) + 1)) := by
  have h1 := atom_le hn hx0 hx1
  have h2 := pow_le_half hn
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  calc x * (1 - x) ^ n ≤ (1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n := h1
    _ ≤ (1 / ((n : ℝ) + 1)) * (1 / 2) := mul_le_mul_of_nonneg_left h2 hpos
    _ = (1 / 2) * (1 / ((n : ℝ) + 1)) := by ring

/-- The constant `1 / 2` is sharp uniformly: at `n = 1` (i.e. `t = 2`)
the atom `(1 / 2) * (1 / 2)` equals `1 / 4 = (1 / 2) / 2`, so no
`c < 1 / 2` works for all `n`. -/
lemma half_sharp {c : ℝ} (hc : c < 1 / 2) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      c / ((n : ℝ) + 1) < x * (1 - x) ^ n := by
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2) ^ (1 : ℕ) = 1 / 4 := by norm_num
  refine ⟨1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hval]
  norm_num only [Nat.cast_one]
  linarith [hc]

/-- Asymptotic side: `(n / (n + 1)) ^ n ≥ 1 / e`, so the supremum is at
least `1 / (e * (n + 1))`; `1 / e` is only the limiting constant. -/
lemma inv_exp_le_pow {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.exp 1 ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hexp : (1 / (n : ℝ) + 1) ^ n ≤ Real.exp 1 := by
    have h1 : (1 : ℝ) / (n : ℝ) + 1 ≤ Real.exp (1 / (n : ℝ)) :=
      Real.add_one_le_exp _
    have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) + 1) h1 n
    rwa [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hnn)] at h2
  have hprod : ((n : ℝ) / ((n : ℝ) + 1)) ^ n * (1 / (n : ℝ) + 1) ^ n = 1 := by
    rw [← mul_pow]
    have hbase : ((n : ℝ) / ((n : ℝ) + 1)) * (1 / (n : ℝ) + 1) = 1 := by
      field_simp [ne_of_gt hnn, ne_of_gt hn1] <;> ring
    rw [hbase, one_pow]
  have hBpos : (0 : ℝ) < (1 / (n : ℝ) + 1) ^ n := by positivity
  have hA : ((n : ℝ) / ((n : ℝ) + 1)) ^ n = 1 / (1 / (n : ℝ) + 1) ^ n := by
    rw [eq_div_iff (ne_of_gt hBpos)]
    exact hprod
  rw [hA]
  exact one_div_le_one_div_of_le hBpos hexp

/-- Survival has supremum `1`: for every `c < 1` and every `n` there is
`x ∈ (0, 1)` with `(1 - x) ^ n > c`. Hence no `c / t` decay holds for
survival probabilities. -/
lemma survival_sup {n : ℕ} {c : ℝ} (hc : c < 1) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, c < (1 - x) ^ n := by
  by_cases hc0 : c < 0
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      lt_of_lt_of_le hc0 (pow_nonneg (by norm_num) n)⟩
  · push_neg at hc0
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    set x : ℝ := (1 - c) / (2 * ((n : ℝ) + 1)) with hx_def
    have hx0 : 0 < x := by
      rw [hx_def]
      positivity
    have hx1 : x < 1 := by
      rw [hx_def, div_lt_one (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
      linarith [hc0, hn0]
    have hbern : (1 : ℝ) - (n : ℝ) * x ≤ (1 - x) ^ n := by
      have hge : (-2 : ℝ) ≤ -x := by linarith [hx0.le, hx1.le]
      have h := one_add_mul_le_pow hge n
      have e1 : (1 : ℝ) + -x = 1 - x := by ring
      have e2 : (1 : ℝ) + (n : ℝ) * (-x) = 1 - (n : ℝ) * x := by ring
      rw [e1, e2] at h
      exact h
    have hnx : (n : ℝ) * x ≤ (1 - c) / 2 := by
      rw [hx_def, ← mul_div_assoc, div_le_iff₀ (by positivity :
        (0 : ℝ) < 2 * ((n : ℝ) + 1))]
      nlinarith [hc0, hn0, hc]
    exact ⟨x, ⟨hx0, hx1⟩, by linarith [hbern, hnx, hc]⟩

end GeometricAtom
