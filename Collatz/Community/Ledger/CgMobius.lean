import Mathlib

/-!
# Möbius endpoint lemma for the `c_g` kernel constants

Abstract core of n-612d9239ca / n-cb67de31c3.  For a leaf family of the
`L = 4` Sigma-mod tree, the conditional good share at parameter `m` is

  `cond m = (a + b / m) / (c + d / m)`,

where `a, c` are the good/total leaf masses `∑ alpha` and `b, d` the
corresponding `∑ alpha * (oa - 4p)` moments (`leaf_ratio_eq_cond`).
Since `cond` is a Möbius function of `1 / m`, it is monotone in `m`
wherever the denominator stays positive, so its infimum on `[m₁, m₂]`
is the minimum of the endpoint values and its infimum on `[m₁, ∞)` is
`min (cond m₁) (a / c)` (`min_le_cond_of_mem`, `min_le_cond_of_ge`).
The good-key domain facts (`sa ≥ 2` forces `m > 2 + p > 4p` for
`p < 2 / 3`, hence every leaf factor `1 + (oa - 4p) / m` is positive)
are `goodKey_domain` and `leafFactor_pos`.

The finite enumeration certificate for the four constants
`c_g = (0.832517, 0.680903, 0.378529, 0.221688)` is not formalized
here; it remains the float enumeration of
`audit/verify_thinking_c_cg_exact.py`.  No constant is weakened.
-/

namespace CgMobius

/-- Conditional share as a Möbius function of `1 / m`. -/
noncomputable def cond (a b c d m : ℝ) : ℝ := (a + b / m) / (c + d / m)


/-- Denominator `c + d / m ≠ 0` in cleared form. -/
theorem denom_ne {c d m : ℝ} (hm : m ≠ 0) (hden : c + d / m ≠ 0) :
    m * c + d ≠ 0 := by
  intro h
  apply hden
  have h2 : (c + d / m) * m = m * c + d := by
    rw [add_mul, div_mul_cancel₀ d hm]
    ring
  rw [h] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd h3 hm

/-- `cond m` differs from its limit `a / c` by an explicit signed term. -/
theorem cond_sub_div {a b c d m : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hden : c + d / m ≠ 0) :
    cond a b c d m - a / c = (b * c - a * d) / (m * c * (c + d / m)) := by
  have hden' : m * c + d ≠ 0 := denom_ne hm hden
  unfold cond
  field_simp
  ring

/-- Exact difference of two values of `cond`; the sign is governed by
`a * d - b * c` and the order of the parameters. -/
theorem cond_sub_cond {a b c d m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hden₁ : c + d / m₁ ≠ 0) (hden₂ : c + d / m₂ ≠ 0) :
    cond a b c d m₂ - cond a b c d m₁ =
      (a * d - b * c) * (m₂ - m₁) /
        (m₁ * m₂ * (c + d / m₁) * (c + d / m₂)) := by
  have hden₁' : m₁ * c + d ≠ 0 := denom_ne hm₁ hden₁
  have hden₂' : m₂ * c + d ≠ 0 := denom_ne hm₂ hden₂
  have hden₁'' : c * m₁ + d ≠ 0 := by simpa [mul_comm] using hden₁'
  have hden₂'' : c * m₂ + d ≠ 0 := by simpa [mul_comm] using hden₂'
  unfold cond
  field_simp
  ring

/-- If `a * d - b * c ≥ 0`, `cond` is increasing on the positive
denominator region. -/
theorem cond_le_cond_of_nonneg {a b c d m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂)
    (hden₁ : 0 < c + d / m₁) (hden₂ : 0 < c + d / m₂)
    (hK : 0 ≤ a * d - b * c) :
    cond a b c d m₁ ≤ cond a b c d m₂ := by
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hle
  have h := cond_sub_cond (a := a) (b := b) (ne_of_gt hm₁) (ne_of_gt hm₂)
    (ne_of_gt hden₁) (ne_of_gt hden₂)
  have hnn : 0 ≤ cond a b c d m₂ - cond a b c d m₁ := by
    rw [h]
    exact div_nonneg (mul_nonneg hK (sub_nonneg.mpr hle))
      (le_of_lt (mul_pos (mul_pos (mul_pos hm₁ hm₂) hden₁) hden₂))
  linarith

/-- If `a * d - b * c ≤ 0`, `cond` is decreasing on the positive
denominator region. -/
theorem cond_le_cond_of_nonpos {a b c d m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂)
    (hden₁ : 0 < c + d / m₁) (hden₂ : 0 < c + d / m₂)
    (hK : a * d - b * c ≤ 0) :
    cond a b c d m₂ ≤ cond a b c d m₁ := by
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hle
  have h := cond_sub_cond (a := a) (b := b) (ne_of_gt hm₁) (ne_of_gt hm₂)
    (ne_of_gt hden₁) (ne_of_gt hden₂)
  have hnp : cond a b c d m₂ - cond a b c d m₁ ≤ 0 := by
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hK (sub_nonneg.mpr hle))
      (le_of_lt (mul_pos (mul_pos (mul_pos hm₁ hm₂) hden₁) hden₂))
  linarith

/-- Endpoint infimum on a compact parameter interval: the minimum of
the endpoint values bounds every interior value below. -/
theorem min_le_cond_of_mem {a b c d m₁ m m₂ : ℝ}
    (hm₁ : 0 < m₁) (h₁ : m₁ ≤ m) (h₂ : m ≤ m₂)
    (hden₁ : 0 < c + d / m₁) (hden : 0 < c + d / m)
    (hden₂ : 0 < c + d / m₂) :
    min (cond a b c d m₁) (cond a b c d m₂) ≤ cond a b c d m := by
  rcases le_total 0 (a * d - b * c) with hK | hK
  · exact le_trans (min_le_left _ _)
      (cond_le_cond_of_nonneg hm₁ h₁ hden₁ hden hK)
  · exact le_trans (min_le_right _ _)
      (cond_le_cond_of_nonpos (lt_of_lt_of_le hm₁ h₁) h₂ hden hden₂ hK)

/-- Endpoint supremum on a compact parameter interval. -/
theorem cond_le_max_of_mem {a b c d m₁ m m₂ : ℝ}
    (hm₁ : 0 < m₁) (h₁ : m₁ ≤ m) (h₂ : m ≤ m₂)
    (hden₁ : 0 < c + d / m₁) (hden : 0 < c + d / m)
    (hden₂ : 0 < c + d / m₂) :
    cond a b c d m ≤ max (cond a b c d m₁) (cond a b c d m₂) := by
  rcases le_total 0 (a * d - b * c) with hK | hK
  · exact le_trans
      (cond_le_cond_of_nonneg (lt_of_lt_of_le hm₁ h₁) h₂ hden hden₂ hK)
      (le_max_right _ _)
  · exact le_trans
      (cond_le_cond_of_nonpos hm₁ h₁ hden₁ hden hK)
      (le_max_left _ _)

/-- Endpoint infimum on `[m₁, ∞)`: every value is at least
`min (cond m₁) (a / c)`, the minimum of the left endpoint and the
limit at infinity. -/
theorem min_le_cond_of_ge {a b c d m₁ m : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m) (hc : 0 < c)
    (hden₁ : 0 < c + d / m₁) (hden : 0 < c + d / m) :
    min (cond a b c d m₁) (a / c) ≤ cond a b c d m := by
  rcases le_total 0 (a * d - b * c) with hK | hK
  · exact le_trans (min_le_left _ _)
      (cond_le_cond_of_nonneg hm₁ hle hden₁ hden hK)
  · have hm : 0 < m := lt_of_lt_of_le hm₁ hle
    have h := cond_sub_div (a := a) (b := b) (ne_of_gt hm) (ne_of_gt hc) (ne_of_gt hden)
    have hnn : 0 ≤ cond a b c d m - a / c := by
      rw [h]
      exact div_nonneg (by linarith)
        (le_of_lt (mul_pos (mul_pos hm hc) hden))
    exact le_trans (min_le_right _ _) (by linarith)

/-- Endpoint supremum on `[m₁, ∞)`. -/
theorem cond_le_max_of_ge {a b c d m₁ m : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m) (hc : 0 < c)
    (hden₁ : 0 < c + d / m₁) (hden : 0 < c + d / m) :
    cond a b c d m ≤ max (cond a b c d m₁) (a / c) := by
  rcases le_total 0 (a * d - b * c) with hK | hK
  · have hm : 0 < m := lt_of_lt_of_le hm₁ hle
    have h := cond_sub_div (a := a) (b := b) (ne_of_gt hm) (ne_of_gt hc) (ne_of_gt hden)
    have hnp : cond a b c d m - a / c ≤ 0 := by
      rw [h]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (le_of_lt (mul_pos (mul_pos hm hc) hden))
    exact le_trans (by linarith) (le_max_right _ _)
  · exact le_trans
      (cond_le_cond_of_nonpos hm₁ hle hden₁ hden hK)
      (le_max_left _ _)

/-- Leaf factors are positive once `m > 4p` (and `oa ≥ 0`). -/
theorem leafFactor_pos {p oa m : ℝ} (hm : 0 < m) (hoa : 0 ≤ oa)
    (h : 4 * p < m) :
    0 < 1 + (oa - 4 * p) / m := by
  have hm' : m ≠ 0 := ne_of_gt hm
  have h2 : 0 < (m + oa - 4 * p) / m := div_pos (by linarith) hm
  have heq : (m + oa - 4 * p) / m = 1 + (oa - 4 * p) / m := by
    field_simp
    ring
  rwa [heq] at h2

/-- Realizable good-key domain: with `p < 2 / 3` (as for
`p = log 2 / log 3`), `sa ≥ 2` and `zu ∈ (sa, sa + 1]`, the parameter
`m = zu + p` satisfies `m > 2 + p > 4p`; `sa = 2` gives
`m ∈ (2 + p, 3 + p]` and `sa ≥ 3` gives `m > 3 + p`. -/
theorem goodKey_domain {p sa zu m : ℝ} (hp : p < 2 / 3)
    (hsa : 2 ≤ sa) (hzu₁ : sa < zu) (hzu₂ : zu ≤ sa + 1)
    (hm : m = zu + p) :
    4 * p < m ∧ 2 + p < m ∧ m ≤ sa + 1 + p ∧
      (sa = 2 → 2 + p < m ∧ m ≤ 3 + p) ∧
      (3 ≤ sa → 3 + p < m) := by
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro h
    constructor <;> linarith
  · intro h
    linarith

/-- A finite leaf family's conditional share is exactly a `cond`:
good/total `∑ alpha * (1 + (oa - 4p) / m)` collapses to
`(A + B / m) / (C + D / m)` with `m`-independent coefficients. -/
theorem leaf_ratio_eq_cond {ι : Type*} (s : Finset ι)
    (good : ι → Prop) [DecidablePred good]
    (alpha oa : ι → ℝ) (p m : ℝ) :
    (∑ i ∈ s.filter good, alpha i * (1 + (oa i - 4 * p) / m)) /
        (∑ i ∈ s, alpha i * (1 + (oa i - 4 * p) / m)) =
      cond (∑ i ∈ s.filter good, alpha i)
        (∑ i ∈ s.filter good, alpha i * (oa i - 4 * p))
        (∑ i ∈ s, alpha i)
        (∑ i ∈ s, alpha i * (oa i - 4 * p)) m := by
  unfold cond
  congr 1 <;> rw [Finset.sum_div, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- The good and total masses in `leaf_ratio_eq_cond` are nonnegative
when every leaf weight is. -/
theorem leaf_masses_nonneg {ι : Type*} (s : Finset ι)
    (good : ι → Prop) [DecidablePred good]
    {alpha : ι → ℝ} (halpha : ∀ i, 0 ≤ alpha i) :
    0 ≤ ∑ i ∈ s.filter good, alpha i ∧ 0 ≤ ∑ i ∈ s, alpha i :=
  ⟨Finset.sum_nonneg fun i _ => halpha i,
   Finset.sum_nonneg fun i _ => halpha i⟩

end CgMobius
