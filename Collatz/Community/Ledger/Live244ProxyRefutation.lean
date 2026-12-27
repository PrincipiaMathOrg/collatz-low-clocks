import Mathlib

namespace CollatzConjecture.Live244ProxyRefutation

/-- Live244 proxy direct-rank refutation arithmetic, as stated in the part
and note `n-6b2bf944f5`: the actual coefficients satisfy
`α / β ≥ 2^78` and `B / c ≤ 67.42 = 3371 / 50`, refuting the proxy branch
`α ≤ β` (for `β > 0`).  The identification of `α, β, B, c` with the
Live244 previous-coefficient data is an explicit consumer hypothesis;
this file formalizes the exact ratio arithmetic. -/

theorem alpha_ge_of_ratio {α β : ℚ} (hβ : 0 < β)
    (h : (2 : ℚ) ^ 78 ≤ α / β) : (2 : ℚ) ^ 78 * β ≤ α := by
  rw [le_div_iff₀ hβ] at h
  linarith [h]

/-- The proxy assumption `α ≤ β` is refuted. -/
theorem not_alpha_le_beta {α β : ℚ} (hβ : 0 < β)
    (h : (2 : ℚ) ^ 78 ≤ α / β) : ¬ α ≤ β := by
  intro hle
  have h1 := alpha_ge_of_ratio hβ h
  have h2 : (1 : ℚ) < 2 ^ 78 := by norm_num
  nlinarith [h1, hle, hβ, h2]

theorem beta_lt_alpha {α β : ℚ} (hβ : 0 < β)
    (h : (2 : ℚ) ^ 78 ≤ α / β) : β < α := by
  have h1 := alpha_ge_of_ratio hβ h
  have h2 : (1 : ℚ) < 2 ^ 78 := by norm_num
  nlinarith [h1, hβ, h2]

/-- `B / c ≤ 67.42` in exact form `50 * B ≤ 3371 * c` for `c > 0`. -/
theorem fifty_B_le {B c : ℚ} (hc : 0 < c)
    (h : B / c ≤ 3371 / 50) : 50 * B ≤ 3371 * c := by
  rw [div_le_div_iff₀ hc (by norm_num : (0 : ℚ) < 50)] at h
  linarith [h]

theorem B_le_of_ratio {B c : ℚ} (hc : 0 < c)
    (h : B / c ≤ 3371 / 50) : B ≤ 3371 / 50 * c := by
  have h1 := fifty_B_le hc h
  linarith [h1]

/-- Combined gate: the refuted proxy would need both `α ≤ β` and the
`B / c` ceiling; the first already fails, so any rank argument assuming
the proxy branch is vacuous for these coefficients. -/
theorem proxy_branch_false {α β B c : ℚ} (hβ : 0 < β) (hc : 0 < c)
    (hα : (2 : ℚ) ^ 78 ≤ α / β) (hB : B / c ≤ 3371 / 50) :
    ¬ (α ≤ β ∧ 50 * B ≤ 3371 * c) := by
  intro h
  exact not_alpha_le_beta hβ hα h.1

/-- Scale separation: `α` exceeds `β` by a factor above `2^77`, while
`B` is within a factor `68` of `c`; in particular `α / β > 68 ≥ B / c`
when `B, c > 0`, so the two ratios are separated by the stated bounds. -/
theorem ratio_separation {α β B c : ℚ} (hβ : 0 < β) (hc : 0 < c)
    (hα : (2 : ℚ) ^ 78 ≤ α / β) (hB : B / c ≤ 3371 / 50) :
    B / c < α / β := by
  have h1 : (3371 : ℚ) / 50 < 2 ^ 78 := by norm_num
  linarith [hα, hB, h1]

end CollatzConjecture.Live244ProxyRefutation
