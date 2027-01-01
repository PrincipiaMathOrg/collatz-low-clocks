import Mathlib

namespace LastEdgeShareCollapse

/-- Exact rational forms of the stated share bounds:
`4.70e-15 = 47 / 10^16` and `1.07e-15 = 107 / 10^17`, with sum
`5.77e-15 = 577 / 10^17`. -/
theorem bound_values :
    (47 : ℚ) / 10 ^ 16 + 107 / 10 ^ 17 = 577 / 10 ^ 17 ∧
    (107 : ℚ) / 10 ^ 17 < 47 / 10 ^ 16 := by
  norm_num

/-- Both-arms collapse: shares below the stated bounds have total
below `5.77e-15`. The identification of `H0`, `H3` with the actual
last-edge Low arm shares is an explicit hypothesis of the caller,
not proved here. -/
theorem total_share_lt {H0 H3 : ℚ}
    (h0 : H0 < 47 / 10 ^ 16) (h3 : H3 < 107 / 10 ^ 17) :
    H0 + H3 < 577 / 10 ^ 17 := by
  have h := add_lt_add h0 h3
  norm_num at h ⊢
  linarith

/-- Nonnegative shares below the bounds are each below the combined
bound as well. -/
theorem each_share_lt_total {H0 H3 : ℚ}
    (h0n : 0 ≤ H0) (h3n : 0 ≤ H3)
    (h0 : H0 < 47 / 10 ^ 16) (h3 : H3 < 107 / 10 ^ 17) :
    H0 < 577 / 10 ^ 17 ∧ H3 < 577 / 10 ^ 17 := by
  constructor <;> linarith [total_share_lt h0 h3]

/-- The `41 * K^2` factor form: a share bounded by `c / (41 * K^2)`
with `K ≥ 1` is at most `c / 41` for nonnegative `c`. Whether the
actual last-edge share has this factored form, and the stated
`kills881` count, remain explicit unproved identification inputs. -/
theorem factored_share_le {c H : ℚ} {K : ℕ}
    (hc : 0 ≤ c) (hK : 1 ≤ K)
    (hH : H ≤ c / (41 * (K : ℚ) ^ 2)) :
    H ≤ c / 41 := by
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  have hden : (41 : ℚ) ≤ 41 * (K : ℚ) ^ 2 := by
    have : (1 : ℚ) ≤ (K : ℚ) ^ 2 := one_le_pow₀ hKq
    linarith
  exact le_trans hH (div_le_div_of_nonneg_left hc (by norm_num) hden)

/-- Deep range only: `e ≥ 35` gives `2^35 ≤ 2^e`. No specified `k`
is excluded by this core. -/
theorem deep_scale {e : ℕ} (he : 35 ≤ e) : 2 ^ 35 ≤ 2 ^ e :=
  Nat.pow_le_pow_right (by norm_num) he

/-- Conditional package: from the two stated share bounds (as
hypotheses) the combined share collapses below `5.77e-15`, in the
deep range `e ≥ 35`. The joint `K`, `y < B` arm identification,
the `41 * K^2` factor, and the `kills881` count are not proved
here and remain the remaining inputs. -/
theorem collapse_package {H0 H3 : ℚ} {e : ℕ}
    (he : 35 ≤ e)
    (h0 : H0 < 47 / 10 ^ 16) (h3 : H3 < 107 / 10 ^ 17) :
    H0 + H3 < 577 / 10 ^ 17 ∧ 2 ^ 35 ≤ 2 ^ e :=
  ⟨total_share_lt h0 h3, deep_scale he⟩

end LastEdgeShareCollapse
