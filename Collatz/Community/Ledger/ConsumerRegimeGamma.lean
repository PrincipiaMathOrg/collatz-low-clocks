import Mathlib

namespace ConsumerRegimeGamma

/-- Abstract consumer Gamma as a function of the ratio `r = A / S`. -/
noncomputable def gammaOf (r : ℝ) : ℝ := 1 / (1 - 317 * r / 200)

theorem ratio_le_of_prefix {A S k : ℝ} (hk : 0 < k) (hS : 8 * k ≤ S)
    (h : 25 * A - (549 / 100) * S ≤ 1049 / 40) :
    A / S ≤ 549 / 2500 + 1049 / (8000 * k) := by
  have hSpos : 0 < S := by linarith
  have hA : A ≤ (549 / 2500) * S + 1049 / 1000 := by linarith
  have htail : (1049 : ℝ) / 1000 ≤ 1049 / (8000 * k) * S := by
    calc (1049 : ℝ) / 1000 = 1049 / (8000 * k) * (8 * k) := by
          field_simp
          ring
      _ ≤ 1049 / (8000 * k) * S :=
          mul_le_mul_of_nonneg_left hS (by positivity)
  rw [div_le_iff₀ hSpos]
  calc A ≤ (549 / 2500) * S + 1049 / 1000 := hA
    _ ≤ (549 / 2500) * S + 1049 / (8000 * k) * S := by linarith
    _ = (549 / 2500 + 1049 / (8000 * k)) * S := by ring

theorem ratio_le_of_cycle {A S : ℝ} (hS : 0 < S)
    (h : 25 * A - (549 / 100) * S ≤ 0) :
    A / S ≤ 549 / 2500 := by
  rw [div_le_iff₀ hS]
  linarith

theorem gammaOf_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (h₂ : 0 < 1 - 317 * r₂ / 200) :
    gammaOf r₁ ≤ gammaOf r₂ := by
  unfold gammaOf
  apply one_div_le_one_div_of_le h₂
  linarith

theorem gammaOf_base : gammaOf (549 / 2500) = 500000 / 325967 := by
  norm_num [gammaOf]

theorem gammaOf_base_lt : gammaOf (549 / 2500) < 15339 / 10000 := by
  rw [gammaOf_base]
  norm_num

theorem route_base :
    1 / (2 * (1 + gammaOf (549 / 2500))) = 325967 / 1651934 := by
  rw [gammaOf_base]
  norm_num

theorem gammaOf_prefix_eq {k : ℕ} (hk : 0 < k) :
    gammaOf (549 / 2500 + 1049 / (8000 * k))
      = 8000000 * k / (5215472 * k - 1662665) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (5215472 : ℝ) * k - 1662665 ≠ 0 := by
    have : (0 : ℝ) < 5215472 * k - 1662665 := by linarith
    exact ne_of_gt this
  have h1 : (1 : ℝ) - 317 * (549 / 2500 + 1049 / (8000 * k)) / 200
      = (5215472 * k - 1662665) / (8000000 * k) := by
    field_simp
    ring
  unfold gammaOf
  rw [h1]
  field_simp

theorem gammaOf_prefix_lt_iff {k : ℕ} (hk : 0 < k) :
    gammaOf (549 / 2500 + 1049 / (8000 * k)) < 15339 / 10000
      ↔ 204016 ≤ k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < 5215472 * k - 1662665 := by linarith
  rw [gammaOf_prefix_eq hk, div_lt_iff₀ hden]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hk' : (k : ℝ) ≤ 204015 := by
      have : k ≤ 204015 := by omega
      exact_mod_cast this
    linarith
  · intro h
    have hk' : (204016 : ℝ) ≤ k := by exact_mod_cast h
    linarith

theorem gammaOf_prefix_lt_iff_154 {k : ℕ} (hk : 0 < k) :
    gammaOf (549 / 2500 + 1049 / (8000 * k)) < 154 / 100
      ↔ 81 ≤ k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < 5215472 * k - 1662665 := by linarith
  rw [gammaOf_prefix_eq hk, div_lt_iff₀ hden]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hk' : (k : ℝ) ≤ 80 := by
      have : k ≤ 80 := by omega
      exact_mod_cast this
    linarith
  · intro h
    have hk' : (81 : ℝ) ≤ k := by exact_mod_cast h
    linarith

end ConsumerRegimeGamma
