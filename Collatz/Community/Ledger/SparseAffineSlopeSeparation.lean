import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Sparse affine slope separation under a rational approximation
(lean-1a68f9522f36).

Abstract real lemma only. The intended application to `α = log₂ 3`,
the sparse StepOnS obstruction, and the missing helper mechanisms
remain explicit unproved links.
-/

namespace SparseAffineSlopeSeparation

theorem slope_separation {α : ℝ} {a d u v : ℤ}
    (hd : 0 < d)
    (hcop : IsCoprime a d)
    (happrox : |(d : ℝ) * α - a| < 1 / (d : ℝ))
    (hu : 2 * |u| < d)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    1 / (2 * (d : ℝ)) ≤ |(u : ℝ) * α + v| := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hne_int : u * a + v * d ≠ 0 := by
    intro hzero
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by
        rcases hne with h | h
        · exact absurd hu0 h
        · exact h
      rw [hu0] at hzero
      simp at hzero
      rcases hzero with h | h
      · exact hv0 h
      · omega
    · obtain ⟨x, y, hxy⟩ := hcop
      have hu_eq : u = d * (-x * v + y * u) := by
        linear_combination -u * hxy + x * hzero
      obtain ⟨k, hk⟩ : d ∣ u := ⟨-x * v + y * u, hu_eq⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        exact hu0 hk
      have hkabs : 1 ≤ |k| := Int.one_le_abs hk0
      have hd_le : d ≤ |u| := by
        rw [hk, abs_mul, abs_of_pos hd]
        calc d = d * 1 := by ring
          _ ≤ d * |k| := by
              apply mul_le_mul_of_nonneg_left hkabs (le_of_lt hd)
      omega
  have hint : (1 : ℝ) ≤ |((u * a + v * d : ℤ) : ℝ)| := by
    have h := Int.one_le_abs hne_int
    exact_mod_cast h
  have hid : ((u * a + v * d : ℤ) : ℝ)
      = (d : ℝ) * ((u : ℝ) * α + v) - (u : ℝ) * ((d : ℝ) * α - a) := by
    push_cast
    ring
  have htri : |((u * a + v * d : ℤ) : ℝ)|
      ≤ |(d : ℝ) * ((u : ℝ) * α + v)|
        + |(u : ℝ)| * |(d : ℝ) * α - a| := by
    rw [hid]
    calc |(d : ℝ) * ((u : ℝ) * α + v) - (u : ℝ) * ((d : ℝ) * α - a)|
        ≤ |(d : ℝ) * ((u : ℝ) * α + v)|
          + |(u : ℝ) * ((d : ℝ) * α - a)| := abs_sub _ _
      _ = |(d : ℝ) * ((u : ℝ) * α + v)|
          + |(u : ℝ)| * |(d : ℝ) * α - a| := by
          rw [abs_mul (u : ℝ) ((d : ℝ) * α - a)]
  have hmain_abs : |(d : ℝ) * ((u : ℝ) * α + v)|
      = (d : ℝ) * |(u : ℝ) * α + v| := by
    rw [abs_mul, abs_of_pos hdR]
  have huR : 2 * |(u : ℝ)| < (d : ℝ) := by
    have h : ((2 * |u| : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast hu
    push_cast at h
    simpa [abs_of_nonneg] using h
  have herr : |(u : ℝ)| * |(d : ℝ) * α - a| ≤ 1 / 2 := by
    calc |(u : ℝ)| * |(d : ℝ) * α - a|
        ≤ |(u : ℝ)| * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt happrox) (abs_nonneg _)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ hdR]
          linarith
  have hbound : (1 : ℝ) / 2 ≤ (d : ℝ) * |(u : ℝ) * α + v| := by
    linarith [hint, htri, herr, hmain_abs.ge]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
  linarith

#print axioms slope_separation

end SparseAffineSlopeSeparation
