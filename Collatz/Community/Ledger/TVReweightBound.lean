import Mathlib

/-!
# Total-variation reweighting bound (source n-4bce762414)

For two weightings `p q` of a finite type with total mass `1` and a test function
`F` with values in `[lo, hi]`,
`|E_p F - E_q F| ≤ (hi - lo) * TV(p, q)`, where `TV(p, q) = (∑ |p - q|) / 2`.
Instantiated at `lo = 601/1000`, `hi = 975/1000`, `E_inc F = 908/1000`,
`E_L F = 644/1000`, it gives `TV ≥ 12/17`.
-/

namespace TVReweightBound

open Finset

variable {α : Type*} [Fintype α]

/-- Total variation distance of two weightings. -/
noncomputable def tv (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

theorem expect_diff_le (p q F : α → ℝ) (lo hi : ℝ)
    (hF : ∀ a, lo ≤ F a ∧ F a ≤ hi) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    |∑ a, p a * F a - ∑ a, q a * F a| ≤ (hi - lo) * tv p q := by
  set c : ℝ := (lo + hi) / 2 with hc
  have hpc : ∑ a, p a * c = c := by rw [← Finset.sum_mul, hp, one_mul]
  have hqc : ∑ a, q a * c = c := by rw [← Finset.sum_mul, hq, one_mul]
  have key : ∑ a, p a * F a - ∑ a, q a * F a = ∑ a, (p a - q a) * (F a - c) := by
    have e : ∀ a, (p a - q a) * (F a - c) = (p a * F a - q a * F a) - (p a * c - q a * c) := by
      intro a; ring
    simp only [e, Finset.sum_sub_distrib, hpc, hqc]
    ring
  rw [key]
  calc |∑ a, (p a - q a) * (F a - c)|
      ≤ ∑ a, |(p a - q a) * (F a - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |p a - q a| * ((hi - lo) / 2) := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        obtain ⟨h1, h2⟩ := hF a
        rw [abs_le]
        constructor <;> linarith
    _ = (hi - lo) * tv p q := by
        rw [← Finset.sum_mul, tv]
        ring

/-- The numeric instance: a gap `908/1000 - 644/1000` over the range `[601/1000, 975/1000]`
forces `TV ≥ 12/17`. -/
theorem tv_ge_of_gap (TV : ℝ)
    (h : |(644 / 1000 : ℝ) - 908 / 1000| ≤ (975 / 1000 - 601 / 1000) * TV) :
    (12 / 17 : ℝ) ≤ TV := by
  norm_num [abs_of_neg] at h
  linarith

theorem tv_ge_twelve_seventeenths (p q F : α → ℝ)
    (hF : ∀ a, 601 / 1000 ≤ F a ∧ F a ≤ 975 / 1000)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (hL : ∑ a, p a * F a = 644 / 1000) (hinc : ∑ a, q a * F a = 908 / 1000) :
    (12 / 17 : ℝ) ≤ tv p q := by
  have h := expect_diff_le p q F _ _ hF hp hq
  rw [hL, hinc] at h
  exact tv_ge_of_gap _ h

end TVReweightBound
