import Mathlib

namespace CollatzConjecture.MersenneWalkPoisson

noncomputable def potential (q x : ℝ) : ℝ := x*(q-x)/q

theorem interior {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (potential q (x-1) + potential q (x+1))/2 - potential q x = -1/q := by
  unfold potential
  field_simp [ne_of_gt hq]
  <;> ring

theorem wrap {q : ℝ} (hq : 0 < q) :
    (potential q (q-1) + potential q 1)/2 - potential q 0 = 1-1/q := by
  unfold potential
  field_simp [ne_of_gt hq]
  <;> ring

theorem increment {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hx' : x+1 ≤ q) :
    |potential q (x+1) - potential q x| ≤ 1 := by
  rw [abs_le]
  unfold potential
  constructor <;> field_simp [ne_of_gt hq] <;> nlinarith

end CollatzConjecture.MersenneWalkPoisson
