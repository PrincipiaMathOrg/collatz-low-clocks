import Mathlib

/- Supporting the Mersenne last-gate obstruction, findings n-662c93a012. -/

namespace CollatzConjecture.MersenneGateVisitBound

/-- Here t is (4 M)/(3 s), the normalized reciprocal slope. -/
noncomputable def potential (t : ℝ) : ℝ :=
  if t ≤ 1 then 9 / 2 * t ^ 2 else 9 / 2 * (2 * t - 1)

theorem potential_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ potential t := by
  unfold potential
  split_ifs <;> nlinarith [sq_nonneg t]

theorem potential_le_quadratic (t : ℝ) : potential t ≤ 9 / 2 * t ^ 2 := by
  unfold potential
  split_ifs <;> nlinarith [sq_nonneg (t-1)]

theorem visit_supersolution {t : ℝ} (ht : 0 ≤ t) :
    (if 4 / 3 ≤ t then (1 : ℝ) else 0) +
      potential (t/2) + potential (3*t/2)/3 ≤ potential t := by
  unfold potential
  split_ifs <;> first
    | linarith
    | nlinarith [sq_nonneg (3*t/2-1), sq_nonneg (t/2-1)]

noncomputable def visits : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => (if 4 / 3 ≤ t then 1 else 0) +
      visits n (t/2) + visits n (3*t/2)/3

theorem visits_le_potential (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    visits n t ≤ potential t := by
  induction n generalizing t with
  | zero => exact potential_nonneg ht
  | succ n ih =>
    have hd := ih (t := t/2) (by positivity)
    have hi := ih (t := 3*t/2) (by positivity)
    have hv := visit_supersolution ht
    unfold visits
    linarith

end CollatzConjecture.MersenneGateVisitBound
