import Collatz.Community.Ledger.QBMeasureGlobalMaxStage21

/- [lean-e] Q(B) stage 22: uniqueness of the global extremes of the
explicit 6-piece qbM on [1, 3/2]: qbM theta = 245/1296 iff
theta = 256/243, and qbM theta = 7229/34992 iff theta = 32/27,
assembling the strict comparisons of stages 20/21 with the join
values of stage 8, plus IsMinOn/IsMaxOn forms and M wrappers.
The M = qbM identification is NOT established here and remains an
explicit hypothesis for the consumer. Window enumeration and
Collatz dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_eq_min_iff {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) :
    qbM θ = 245 / 1296 ↔ θ = 256 / 243 := by
  constructor
  · intro h
    by_contra hne
    have hgt := qbM_gt_min_of_ne h1 h2 hne
    rw [h] at hgt
    exact lt_irrefl _ hgt
  · intro h
    rw [h]
    exact qbM_at_min_join

theorem qbM_eq_max_iff {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) :
    qbM θ = 7229 / 34992 ↔ θ = 32 / 27 := by
  constructor
  · intro h
    by_contra hne
    have hlt := qbM_lt_max_of_ne h1 h2 hne
    rw [h] at hlt
    exact lt_irrefl _ hlt
  · intro h
    rw [h]
    exact qbM_at_max_join

theorem qbM_isMinOn :
    IsMinOn qbM (Set.Icc (1 : ℝ) (3 / 2)) (256 / 243) := by
  intro θ hθ
  rw [qbM_at_min_join]
  exact (qbM_mem hθ.1 hθ.2).1

theorem qbM_isMaxOn :
    IsMaxOn qbM (Set.Icc (1 : ℝ) (3 / 2)) (32 / 27) := by
  intro θ hθ
  rw [qbM_at_max_join]
  exact (qbM_mem hθ.1 hθ.2).2

theorem qbM_unique_min {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2)
    (h : qbM θ = qbM (256 / 243)) :
    θ = 256 / 243 := by
  rw [qbM_at_min_join] at h
  exact (qbM_eq_min_iff h1 h2).mp h

theorem qbM_unique_max {θ : ℝ}
    (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2)
    (h : qbM θ = qbM (32 / 27)) :
    θ = 32 / 27 := by
  rw [qbM_at_max_join] at h
  exact (qbM_eq_max_iff h1 h2).mp h

theorem M_eq_min_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) :
    M θ = 245 / 1296 ↔ θ = 256 / 243 := by
  rw [hM θ h1 h2]
  exact qbM_eq_min_iff h1 h2

theorem M_eq_max_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) :
    M θ = 7229 / 34992 ↔ θ = 32 / 27 := by
  rw [hM θ h1 h2]
  exact qbM_eq_max_iff h1 h2

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_eq_min_iff
#print axioms CollatzConjecture.QBMeasure.qbM_eq_max_iff
#print axioms CollatzConjecture.QBMeasure.qbM_isMinOn
#print axioms CollatzConjecture.QBMeasure.qbM_isMaxOn
#print axioms CollatzConjecture.QBMeasure.qbM_unique_min
#print axioms CollatzConjecture.QBMeasure.qbM_unique_max
#print axioms CollatzConjecture.QBMeasure.M_eq_min_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_eq_max_iff_of_eq_qbM
