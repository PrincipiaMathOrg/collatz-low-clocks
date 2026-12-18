import Mathlib

namespace HarnackCentreTruncated

/-- Nonsummable centre-lift lower bound obstructs summable uniform psi. -/
theorem not_summable_psi_of_eps_le {eps psi : ℕ → ℝ}
    (heps : ∀ t, 0 ≤ eps t) (hle : ∀ t, eps t ≤ psi t)
    (hns : ¬ Summable eps) : ¬ Summable psi := by
  intro hpsi
  exact hns (Summable.of_nonneg_of_le heps hle hpsi)

/-- Bounded truncated sums imply summable psi (nonnegative). -/
theorem summable_psi_of_truncated_le {psi : ℕ → ℝ} {M : ℝ}
    (hpsi : ∀ t, 0 ≤ psi t)
    (hM : ∀ N, ∑ t ∈ Finset.range N, psi t ≤ M) : Summable psi :=
  summable_of_sum_range_le hpsi hM

/-- Truncated bound and nonsummable lower bound are incompatible. -/
theorem truncated_incompatible {eps psi : ℕ → ℝ} {M : ℝ}
    (heps : ∀ t, 0 ≤ eps t) (hle : ∀ t, eps t ≤ psi t)
    (hns : ¬ Summable eps)
    (hM : ∀ N, ∑ t ∈ Finset.range N, psi t ≤ M) : False :=
  not_summable_psi_of_eps_le heps hle hns
    (summable_psi_of_truncated_le (fun t => le_trans (heps t) (hle t)) hM)

/-- Argmin over a nonempty finite centre set exists and is minimal. -/
theorem exists_argmin {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (psi : ι → ℝ) : ∃ i ∈ s, ∀ j ∈ s, psi i ≤ psi j := by
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image psi hs
  exact ⟨i, hi, fun j hj => hmin j hj⟩

/-- Argmin equivalence: i is a centre argmin iff no centre is strictly smaller. -/
theorem argmin_iff {ι : Type*} (s : Finset ι) (psi : ι → ℝ) (i : ι) :
    (∀ j ∈ s, psi i ≤ psi j) ↔ ¬ ∃ j ∈ s, psi j < psi i := by
  constructor
  · intro h ⟨j, hj, hlt⟩
    exact not_lt_of_ge (h j hj) hlt
  · intro h j hj
    by_contra hlt
    exact h ⟨j, hj, lt_of_not_ge hlt⟩

end HarnackCentreTruncated
