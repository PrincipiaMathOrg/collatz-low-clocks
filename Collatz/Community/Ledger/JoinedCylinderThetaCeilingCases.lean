import Mathlib
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingAssembly
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingSharp
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingK3

/-! JoinedCylinderThetaCeilingCases (lean-g, 2026-12-18).
Unified case packaging for lean-0105644e2c0d: under the
non-strict theta/phase bounds, theta * C > 32/9 whenever
k >= 3 or either bound is strict, and equality theta * C = 32/9
forces k = 2 with both bounds attained. This is the single
statement the embedding stage cites; explicit hypotheses only,
embedding at actual cylinders NOT established. -/

namespace CollatzConjecture.JoinedCylinderThetaCeilingCases

open CollatzConjecture.JoinedCylinderThetaCeilingAssembly
open CollatzConjecture.JoinedCylinderThetaCeilingK3

/-- Unified strictness: k >= 3, strict theta, or strict phase
each suffice for theta * C > 32/9. -/
theorem theta_mul_C_gt_cases {k f : ℕ} (hk : 2 ≤ k)
    {theta C : ℚ}
    (htheta_ge : 1 / (2 : ℚ) ^ f ≤ theta)
    (hphase : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k ≤ C)
    (hstrict : 3 ≤ k ∨ 1 / (2 : ℚ) ^ f < theta
      ∨ ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
          / (3 : ℚ) ^ k < C) :
    (32 : ℚ) / 9 < theta * C := by
  rcases hstrict with hk3 | htheta_gt | hphase_gt
  · exact theta_mul_C_gt_of_k_ge_three hk3 htheta_ge hphase
  · exact theta_mul_C_gt_of_strict_theta hk htheta_gt hphase
  · exact theta_mul_C_gt_of_strict_phase hk htheta_ge hphase_gt

/-- Equality characterization: under the non-strict bounds,
theta * C = 32/9 forces k = 2 and both bounds attained. -/
theorem theta_mul_C_eq_imp {k f : ℕ} (hk : 2 ≤ k)
    {theta C : ℚ}
    (htheta_ge : 1 / (2 : ℚ) ^ f ≤ theta)
    (hphase : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k ≤ C)
    (heq : theta * C = (32 : ℚ) / 9) :
    k = 2 ∧ theta = 1 / (2 : ℚ) ^ f
      ∧ C = ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
          / (3 : ℚ) ^ k := by
  have hk2 : k = 2 := by
    by_contra hne
    have hk3 : 3 ≤ k := by omega
    have hgt := theta_mul_C_gt_cases hk htheta_ge hphase
      (Or.inl hk3)
    rw [heq] at hgt
    exact lt_irrefl _ hgt
  have htheta_eq : theta = 1 / (2 : ℚ) ^ f := by
    apply le_antisymm _ htheta_ge
    by_contra hnot
    have htheta_gt : 1 / (2 : ℚ) ^ f < theta :=
      lt_of_le_of_ne htheta_ge (Ne.symm (ne_of_not_le hnot))
    have hgt := theta_mul_C_gt_cases hk htheta_ge hphase
      (Or.inr (Or.inl htheta_gt))
    rw [heq] at hgt
    exact lt_irrefl _ hgt
  have hC_eq : C = ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k := by
    apply le_antisymm _ hphase
    by_contra hnot
    have hphase_gt : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
        / (3 : ℚ) ^ k < C :=
      lt_of_le_of_ne hphase (Ne.symm (ne_of_not_le hnot))
    have hgt := theta_mul_C_gt_cases hk htheta_ge hphase
      (Or.inr (Or.inr hphase_gt))
    rw [heq] at hgt
    exact lt_irrefl _ hgt
  exact ⟨hk2, htheta_eq, hC_eq⟩

/-- Converse at the boundary: k = 2 with both bounds attained
gives theta * C = 32/9 exactly. -/
theorem theta_mul_C_eq_of_boundary {f : ℕ} {theta C : ℚ}
    (htheta_eq : theta = 1 / (2 : ℚ) ^ f)
    (hC_eq : C = ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (2 - 1) - 1))
      / (3 : ℚ) ^ 2) :
    theta * C = (32 : ℚ) / 9 := by
  rw [htheta_eq, hC_eq]
  exact CollatzConjecture.JoinedCylinderThetaCeilingSharp.theta_mul_C_eq_at_k2 f

end CollatzConjecture.JoinedCylinderThetaCeilingCases
