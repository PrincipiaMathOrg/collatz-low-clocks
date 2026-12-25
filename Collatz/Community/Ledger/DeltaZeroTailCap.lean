import Mathlib

/-!
Delta0-necessary + tail-cap for the telescoping consumer
(lean-1a8e35e67f4a, thinking-f n-23655e1a70 / n-7d3c2ed106).

Companion to landed KernelPerturbationTelescoping (lean-e41556a8718a).
Abstract nonnegative deltas, no census constants:
(1) sum_{k<m} delta k <= B implies delta 0 <= B (any m >= 1):
    the first term is necessary, no tail improvement removes it.
(2) Geometric profile delta k <= d * rho^k, 0 <= rho < 1:
    sum_{k<m} delta k <= d * (1 - rho^m) / (1 - rho) <= d / (1 - rho);
    and if d > B the profile bound itself exceeds B for every
    rho, m, so this profile cannot certify sum <= B.
(3) Tail cap: delta 0 >= (1 - t) * S with S = sum_{k<m} delta k,
    0 <= t < 1, implies S <= delta 0 / (1 - t) and the tail
    S - delta 0 <= t / (1 - t) * delta 0: removing the tail
    reduces the sum by a factor of at most 1 / (1 - t).
-/

namespace DeltaZeroTailCap

open Finset

/-- (1) First-term necessity. -/
theorem delta_zero_le_of_sum_le {delta : ℕ → ℝ} {B : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hdelta : ∀ k, 0 ≤ delta k)
    (hsum : ∑ k ∈ Finset.range m, delta k ≤ B) :
    delta 0 ≤ B := by
  have h0 : delta 0 ≤ ∑ k ∈ Finset.range m, delta k :=
    Finset.single_le_sum (fun k _ => hdelta k)
      (Finset.mem_range.mpr hm)
  linarith

/-- (2a) Geometric profile bound, closed form and crude form. -/
theorem sum_le_of_geometric_profile {delta : ℕ → ℝ}
    {d rho : ℝ} {m : ℕ} (hd : 0 ≤ d) (hrho0 : 0 ≤ rho)
    (hrho1 : rho < 1)
    (hprof : ∀ k, delta k ≤ d * rho ^ k) :
    ∑ k ∈ Finset.range m, delta k
        ≤ d * (1 - rho ^ m) / (1 - rho)
      ∧ ∑ k ∈ Finset.range m, delta k ≤ d / (1 - rho) := by
  have hterm : ∑ k ∈ Finset.range m, delta k
      ≤ ∑ k ∈ Finset.range m, d * rho ^ k :=
    Finset.sum_le_sum fun k _ => hprof k
  have hgeom : ∑ k ∈ Finset.range m, d * rho ^ k
      = d * (1 - rho ^ m) / (1 - rho) := by
    have hne1 : rho - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hrho1)
    have hne2 : (1 : ℝ) - rho ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrho1)
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hrho1)]
    field_simp
    ring
  refine ⟨by linarith [hterm, hgeom.le], ?_⟩
  have h1m : (0 : ℝ) < 1 - rho := by linarith
  have hpow : rho ^ m ≤ 1 :=
    pow_le_one₀ hrho0 (le_of_lt hrho1)
  have hnum : d * (1 - rho ^ m) ≤ d := by
    nlinarith [mul_nonneg hd (pow_nonneg hrho0 m)]
  have hfrac : d * (1 - rho ^ m) / (1 - rho) ≤ d / (1 - rho) := by
    rw [div_le_iff₀ h1m, div_mul_cancel₀ _ (ne_of_gt h1m)]
    exact hnum
  linarith [hterm, hgeom.le, hfrac]

/-- (2b) If d > B, the geometric profile bound exceeds B for every
0 <= rho < 1 and m >= 1: the profile cannot certify sum <= B. -/
theorem profile_bound_gt_of_gt {d rho B : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hd : 0 ≤ d) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hBd : B < d) :
    B < d * (1 - rho ^ m) / (1 - rho) := by
  have h1m : (0 : ℝ) < 1 - rho := by linarith
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hpow : rho ^ (m' + 1) ≤ rho := by
    rw [pow_succ]
    calc rho ^ m' * rho ≤ 1 * rho :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ hrho0 (le_of_lt hrho1)) hrho0
      _ = rho := one_mul rho
  have hfrac1 : (1 : ℝ) ≤ (1 - rho ^ (m' + 1)) / (1 - rho) := by
    rw [le_div_iff₀ h1m]
    linarith
  have hge : d ≤ d * (1 - rho ^ (m' + 1)) / (1 - rho) := by
    rw [mul_div_assoc]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hfrac1)]
  linarith

/-- (3) Tail cap: delta 0 >= (1 - t) * S implies
S <= delta 0 / (1 - t) and tail <= t / (1 - t) * delta 0. -/
theorem tail_cap {S delta0 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : (1 - t) * S ≤ delta0) :
    S ≤ delta0 / (1 - t)
      ∧ S - delta0 ≤ t / (1 - t) * delta0 := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  constructor
  · rw [le_div_iff₀ h1t]
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1t]
    nlinarith [h]

#print axioms delta_zero_le_of_sum_le
#print axioms sum_le_of_geometric_profile
#print axioms profile_bound_gt_of_gt
#print axioms tail_cap

end DeltaZeroTailCap
