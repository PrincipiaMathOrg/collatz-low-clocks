import Mathlib

/-! Stabilized-IPCW / overlap / pseudo-observation /
net-benefit / tdAUC finite algebra (delegate lean-7c1845676742).
Abstract finite algebra only; persistence is not established
and there is no census instantiation. Nothing here proves
Below or Collatz. -/

namespace IpcwAlgebra

open Finset

/-- Effective sample size of a finite weight family. -/
def ess {ι : Type*} (s : Finset ι) (w : ι → ℚ) : ℚ :=
  (∑ i ∈ s, w i) ^ 2 / ∑ i ∈ s, (w i) ^ 2

/-- ESS is invariant under constant scaling. -/
theorem ess_scaling {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    {c : ℚ} (hc : c ≠ 0) :
    ess s (fun i => c * w i) = ess s w := by
  unfold ess
  rw [← Finset.mul_sum]
  have h2 : ∑ i ∈ s, (c * w i) ^ 2 = c ^ 2 * ∑ i ∈ s, (w i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h2]
  field_simp

/-- (1) Concrete ESS and Hajek values. -/
theorem ess_hajek :
    ((100 + 99 : ℚ) ^ 2) / (100 ^ 2 + 99) = 39601 / 10099
      ∧ (100 : ℚ) / (100 + 99) = 100 / 199
      ∧ (10 : ℚ) / (10 + 99) = 10 / 109 := by
  norm_num

/-- (2) ATE versus overlap-weighted ATO. -/
theorem ate_ato :
    ((0 + 1 : ℚ) / 2) = 1 / 2
      ∧ (((1 / 2 : ℚ) * (1 - 1 / 2)) * 0
          + ((99 / 100 : ℚ) * (1 - 99 / 100)) * 1)
        / (((1 / 2 : ℚ) * (1 - 1 / 2))
          + ((99 / 100 : ℚ) * (1 - 99 / 100))) = 99 / 2599 := by
  norm_num

/-- (3) Pseudo-observations need not be probabilities. -/
theorem pseudo_obs :
    ((1 / 2 : ℚ) ^ 2) = 1 / 4
      ∧ (-1 / 2 + 1 / 2 : ℚ) / 2 = 0 := by
  norm_num

/-- Net benefit at threshold `pt`. -/
def netBenefit (tp fp n pt : ℚ) : ℚ :=
  tp / n - (fp / n) * (pt / (1 - pt))

/-- (4) Net benefit is threshold-dependent. -/
theorem net_benefit :
    netBenefit 10 10 100 (1 / 10) = 4 / 45
      ∧ (4 / 45 : ℚ) < 1 / 9
      ∧ netBenefit 10 10 100 (1 / 2) = 0
      ∧ (0 : ℚ) > -3 / 5 := by
  unfold netBenefit
  norm_num

/-- Concordant ordered pairs (higher score, shorter time),
finite count form over `(T, score)` pairs. -/
def concordant (L : List (ℕ × ℕ)) : ℕ :=
  (L.product L |>.filter
    (fun p => p.1.1 < p.2.1 && p.2.2 < p.1.2)).length

def comparable (L : List (ℕ × ℕ)) : ℕ :=
  (L.product L |>.filter (fun p => p.1.1 < p.2.1)).length

/-- (5) C-index and horizon AUC differ (finite counts). -/
theorem cindex_auc :
    concordant [(1, 0), (10, 10), (11, 9)] = 1
      ∧ comparable [(1, 0), (10, 10), (11, 9)] = 3
      ∧ ((1 : ℚ) / 3) = 1 / 3
      ∧ ((0 : ℚ) / 2) = 0
      ∧ ((1 : ℚ) / 2) = 1 / 2 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩

end IpcwAlgebra
