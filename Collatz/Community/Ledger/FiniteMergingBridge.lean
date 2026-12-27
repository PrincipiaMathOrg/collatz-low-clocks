import Mathlib
import Collatz.Community.Ledger.MergingRatioBridge
import Collatz.Community.Ledger.BridgeCorollaries

/-!
# Finite-support bridge for the merging coefficient assembly
(lean-d lane; notes `n-42ecd3a96d`, `n-7329de4b28`)

The landed pieces are stated in two different shapes:

* finite: `OffsetJIdentity` / `MergingCoefficientAssembly.finite_ratio_bridge`
  give, at each horizon `H`, a finite decomposition
  `J H = ∑ i ∈ s H, F H i * Eoff H i + R H`;
* analytic: `MergingRatioBridge.ratio_assembly` and
  `KappaPhaseLimit.ratio_limit_of_kappa_tendsto` (BridgeCorollaries)
  assume the `∑'` form
  `J H = (∑' i, F H i * Estd H i * (kappa H + eps H i)) + R H`.

`MergingCoefficientAssembly` explicitly left the finite-to-`∑'`
extension unproved.  This file closes exactly that gap: under the
support hypothesis that `F H i * Estd H i = 0` outside the finite
first-merge set `s H` (terms outside `t ≤ n0` vanish), and the
pointwise offset form `Eoff H i = (kappa H + eps H i) * Estd H i`
on `s H` (in the two landed `OffsetExtension` regimes this holds
with `eps = 0`, `kappa = 1` resp. `kappa = 2 ^ k`), the finite
decomposition rewrites to the `∑'` form, and the ratio conclusions
follow with every analytic input (equal-horizon limit `C`, summable
domination, `eps` vanishing, `R H / W H → 0`, kappa convergence where
used) still an explicit hypothesis.  Nothing about `S`, `StepOnS`,
callbacks or ChartAsk is claimed, and kappa non-convergence (the
phase phenomenon) is not addressed here.
-/

namespace FiniteMergingBridge

open Filter Topology

/-- Finite decomposition rewrites to the `∑'` form assumed by
`MergingRatioBridge.ratio_assembly`, given the offset form on the
finite set and vanishing of `F * Estd` outside it. -/
theorem tsum_form_of_finite {ι : Type*}
    (s : ℕ → Finset ι) (F Estd Eoff eps : ℕ → ι → ℝ)
    (kappa R : ℕ → ℝ) (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑ i ∈ s H, F H i * Eoff H i) + R H)
    (hEoff : ∀ H, ∀ i ∈ s H,
      Eoff H i = (kappa H + eps H i) * Estd H i)
    (hsupp : ∀ H, ∀ i ∉ s H, F H i * Estd H i = 0) :
    ∀ H, J H
      = (∑' i, F H i * Estd H i * (kappa H + eps H i)) + R H := by
  intro H
  rw [hJ H]
  congr 1
  rw [tsum_eq_sum (fun i hi => by
    rw [hsupp H i hi, zero_mul])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hEoff H i hi]
  ring

/-- Ratio assembly from the finite decomposition:
`J H / W H - kappa H * C → 0`, with kappa bounded but not assumed
convergent (phase form). -/
theorem finite_ratio_assembly {ι : Type*}
    (s : ℕ → Finset ι) (F Estd Eoff eps : ℕ → ι → ℝ)
    (kappa R W : ℕ → ℝ) (C : ℝ)
    (g : ι → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑ i ∈ s H, F H i * Eoff H i) + R H)
    (hEoff : ∀ H, ∀ i ∈ s H,
      Eoff H i = (kappa H + eps H i) * Estd H i)
    (hsupp : ∀ H, ∀ i ∉ s H, F H i * Estd H i = 0)
    (ha_sum : Tendsto (fun H => ∑' i, F H i * Estd H i / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H i, |F H i * Estd H i / W H| ≤ g i)
    (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto (fun H => R H / W H) atTop (𝓝 0)) :
    Tendsto (fun H => J H / W H - kappa H * C) atTop (𝓝 0) :=
  MergingRatioBridge.ratio_assembly F Estd eps kappa R W C
    g M K hM hK J
    (tsum_form_of_finite s F Estd Eoff eps kappa R J hJ hEoff hsupp)
    ha_sum ha_bound hg heps_bound heps_lim hkappa hr

/-- Phase-synchronised form from the finite decomposition: if
additionally `kappa H → c`, then `J H / W H → c * C`. -/
theorem finite_ratio_limit_of_kappa_tendsto {ι : Type*}
    (s : ℕ → Finset ι) (F Estd Eoff eps : ℕ → ι → ℝ)
    (kappa R W : ℕ → ℝ) (C c : ℝ)
    (g : ι → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑ i ∈ s H, F H i * Eoff H i) + R H)
    (hEoff : ∀ H, ∀ i ∈ s H,
      Eoff H i = (kappa H + eps H i) * Estd H i)
    (hsupp : ∀ H, ∀ i ∉ s H, F H i * Estd H i = 0)
    (ha_sum : Tendsto (fun H => ∑' i, F H i * Estd H i / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H i, |F H i * Estd H i / W H| ≤ g i)
    (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto (fun H => R H / W H) atTop (𝓝 0))
    (hkappa_lim : Tendsto kappa atTop (𝓝 c)) :
    Tendsto (fun H => J H / W H) atTop (𝓝 (c * C)) :=
  KappaPhaseLimit.ratio_limit_of_kappa_tendsto F Estd eps kappa R W C c
    g M K hM hK J
    (tsum_form_of_finite s F Estd Eoff eps kappa R J hJ hEoff hsupp)
    ha_sum ha_bound hg heps_bound heps_lim hkappa hr hkappa_lim

/-- Constant-regime form from the finite decomposition: if
`kappa H = c` for all `H` (the landed `OffsetExtension` regimes
`c = 1` and `c = 2 ^ k`), then `J H / W H → c * C`, with no separate
kappa bound needed. -/
theorem finite_ratio_limit_of_kappa_eq {ι : Type*}
    (s : ℕ → Finset ι) (F Estd Eoff eps : ℕ → ι → ℝ)
    (kappa R W : ℕ → ℝ) (C c : ℝ)
    (g : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑ i ∈ s H, F H i * Eoff H i) + R H)
    (hEoff : ∀ H, ∀ i ∈ s H,
      Eoff H i = (kappa H + eps H i) * Estd H i)
    (hsupp : ∀ H, ∀ i ∉ s H, F H i * Estd H i = 0)
    (ha_sum : Tendsto (fun H => ∑' i, F H i * Estd H i / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H i, |F H i * Estd H i / W H| ≤ g i)
    (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hr : Tendsto (fun H => R H / W H) atTop (𝓝 0))
    (hkappa_eq : ∀ H, kappa H = c) :
    Tendsto (fun H => J H / W H) atTop (𝓝 (c * C)) := by
  have hkappa_lim : Tendsto kappa atTop (𝓝 c) := by
    have hfun : kappa = fun _ => c := funext hkappa_eq
    rw [hfun]
    exact tendsto_const_nhds
  exact finite_ratio_limit_of_kappa_tendsto s F Estd Eoff eps kappa R W
    C c g M |c| hM (abs_nonneg c) J hJ hEoff hsupp ha_sum ha_bound hg
    heps_bound heps_lim
    (fun H => by rw [hkappa_eq H]) hr hkappa_lim

end FiniteMergingBridge
