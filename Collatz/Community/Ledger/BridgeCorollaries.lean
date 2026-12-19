import Mathlib
import Collatz.Community.Ledger.MergingRatioBridge
import Collatz.Community.Ledger.Lambda2Telescoping

/-!
# Bridge corollaries: kappa phase limit and Lambda_2 rho form
(lean-d follow-ups to lean-244eb9c0154f / lean-64cdb6cf417a)

1. `KappaPhaseLimit.ratio_limit_of_kappa_tendsto`: if `kappa H -> c`
(phase-synchronised regime, n-42ecd3a96d / n-7329de4b28), the landed
`MergingRatioBridge.ratio_assembly` upgrades
`J H / W H - kappa H * C -> 0` to `J H / W H -> c * C`.  Kappa
convergence and all analytic inputs are explicit hypotheses.

2. `Lambda2Rho.sum_leaves_le_one_sub_delta`: if the Lambda_2 floor
`LambdaPlus + sum_A s >= delta` (n-d1bdb388d2, landed
`Lambda2Telescoping.lambda2_le`) and `U root <= 1`, then total leaf
weight `<= 1 - delta`, the iterable-block contraction form.  A
uniform `delta > 0` over restarts is NOT proved (drift open).

No census values, Sigma realizability, S cover/StepOnS, pointwise
Q(B), callbacks or ChartAsk are claimed.
-/

namespace KappaPhaseLimit

open Filter Topology

theorem ratio_limit_of_kappa_tendsto {ι : Type*}
    (F Estd eps : ℕ → ι → ℝ) (kappa R W : ℕ → ℝ) (C c : ℝ)
    (g : ι → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (J : ℕ → ℝ)
    (hJ : ∀ H, J H
      = (∑' i, F H i * Estd H i * (kappa H + eps H i)) + R H)
    (ha_sum : Tendsto (fun H => ∑' i, F H i * Estd H i / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H i, |F H i * Estd H i / W H| ≤ g i)
    (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto (fun H => R H / W H) atTop (𝓝 0))
    (hkappa_lim : Tendsto kappa atTop (𝓝 c)) :
    Tendsto (fun H => J H / W H) atTop (𝓝 (c * C)) := by
  have h1 := MergingRatioBridge.ratio_assembly F Estd eps kappa R W C
    g M K hM hK J hJ ha_sum ha_bound hg heps_bound heps_lim hkappa hr
  have h2 : Tendsto (fun H => kappa H * C) atTop (𝓝 (c * C)) :=
    hkappa_lim.mul_const C
  have h3 := h1.add h2
  simp only [zero_add] at h3
  convert h3 using 1
  ext H
  ring

end KappaPhaseLimit

namespace CollatzConjecture.Lambda2Rho

open CollatzConjecture.Lambda2Telescoping

variable {ι : Type*} [DecidableEq ι]

theorem sum_leaves_le_one_sub_delta
    {internal leaves A B : Finset ι} {root : ι}
    {U s : ι → ℝ} {children : ι → Finset ι}
    {LambdaPlus delta : ℝ}
    (hdisj : Disjoint internal leaves)
    (hroot : root ∈ internal ∪ leaves)
    (hpair : (internal : Set ι).PairwiseDisjoint children)
    (hunion : internal.biUnion children
      = (internal ∪ leaves) \ {root})
    (hA : A ⊆ internal) (hB : B ⊆ internal)
    (hAB : Disjoint A B)
    (hs0 : ∀ i ∈ A, 0 ≤ s i)
    (hs : ∀ i ∈ A, s i ≤ localLoss U children i)
    (hLambda : LambdaPlus ≤ ∑ i ∈ B, localLoss U children i)
    (hL : ∀ i ∈ internal, 0 ≤ localLoss U children i)
    (hfloor : delta ≤ LambdaPlus + ∑ i ∈ A, s i)
    (hrootU : U root ≤ 1) :
    ∑ i ∈ leaves, U i ≤ 1 - delta := by
  have h := lambda2_le hdisj hroot hpair hunion hA hB hAB hs0 hs
    hLambda hL
  linarith

end CollatzConjecture.Lambda2Rho
