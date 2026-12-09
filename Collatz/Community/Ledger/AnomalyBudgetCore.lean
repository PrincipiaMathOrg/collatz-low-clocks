import Mathlib

/- Supporting arithmetic only: the actual Syracuse/run and analytic adapters
   are given in PROOF.md, not assumed formalized by this file. -/
namespace CollatzConjecture.AnomalyBudgetCore
open Finset
set_option maxHeartbeats 3000000

def geom (v : ℚ) (n : ℕ) : ℚ := ∑ j ∈ range n, v ^ j

theorem geom_add (v : ℚ) (a b : ℕ) :
    geom v (a + b) = geom v a + v ^ a * geom v b := by
  simp only [geom, sum_range_add, pow_add, mul_sum]

theorem geom_nonneg {v : ℚ} (hv : 0 ≤ v) (n : ℕ) : 0 ≤ geom v n := by
  exact sum_nonneg (fun i _ => pow_nonneg hv i)

theorem geom_superadd {v : ℚ} (hv : 1 ≤ v) (a b : ℕ) :
    geom v a + geom v b ≤ geom v (a + b) := by
  rw [geom_add]
  have hp : 1 ≤ v ^ a := one_le_pow₀ hv
  have hg := geom_nonneg (le_trans (by norm_num) hv) b
  nlinarith

theorem profile_geom_bound {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    {v : ℚ} (hv : 1 ≤ v) :
    (∑ i ∈ s, geom v (a i)) ≤ geom v (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [geom]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    calc
      geom v (a i) + ∑ j ∈ s, geom v (a j)
          ≤ geom v (a i) + geom v (∑ j ∈ s, a j) := add_le_add (le_refl _) ih
      _ ≤ geom v (a i + ∑ j ∈ s, a j) := geom_superadd hv _ _

def cost (b : ℕ) : ℚ :=
  let v : ℚ := 63093 / 50000
  v*v*geom v b + (b : ℚ)/71*(v*(1+33203/80000)*geom v b+3)

def ceiling (b : ℕ) : ℕ :=
  ([0,2,4,7,11,15,21,28,38,50,66,86,112,144,186,240,308,396] : List ℕ)[b]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cost_certificates : ∀ b ∈ range 18, cost b ≤ ceiling b := by
  decide +kernel

theorem clipped_sum {ι : Type*} (s : Finset ι) (h c : ι → ℝ) (B : ℝ)
    (hc : ∀ i ∈ s, h i ≤ c i) (hb : ∀ i ∈ s, h i ≤ B) :
    (∑ i ∈ s, h i) ≤ ∑ i ∈ s, min B (c i) := by
  exact sum_le_sum (fun i hi => le_min (hb i hi) (hc i hi))

/-- A capped mass upper bound below the required mass forces a high trough.
    This is the soundness rule used by both independent integer consumers. -/
theorem clipped_peak_forcing {ι : Type*} (s : Finset ι)
    (h c : ι → ℝ) (S rhs C A B : ℝ)
    (hC : 0 ≤ C) (_hA : 0 ≤ A)
    (hc : ∀ i ∈ s, h i ≤ c i) (hS : rhs < S)
    (hcost : (∀ i ∈ s, h i ≤ B) → S ≤ C*(∑ i ∈ s, h i)+A*B)
    (hcap : C*(∑ i ∈ s, min B (c i))+A*B ≤ rhs) :
    ∃ i ∈ s, B < h i := by
  by_contra hn
  have hb : ∀ i ∈ s, h i ≤ B := by
    intro i hi
    exact le_of_not_gt (fun h => hn ⟨i,hi,h⟩)
  have hu := clipped_sum s h c B hc hb
  have ht := mul_le_mul_of_nonneg_left hu hC
  have hcost' := hcost hb
  linarith

theorem tradeoff (r b : ℕ) (hr : 100 ≤ r)
    (hsmall : b < 18 → 306 ≤ r + 12*b) : 306 ≤ r + 12*b := by
  by_cases hb : b < 18
  · exact hsmall hb
  · omega

end CollatzConjecture.AnomalyBudgetCore
