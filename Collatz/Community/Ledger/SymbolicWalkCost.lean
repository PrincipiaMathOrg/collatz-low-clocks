import Collatz.Community.Ledger.SymbolicMergerValuation
import Mathlib

namespace CollatzConjecture.SymbolicWalkCost
open SymbolicMergerValuation Finset
noncomputable section
set_option maxHeartbeats 5000000

/-- Green supersolution for the simple symmetric exponent walk killed at zero. -/
def green (j q : ℕ) : ℝ := 2 * ((min j q : ℕ) : ℝ)

theorem green_drift (j q : ℕ) :
    green j (q+1) - (green j q + green j (q+2))/2 =
      if j=q+1 then 1 else 0 := by
  rcases lt_trichotomy j (q+1) with h | h | h
  · have h0 : j ≤ q := by omega
    have h1 : j ≤ q+1 := by omega
    have h2 : j ≤ q+2 := by omega
    simp [green,min_eq_left h0,min_eq_left h1,min_eq_left h2,ne_of_lt h] <;> ring
  · subst j
    have h0 : q ≤ q+1 := by omega
    have h1 : q+1 ≤ q+2 := by omega
    simp [green,min_eq_right h0,min_eq_left h1] <;> ring
  · have h0 : q ≤ j := by omega
    have h1 : q+1 ≤ j := by omega
    have h2 : q+2 ≤ j := by omega
    simp [green,min_eq_right h0,min_eq_right h1,min_eq_right h2,ne_of_gt h] <;> ring

def potential (A : ℕ) (cost : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ range (A-1), green (j+1) q * cost (j+1)

theorem potential_zero (A : ℕ) (cost : ℕ → ℝ) : potential A cost 0=0 := by
  simp [potential,green]

theorem potential_drift (A q : ℕ) (cost : ℕ → ℝ) (hq : q+1<A) :
    potential A cost (q+1) -
      (potential A cost q + potential A cost (q+2))/2 = cost (q+1) := by
  have hq' : q ∈ range (A-1) := mem_range.mpr (by omega)
  calc
    _ = ∑ j ∈ range (A-1),
        (green (j+1) (q+1)-(green (j+1) q+green (j+1) (q+2))/2)*cost (j+1) := by
      unfold potential
      rw [←Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j ∈ range (A-1), if j=q then cost (j+1) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [green_drift]
      by_cases h : j=q
      · simp [h]
      · have h' : j+1 ≠ q+1 := by omega
        simp [h,h']
    _ = cost (q+1) := by simp [hq']

theorem potential_nonneg (A q : ℕ) (cost : ℕ → ℝ)
    (hc : ∀ j, 0≤cost j) : 0≤potential A cost q := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (by unfold green; positivity) (hc _)

theorem potential_le (A q : ℕ) (cost : ℕ → ℝ) (hc : ∀ j, 0≤cost j) :
    potential A cost q ≤ 2*(q:ℝ) * ∑ j ∈ range (A-1), cost (j+1) := by
  unfold potential
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (hc _)
  unfold green
  have h : ((min (j+1) q:ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast min_le_right (j+1) q
  linarith

theorem wait_sum (A : ℕ) : (∑ j ∈ range A, (tau (j+1)+2)) ≤ 4*A+A/2 := by
  have eq : ∀ n : ℕ, (∑ j ∈ range n, (tau (j+1)+2))=budget n+n := by
    intro n
    induction n with
    | zero => simp [budget,floorSum]
    | succ n ih =>
      rw [sum_range_succ,ih]
      have h := budget_step (n+1) (by omega)
      rw [show n+1-1=n by omega] at h
      omega
  rw [eq]
  have h := budget_le A
  omega

def clockCost (j : ℕ) : ℝ := (tau j : ℝ)+2

theorem clockCost_nonneg (j : ℕ) : 0≤clockCost j := by unfold clockCost; positivity

/-- For the physical-tick corrector, the Green sum has linear product
bound in initial exponent and barrier, using the summed valuation budget. -/
theorem valuation_cost (A q : ℕ) :
    potential A clockCost q ≤ 9*(q:ℝ)*(A:ℝ) := by
  have h := potential_le A q clockCost clockCost_nonneg
  have hs := wait_sum (A-1)
  have hs' : (∑ j ∈ range (A-1), clockCost (j+1)) ≤ (9/2:ℝ)*(A:ℝ) := by
    have h0 : (∑ j ∈ range (A-1), clockCost (j+1)) =
        ((∑ j ∈ range (A-1), (tau (j+1)+2) : ℕ) : ℝ) := by
      push_cast <;> rfl
    rw [h0]
    have h1 : 2*(∑ j ∈ range (A-1), (tau (j+1)+2)) ≤ 9*A := by omega
    have h2 : (2:ℝ)*((∑ j ∈ range (A-1), (tau (j+1)+2) : ℕ) : ℝ) ≤ 9*(A:ℝ) := by exact_mod_cast h1
    linarith
  have hh := mul_le_mul_of_nonneg_left hs' (show 0≤2*(q:ℝ) by positivity)
  linarith

theorem valuation_cost_lower (A q : ℕ) (hq : 0<q) (hA : q<A) :
    clockCost q ≤ potential A clockCost q := by
  have hmem : q-1 ∈ range (A-1) := mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f:=fun j => green (j+1) q*clockCost (j+1))
    (fun j hj => mul_nonneg (by unfold green; positivity) (clockCost_nonneg _)) hmem
  have hq' : q-1+1=q := by omega
  rw [hq'] at h
  have hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hm := mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*(q:ℝ) by linarith) (clockCost_nonneg q)
  rw [show green q q=2*(q:ℝ) by simp [green]] at h
  have hm' : clockCost q ≤ 2*(q:ℝ)*clockCost q := by simpa only [one_mul] using hm
  exact hm'.trans h

end
end CollatzConjecture.SymbolicWalkCost
