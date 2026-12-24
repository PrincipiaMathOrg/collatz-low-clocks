import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace CollatzConjecture.OriginalInverseSignedPotential
open Finset
noncomputable def potential (x : ℝ) (j : ℕ) :=
  (1/4:ℝ)^j*Real.sqrt ((2^(j+1)*x+1)/3)

private theorem reduce {x : ℝ} (pos : 0≤x) {j p : ℕ} (hp : p≤2) :
    potential x (j+p) ≤ (2*(1/4:ℝ)^p)*potential x j :=by
  have room : ((2:ℝ)^(j+p+1)*x+1)/3 ≤4*((2^(j+1)*x+1)/3) :=by
    rw [show j+p+1=j+1+p by omega,pow_add]
    have bound : (2:ℝ)^p≤4 :=calc
      (2:ℝ)^p ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) hp
      _ = _ := by norm_num
    have m:=mul_le_mul_of_nonneg_left bound (show 0≤(2:ℝ)^(j+1) by positivity)
    have n:=mul_le_mul_of_nonneg_right m pos
    linarith
  have q:=Real.sqrt_le_sqrt room
  rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ))] at q
  rw [show Real.sqrt (4:ℝ)=2 by norm_num] at q
  calc
    potential x (j+p) ≤ (1/4:ℝ)^(j+p)*(2*Real.sqrt ((2^(j+1)*x+1)/3)) :=by
      unfold potential
      exact mul_le_mul_of_nonneg_left q (by positivity)
    _ = (2*(1/4:ℝ)^p)*potential x j :=by unfold potential;rw [pow_add];ring

private theorem half {x : ℝ} (large : 5≤x) : potential x 0 ≤ (343/400:ℝ)*Real.sqrt x :=by
  have sq:=Real.sq_sqrt (by linarith : 0≤x)
  have val:=Real.sq_sqrt (by linarith : 0≤(2*x+1)/3)
  have nr:=Real.sqrt_nonneg x
  have nl:=Real.sqrt_nonneg ((2*x+1)/3)
  simp only [potential,pow_zero,zero_add,pow_one,one_mul]
  apply (sq_le_sq₀ nl (by positivity : 0≤(343/400:ℝ)*Real.sqrt x)).mp
  nlinarith only [large,sq,val]

theorem terms {x : ℝ} (large : 5≤x) {p : ℕ} (parity : p≤1) (i : ℕ) :
    potential x (p+2*i) ≤ (1/8:ℝ)^i*((343/400)*Real.sqrt x) :=by
  have pos : 0≤x :=by linarith
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,pow_zero,one_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp parity with rfl|rfl
    · exact half large
    · have small:=reduce (j:=0) pos (by decide : 1≤2)
      norm_num at small
      have hv : 0≤potential x 0 :=by unfold potential;positivity
      linarith [half large]
  | succ i ih =>
    have step:=reduce (j:=p+2*i) pos (by decide : 2≤2)
    rw [show p+2*(i+1)=p+2*i+2 by omega]
    norm_num at step
    rw [pow_succ]
    nlinarith only [step,ih]
private theorem geometric (n : ℕ) :
    ∑ i ∈ range n,(1/8:ℝ)^i + (8/7)*(1/8)^n = 8/7 :=by
  induction n with
  | zero => norm_num
  | succ n ih =>rw [sum_range_succ,pow_succ];linarith

theorem contraction {x : ℝ} (large : 5≤x) {p : ℕ} (parity : p≤1) (n : ℕ) :
    ∑ i ∈ range n,potential x (p+2*i) ≤ (49/50:ℝ)*Real.sqrt x :=by
  have g : (∑ i ∈ range n,(1/8:ℝ)^i) ≤8/7 :=by
    have hp : 0≤(8/7:ℝ)*(1/8)^n :=by positivity
    linarith [geometric n]
  calc
    _ ≤ ∑ i ∈ range n,(1/8:ℝ)^i*((343/400)*Real.sqrt x) :=
      sum_le_sum fun i _=>terms large parity i
    _ = (∑ i ∈ range n,(1/8:ℝ)^i)*((343/400)*Real.sqrt x) :=by rw [sum_mul]
    _ ≤ (8/7)*((343/400)*Real.sqrt x) :=mul_le_mul_of_nonneg_right g (by positivity)
    _ = _ :=by ring
#print axioms contraction
end CollatzConjecture.OriginalInverseSignedPotential
