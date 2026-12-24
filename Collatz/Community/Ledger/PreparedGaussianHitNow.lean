import Collatz.Community.Ledger.PreparedSeparatedGapNow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace CollatzConjecture.PreparedGaussianHitNow
open Function
open PreparedSeparatedGapNow SymbolicSurvivalDirectNow SymbolicAffineFairBits
open PreparedActualTailNow
noncomputable section
set_option maxHeartbeats 3000000

private def g (x : ℝ) : ℝ := (x-1)*Real.exp x+(x+1)*Real.exp (-x)

private theorem g_deriv (x : ℝ) :
    HasDerivAt g (x*(Real.exp x-Real.exp (-x))) x := by
  have h1 := (hasDerivAt_id x).sub_const 1
  have h2 := (hasDerivAt_id x).add_const 1
  have h3 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  convert (h1.mul (Real.hasDerivAt_exp x)).add (h2.mul h3) using 1
  all_goals
    try funext y
    first
    | simp [g, id, Pi.mul_apply, Pi.add_apply, Function.comp_apply] <;> ring
    | ring

private theorem g_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
  have hg : MonotoneOn g (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (g_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (g_deriv x).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0≤y := interior_subset hy
      rw [(g_deriv y).deriv]
      exact mul_nonneg hy0 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have h := hg (show (0:ℝ) ∈ Set.Ici 0 by simp) hx hx
  simpa [g] using h

private def f (x : ℝ) : ℝ := 2-Real.exp (-x^2/2)*(Real.exp x+Real.exp (-x))

private theorem f_deriv (x : ℝ) :
    HasDerivAt f (Real.exp (-x^2/2)*g x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y^2/2) (-x) x := by
    convert ((hasDerivAt_id x).pow 2).neg.div_const 2 using 1 <;> simp [id] <;> ring
  have h2 := (Real.hasDerivAt_exp (-x^2/2)).comp x h1
  have h3 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  convert (hasDerivAt_const x (2:ℝ)).sub (h2.mul ((Real.hasDerivAt_exp x).add h3)) using 1
  all_goals
    try funext y
    first
    | simp [f,g,id,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply] <;> ring
    | ring

/-- Elementary Gaussian moment bound, proved via monotonicity of two
explicit differentiable functions on the positive half-line. -/
theorem tilt_exp_bound (x : ℝ) (hx : 0≤x) :
    tilt (Real.exp (-x)) ≤ Real.exp (x^2/2) := by
  have hf : MonotoneOn f (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y _ => (f_deriv y).continuousAt.continuousWithinAt
    · exact fun y _ => (f_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0≤y := interior_subset hy
      rw [(f_deriv y).deriv]
      exact mul_nonneg (Real.exp_pos _).le (g_nonneg y hy0)
  have h : 0 ≤ f x := by
    have hh := hf (show (0:ℝ) ∈ Set.Ici 0 by simp) hx hx
    have hzero : f 0=0 := by norm_num [f]
    rw [hzero] at hh
    exact hh
  have hp : 0 < Real.exp (-x^2/2) := Real.exp_pos _
  have hmul : Real.exp (-x^2/2)*Real.exp (x^2/2)=1 := by
    rw [←Real.exp_add,show -x^2/2+x^2/2=0 by ring,Real.exp_zero]
  have hinv : (Real.exp (-x))⁻¹=Real.exp x := by rw [←Real.exp_neg,neg_neg]
  unfold tilt
  rw [hinv]
  unfold f at h
  by_contra! hgt
  have hh := mul_pos hp (sub_pos.mpr hgt)
  nlinarith only [h,hmul,hh]

theorem gaussian_tilt (D H : ℕ) (hH : 0<H) :
    let r := Real.exp (-((D:ℝ)/(H:ℝ)))
    r^D*tilt r^H ≤ Real.exp (-(D:ℝ)^2/(2*(H:ℝ))) := by
  let x : ℝ := (D:ℝ)/(H:ℝ)
  let r := Real.exp (-x)
  have hHp : (0:ℝ)<H := by exact_mod_cast hH
  have hx : 0≤x := by dsimp [x];positivity
  have hr0 : 0<r := Real.exp_pos _
  have ht0 : 0≤tilt r := by unfold tilt; positivity
  have h := tilt_exp_bound x hx
  change r^D*tilt r^H ≤ _
  calc
    _ ≤ r^D*(Real.exp (x^2/2))^H :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 h _) (pow_nonneg hr0.le _)
    _ = _ := by
      unfold r
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
      congr 1
      dsimp [x]
      field_simp [ne_of_gt hHp]
      <;> ring

theorem gaussian_hit_gap (s : State) (D H : ℕ) (hD : D ≤ s.1) (hH : 0<H) :
    1-surv absorb H s ≤ Real.exp (-(D:ℝ)^2/(2*(H:ℝ))) := by
  let r := Real.exp (-((D:ℝ)/(H:ℝ)))
  have hr : 0<r := Real.exp_pos _
  have hr1 : r≤1 := by
    dsimp [r]
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))
  exact (hit_tilt_gap r hr hr1 H D s hD).trans (gaussian_tilt D H hH)

open PureIntegerRelayTail (a)
local notation "gradeP" => PurePreparedDensityFiniteNow.grade

theorem lower_gaussian_tail (m r N n H X : ℕ)
    (hn : m+7≤n) (hroom : n≤a r) (hN : N%2=1) (hH : 0<H) (hX : 0<X) :
    let frac := ((physicalFailures (fun i => 3^(a (gradeP m r N i)-4)-1)
      (fun i => 3^(a (gradeP m r N i)-n)-1) (m+3+H) X).card:ℝ)/(X:ℝ)
    1-frac ≤ Real.exp (-((n-(m+7):ℕ):ℝ)^2/(2*(H:ℝ)))+2*(2:ℝ)^H/(X:ℝ) := by
  let D := n-(m+7)
  let z := Real.exp (-((D:ℝ)/(H:ℝ)))
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := by
    dsimp [z]
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))
  have h := (lower_gap_tail m r N n H X hn hroom hN hX).2 z hz hz1
  have hg := gaussian_tilt D H hH
  change z^D*tilt z^H ≤ _ at hg
  dsimp only at h ⊢
  linarith
#print axioms tilt_exp_bound
#print axioms gaussian_hit_gap
#print axioms lower_gaussian_tail
end
end CollatzConjecture.PreparedGaussianHitNow
