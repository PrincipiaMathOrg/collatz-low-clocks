import Collatz.Community.Ledger.PreparedAdaptiveTiltMenuNow

namespace CollatzConjecture.PreparedAdaptiveGaussianMenuNow
open PreparedAdaptiveTiltMenuNow PreparedSeparatedGapNow PreparedGaussianHitNow
noncomputable section
set_option maxHeartbeats 4000000

private theorem reciprocal_exp_gap (x : ℝ) (hx : 0<x) :
    1/(1-Real.exp (-x)) ≤ 1+1/x := by
  let z := Real.exp (-x)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z<1 := by
    dsimp [z]
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hmul : z*Real.exp x=1 := by
    dsimp [z]
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hz.le
  rw [hmul] at hl
  have hprod : (1+x)*(1-z)≥x := by nlinarith only [hl]
  have heq : (1+1/x)*(1-z)=(1+x)*(1-z)/x := by
    field_simp [hx.ne'] <;> ring
  change 1/(1-z)≤1+1/x
  apply (div_le_iff₀ (sub_pos.mpr hz1)).2
  rw [heq]
  apply (le_div_iff₀ hx).2
  simpa using hprod

theorem adaptive_gaussian_bound (d m r N H X : ℕ)
    (hN : N%2=1) (hgap : m+7<d+13) (hH : 0<H) (hX : m+3+H<X) :
    let K := m+3+H
    let D := d+13-(m+7)
    ((eligibleSet d K m r N X).card:ℝ)/(X:ℝ) ≤
      (K:ℝ)/(X:ℝ)+(1+(H:ℝ)/(D:ℝ))*Real.exp (-(D:ℝ)^2/(2*(H:ℝ)))+
        ((K+5:ℕ):ℝ)*2*(2:ℝ)^H/(X:ℝ) := by
  let K := m+3+H
  let D := d+13-(m+7)
  let x : ℝ := (D:ℝ)/(H:ℝ)
  let z := Real.exp (-x)
  have hD : 0<D := by dsimp [D]; omega
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hx : 0<x := div_pos hDr hHr
  have hz : 0<z := Real.exp_pos _
  have hz1 : z<1 := by
    dsimp [z]
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hgeo := reciprocal_exp_gap x hx
  have hinv : 1/x=(H:ℝ)/(D:ℝ) := by
    dsimp [x]
    field_simp [hDr.ne',hHr.ne'] <;> ring
  rw [hinv] at hgeo
  change 1/(1-z)≤_ at hgeo
  have hgauss := gaussian_tilt D H hH
  change z^D*tilt z^H≤_ at hgauss
  have hprod := mul_le_mul hgauss hgeo
    (div_nonneg zero_le_one (sub_pos.mpr hz1).le) (Real.exp_pos _).le
  have hmid : z^D*tilt z^H/(1-z)≤(1+(H:ℝ)/(D:ℝ))*Real.exp (-(D:ℝ)^2/(2*(H:ℝ))) := by
    calc
      _ = (z^D*tilt z^H)*(1/(1-z)) := by ring
      _ ≤ _ := hprod.trans_eq (by ring)
  have hb := adaptive_tilt_bound d m r N H X hN hgap.le hX z hz hz1
  change ((eligibleSet d K m r N X).card:ℝ)/(X:ℝ)≤_ at hb
  dsimp only at hb ⊢
  linarith only [hb,hmid]
#print axioms adaptive_gaussian_bound
end
end CollatzConjecture.PreparedAdaptiveGaussianMenuNow
