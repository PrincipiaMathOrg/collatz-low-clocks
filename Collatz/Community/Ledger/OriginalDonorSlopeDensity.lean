import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Approximation of donor slopes with a prescribed halving residue

The natural multiples of the forced logarithmic halving increment are
dense modulo the logarithmic gain of three odd moves. This leaves the
whole ternary address available while placing the real slope in any
prescribed open contraction interval.
-/
namespace CollatzConjecture.OriginalDonorSlopeDensity

open Real Set

noncomputable def slope (k m : ℕ) : ℝ := (2:ℝ)^(3*k+m)/3^(3*k)

/-- The two block gains are multiplicatively independent. -/
theorem irrational_gain : Irrational (Real.log (27/8) / Real.log 2) := by
  rintro ⟨r,hr⟩
  have l : 0<Real.log (27/8) := Real.log_pos (by norm_num)
  have b : 0<Real.log 2 := Real.log_pos (by norm_num)
  have rpos : (0:ℝ)<r := hr ▸ div_pos l b
  have npos : 0≤r.num := Rat.num_nonneg.mpr (by exact_mod_cast rpos.le)
  have cast : (r.num.toNat:ℝ)=(r.num:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg npos)
  have pp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have frac:=hr
  rw [Rat.cast_def,div_eq_div_iff pp.ne' b.ne'] at frac
  have mass : (27/8:ℝ)^r.den=2^r.num.toNat := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow,Real.log_pow,cast];linarith
  rw [div_pow,div_eq_iff (by positivity)] at mass
  have nat : 27^r.den=2^r.num.toNat*8^r.den := by exact_mod_cast mass
  have odd : Odd ((27:ℕ)^r.den) := (by decide : Odd (27:ℕ)).pow
  have even : Even ((2:ℕ)^r.num.toNat*8^r.den) :=
    ((by decide : Even (8:ℕ)).pow_of_ne_zero r.den_pos.ne').mul_left _
  exact (Nat.not_even_iff_odd.mpr odd) (nat ▸ even)

/-- A one-sided irrational rotation visits every open real interval
modulo its period. The winding number is retained. -/
theorem rotation {a p l u : ℝ} (pos : 0<p) (irr : Irrational (a/p)) (room : l<u) :
    ∃ (n : ℕ) (z : ℤ), l < (n:ℝ)*a-(z:ℝ)*p ∧ (n:ℝ)*a-(z:ℝ)*p < u := by
  let : Fact (0<p) := ⟨pos⟩
  have dense : DenseRange (fun n : ℕ => n • (a : AddCircle p)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  have op : IsOpenMap ((↑) : ℝ → AddCircle p) := QuotientAddGroup.isOpenMap_coe
  obtain ⟨n,y,hy,eq⟩:=dense.exists_mem_open (op _ (isOpen_Ioo (a:=l) (b:=u)))
    ((Set.nonempty_Ioo.mpr room).image _)
  have same : (((n:ℝ)*a:ℝ) : AddCircle p) = (y : AddCircle p) := by
    rw [←nsmul_eq_mul,AddCircle.coe_nsmul];exact eq.symm
  obtain ⟨z,hz⟩ : ∃ z : ℤ, z • p=(n:ℝ)*a-y := by
    rw [←AddCircle.coe_eq_zero_iff,AddCircle.coe_sub,same,sub_self]
  rw [zsmul_eq_mul] at hz
  exact ⟨n,z,by linarith [hy.1],by linarith [hy.2]⟩

theorem slope_pos (k m : ℕ) : 0<slope k m := by unfold slope;positivity

theorem log_slope (k m : ℕ) : Real.log (slope k m)=(m:ℝ)*Real.log 2-k*Real.log (27/8) := by
  have t : Real.log 27=3*Real.log 3 := by simpa only [show (3:ℝ)^3=27 by norm_num,Nat.cast_ofNat] using Real.log_pow (3:ℝ) 3
  have e : Real.log 8=3*Real.log 2 := by simpa only [show (2:ℝ)^3=8 by norm_num,Nat.cast_ofNat] using Real.log_pow (2:ℝ) 3
  unfold slope
  rw [Real.log_div (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) (pow_ne_zero _ (by norm_num : (3:ℝ)≠0)),
    Real.log_pow,Real.log_pow,Real.log_div (by norm_num : (27:ℝ)≠0) (by norm_num : (8:ℝ)≠0),t,e]
  push_cast;ring

/-- Every positive open interval below one occurs at arbitrarily large
clocks in every positive-step arithmetic progression of halving lengths.
In particular this applies to the forced step 2·3^(grade−1). -/
theorem approximate (P m₀ D : ℕ) (period : 0<P) {l u : ℝ}
    (positive : 0<l) (room : l<u) (cap : u≤1) :
    ∃ (k m t : ℕ), D<k ∧ D<m ∧ m=m₀+P*t ∧ l<slope k m ∧ slope k m<u := by
  let J:=2*(D+1)
  let base:=m₀+P*J
  let p:=Real.log (27/8)
  let a:=(P:ℝ)*Real.log 2
  have pp : 0<p := Real.log_pos (by norm_num)
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have irr : Irrational (a/p) := by
    dsimp only [a,p]
    rw [mul_div_assoc,←inv_div]
    exact irrational_natCast_mul_iff.mpr ⟨period.ne',irrational_gain.inv⟩
  let shift:=(base:ℝ)*Real.log 2
  have lr : Real.log l-shift < Real.log u-shift := by linarith [Real.log_lt_log positive room]
  obtain ⟨t,z,low,high⟩:=rotation pp irr lr
  let m:=base+P*t
  have logmass : (m:ℝ)*Real.log 2=shift+(t:ℝ)*a := by
    dsimp only [m,shift,a];push_cast;ring
  have low' : Real.log l<(m:ℝ)*Real.log 2-(z:ℝ)*p := by linarith
  have high' : (m:ℝ)*Real.log 2-(z:ℝ)*p<Real.log u := by linarith
  have uc : Real.log u≤0 := by simpa only [Real.log_one] using Real.log_le_log (positive.trans room) cap
  have m0 : 2*(D+1)≤m := (Nat.le_mul_of_pos_left J period).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have nz : 0<(z:ℝ)*p := by nlinarith [show 0≤(m:ℝ)*Real.log 2 by positivity]
  have zpos : 0≤z := by exact_mod_cast (pos_of_mul_pos_left nz pp.le).le
  let k:=z.toNat
  have kz : (k:ℝ)=(z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg zpos
  have pc : p≤2*Real.log 2 := by
    have val:=Real.log_le_log (by norm_num : 0<(27/8:ℝ)) (by norm_num : (27/8:ℝ)≤2^2)
    simpa only [p,Real.log_pow,Nat.cast_ofNat] using val
  have ke : (m:ℝ)<2*k := by
    apply lt_of_mul_lt_mul_right (a:=Real.log 2)
    have gc:=mul_le_mul_of_nonneg_left pc (Nat.cast_nonneg k)
    rw [←kz] at high'
    · linarith
    · exact lp.le
  have kn : m<2*k := by exact_mod_cast ke
  refine ⟨k,m,J+t,by omega,by omega,by dsimp only [m,base];ring,?_,?_⟩
  · apply (Real.log_lt_log_iff positive (slope_pos ..)).mp
    simpa only [log_slope,kz,p] using low'
  · apply (Real.log_lt_log_iff (slope_pos ..) (positive.trans room)).mp
    simpa only [log_slope,kz,p] using high'

#print axioms irrational_gain
#print axioms rotation
#print axioms approximate
end CollatzConjecture.OriginalDonorSlopeDensity
