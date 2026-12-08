import Collatz.Community.Ledger.HeavyExponentDefect

namespace CollatzConjecture.HeavyCount
open Finset ValleyDiophantine ValleyAnalytic ValleyBlocks BinaryAlphabet

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

theorem gap_before_47468 (k s : ℕ) (hk : 0 < k) (hb : k < 47468)
    (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3) :
    1/(60000:ℝ) ≤ (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have happrox := certified_slope
  rw [show (325919355854421968365 / 205632218873398596256 : ℚ).den =
    205632218873398596256 by decide +kernel, abs_lt] at happrox
  push_cast at happrox
  have hlo : (50508:ℝ)/31867 < OneSidedShapes.slope := by linarith only [happrox.1]
  have hhi : OneSidedShapes.slope < (24727 - 1/40000:ℝ)/15601 := by linarith only [happrox.2]
  unfold OneSidedShapes.slope at hlo hhi
  have hlo' := (lt_div_iff₀ hp).mp hlo
  have hhi' := (div_lt_iff₀ hp).mp hhi
  have hlow : 0 < 31867*Real.log 3 - 50508*Real.log 2 := by linarith only [hlo']
  have hupp : 1/(60000:ℝ) < 24727*Real.log 2 - 15601*Real.log 3 := by
    linarith only [hhi', Real.log_two_gt_d9]
  have ha : 50508*k < 31867*s := by
    by_contra! he
    have hc : (31867:ℝ)*s ≤ 50508*k := by exact_mod_cast he
    nlinarith only [mul_le_mul_of_nonneg_right hc hp.le, hpos,
      mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) hlow]
  have hh : 24727*k ≤ 15601*s := by
    by_contra! hh
    have a := Nat.mul_le_mul_left 15601 (Nat.succ_le_of_lt ha)
    have b := Nat.mul_le_mul_left 31867 (Nat.succ_le_of_lt hh)
    omega
  have ha' : (50508:ℝ)*k + 1 ≤ 31867*s := by exact_mod_cast ha
  have hh' : (24727:ℝ)*k ≤ 15601*s := by exact_mod_cast hh
  nlinarith only [hupp,
    mul_nonneg (show 0 ≤ (31867:ℝ)*s-50508*k-1 by linarith only [ha'])
      (by linarith only [hupp] : 0 ≤ 24727*Real.log 2-15601*Real.log 3),
    mul_nonneg (sub_nonneg.mpr hh') hlow.le]

theorem gap_before_79335 (k s : ℕ) (hk : 0 < k) (hb : k < 79335)
    (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3) :
    1/(93000:ℝ) ≤ (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have happrox := certified_slope
  rw [show (325919355854421968365 / 205632218873398596256 : ℚ).den =
    205632218873398596256 by decide +kernel, abs_lt] at happrox
  push_cast at happrox
  have hlo : (50508:ℝ)/31867 < OneSidedShapes.slope := by linarith only [happrox.1]
  have hhi : OneSidedShapes.slope < (75235 - 1/64000:ℝ)/47468 := by linarith only [happrox.2]
  unfold OneSidedShapes.slope at hlo hhi
  have hlo' := (lt_div_iff₀ hp).mp hlo
  have hhi' := (div_lt_iff₀ hp).mp hhi
  have hlow : 0 < 31867*Real.log 3 - 50508*Real.log 2 := by linarith only [hlo']
  have hupp : 1/(93000:ℝ) < 75235*Real.log 2 - 47468*Real.log 3 := by
    linarith only [hhi', Real.log_two_gt_d9]
  have ha : 50508*k < 31867*s := by
    by_contra! he
    have hc : (31867:ℝ)*s ≤ 50508*k := by exact_mod_cast he
    nlinarith only [mul_le_mul_of_nonneg_right hc hp.le, hpos,
      mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) hlow]
  have hh : 75235*k ≤ 47468*s := by
    by_contra! hh
    have a := Nat.mul_le_mul_left 47468 (Nat.succ_le_of_lt ha)
    have b := Nat.mul_le_mul_left 31867 (Nat.succ_le_of_lt hh)
    omega
  have ha' : (50508:ℝ)*k + 1 ≤ 31867*s := by exact_mod_cast ha
  have hh' : (75235:ℝ)*k ≤ 47468*s := by exact_mod_cast hh
  nlinarith only [hupp,
    mul_nonneg (show 0 ≤ (31867:ℝ)*s-50508*k-1 by linarith only [ha'])
      (by linarith only [hupp] : 0 ≤ 75235*Real.log 2-47468*Real.log 3),
    mul_nonneg (sub_nonneg.mpr hh') hlow.le]

private theorem small_approx (r : ℚ) (hr :
    |(325919355854421968365 / 205632218873398596256 : ℚ) - r| +
    1 / (205632218873398596256 : ℚ)^2 < 1 / (r.den : ℚ)^2) :
    |OneSidedShapes.slope - (r:ℝ)| < 1/(r.den:ℝ)^2 := by
  let R : ℚ := 325919355854421968365 / 205632218873398596256
  have h := certified_slope
  change |OneSidedShapes.slope - (R:ℝ)| < 1/(R.den:ℝ)^2 at h
  rw [show R.den=205632218873398596256 by decide +kernel] at h
  have hu : |(R:ℝ) - (r:ℝ)| + 1/(205632218873398596256:ℝ)^2 < 1/(r.den:ℝ)^2 := by
    change |R-r|+1/(205632218873398596256:ℚ)^2 < 1/(r.den:ℚ)^2 at hr
    have hh := (Rat.cast_lt (K:=ℝ)).mpr hr
    push_cast at hh
    exact hh
  norm_num only [Nat.cast_ofNat] at h
  exact (abs_sub_le OneSidedShapes.slope (R:ℝ) r).trans_lt (by linarith only [h,hu])

private theorem near_gap {r : ℚ} (hr :
    |(325919355854421968365 / 205632218873398596256 : ℚ) - r| +
    1 / (205632218873398596256 : ℚ)^2 < 1 / (r.den : ℚ)^2)
    (k s D : ℕ) (h0 : 0 < k) (hk : 2*k ≤ r.den) (hD : 0 < D)
    (hsize : 200 * r.den ≤ 69 * D) :
    1 / (D:ℝ) ≤ |(s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3| := by
  have hx := ConvergentSpacing.abs_log_difference r (small_approx r hr) (s:ℤ) k h0 hk
  push_cast at hx
  apply le_trans _ hx
  apply (div_le_div_iff₀ (by exact_mod_cast hD) (by positivity : 0 < 2*(r.den:ℝ))).mpr
  have hl : (0.69:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h' : (200:ℝ)*r.den ≤ 69*D := by exact_mod_cast hsize
  nlinarith only [h', mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) D)]


private theorem valley_minimum_cap {s k M D : ℕ} (hM : 1 < M) (hD : 0 < D)
    (hgap : 1/(D:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 22/((M:ℝ)-1)) :
    M ≤ 22*D+1 := by
  have hMr : (0:ℝ) < (M:ℝ)-1 := by
    have hMr' : (1:ℝ) < M := by exact_mod_cast hM
    linarith
  have hc := (div_le_div_iff₀ (by exact_mod_cast hD) hMr).mp (hgap.trans hval)
  have hc' : (M:ℝ) ≤ 22*D+1 := by linarith
  exact_mod_cast hc'



private theorem geometry_cap {C k M b : ℕ} (hC : 0 < C) (hM : 0 < M) (hcap : M ≤ 2^b)
    (hb : 0 < b) (hgeo : (k:ℝ) ≤ C*Real.log M) : (k:ℝ) < C*(b:ℝ)*0.694 := by
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hl := Real.log_le_log hMR (show (M:ℝ)≤2^b by exact_mod_cast hcap)
  rw [Real.log_pow] at hl
  have h2 : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  calc
    (k:ℝ) ≤ C*Real.log M := hgeo
    _ ≤ C*((b:ℝ)*Real.log 2) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    _ < _ := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_left h2 (mul_pos (by exact_mod_cast hC) (by exact_mod_cast hb))

private theorem coarse_period_cap (k s M C : ℕ) (hk0 : 0<k) (hM1 : 1<M)
    (hC0 : 0 < C) (hC : C ≤ 4000) (hgeom : (k:ℝ) ≤ C*Real.log M)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 22/((M:ℝ)-1))
    (hsmall : k < 2^334) : (k:ℝ) < C*24*0.694 := by
  have hM0 : 0 < M := by omega
  have hCR : (C:ℝ) ≤ 4000 := by exact_mod_cast hC
  have habs := abs_of_pos hpos
  by_cases hc : k ≤ 95268
  · have hgap := near_gap (r:=301994/190537) (by decide +kernel) k s 600000 hk0
      (by rw [show (301994/190537:ℚ).den=190537 by decide +kernel]; omega)
      (by decide) (by decide +kernel)
    rw [habs] at hgap
    have hmcap := valley_minimum_cap hM1 (by decide : 0<600000) hgap hval
    have hcap : M ≤ 2^24 := by omega
    exact geometry_cap hC0 hM0 hcap (by decide) hgeom
  by_cases hb : k ≤ 5295368
  · have hgap := near_gap (r:=16785921/10590737) (by decide +kernel) k s 32000000 hk0
      (by rw [show (16785921/10590737:ℚ).den=10590737 by decide +kernel]; omega)
      (by decide) (by decide +kernel)
    rw [habs] at hgap
    have hmcap := valley_minimum_cap hM1 (by decide : 0<32000000) hgap hval
    have hcap : M ≤ 2^30 := by omega
    have h := geometry_cap hC0 hM0 hcap (by decide) hgeom
    have hkr : (95268:ℝ)<k := by exact_mod_cast (Nat.lt_of_not_ge hc)
    norm_num at h
    linarith
  by_cases hd : k ≤ 10^20
  · have hgap := (shape_gap_for_period_le k s hk0 hd).le
    rw [habs] at hgap
    have hmcap := valley_minimum_cap hM1 (by decide : 0<10^21)
      (by exact_mod_cast hgap) hval
    have hcap : M ≤ 2^75 := hmcap.trans (by decide +kernel)
    have h := geometry_cap hC0 hM0 hcap (by decide) hgeom
    have hkr : (5295368:ℝ)<k := by exact_mod_cast (Nat.lt_of_not_ge hb)
    norm_num at h
    linarith
  have hq : k < Logs23.qBr' := hsmall.trans_le (by decide +kernel)
  have hgap := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm k s hk0 hq)
  push_cast at hgap
  rw [habs] at hgap
  have hmcap := valley_minimum_cap hM1 (by decide : 0<10^101)
    (by exact_mod_cast hgap) hval
  have hcap : M ≤ 2^340 := hmcap.trans (by decide +kernel)
  have h := geometry_cap hC0 hM0 hcap (by decide) hgeom
  norm_num at h
  have hkr : (10:ℝ)^20<k := by exact_mod_cast (Nat.lt_of_not_ge hd)
  linarith

private theorem ones_add_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) :
    w.count 1 + w.countP (fun a => decide (2 ≤ a)) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := ih (fun b hb => ha b (List.mem_cons_of_mem a hb))
    have hp := ha a (by simp)
    by_cases he : a = 1
    · subst a
      simp_all
      omega
    · have hh : 2 ≤ a := by omega
      simp_all
      omega


private theorem heavy_constraints (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) {H C : ℕ} (hH : H ≤ 16)
    (hm : w.countP (fun a => decide (2 ≤ a)) ≤ H)
    (hcoef : (∑ j ∈ range H, (1.585:ℝ)^j) + 0.69*H ≤ 0.69*C) :
    ∃ M : ℕ, 1000000 < M ∧ (w.length:ℝ) ≤ C*Real.log M ∧
      0 < (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ∧
      (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 <
        (H:ℝ)/M ∧ w.length < 2^334 := by
  have hv := HeavyExponentDefect.valleyCount_le_heavy w ha
  have hvH : valleyCount w ≤ H := hv.trans hm
  have hsmall : w.length < 2^334 := by
    by_contra! hbig
    have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hbig
    omega
  obtain ⟨i,r,X,hmin,hM,hX,_,_,hone,hdiv,hstep⟩ :=
    actual_minimum_valleys w ha hd hi hne
  let M := phaseHeight w i
  have hfloor : 1000000 < M := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne i
  have hbudget := ValleyAnalytic.sum_ascents_le (valleyCount w) r X hdiv hstep
  rw [hX] at hbudget
  have hslope : ValleyAnalytic.slope ≤ (1.585:ℝ) := by
    unfold ValleyAnalytic.slope
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have hsum : (∑ t ∈ range (valleyCount w), ValleyAnalytic.slope^t) ≤
      ∑ t ∈ range H, (1.585:ℝ)^t :=
    calc
      _ ≤ ∑ t ∈ range (valleyCount w), (1.585:ℝ)^t :=
        sum_le_sum (fun t _ => pow_le_pow_left₀ ValleyAnalytic.slope_pos.le hslope t)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hvH) (by intros; positivity)
  have hMR : (3:ℝ) ≤ M := by exact_mod_cast (by omega : 3 ≤ M)
  have hlog : 1 ≤ Real.log M := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) hMR, Real.log_three_gt_d9]
  have hbud : ValleyAnalytic.budget M ≤ Real.log M :=
    Real.log_le_log (by positivity) (by change ((M:ℝ)+1)/2 ≤ _; linarith)
  have hsum0 : (0:ℝ) ≤ ∑ t ∈ range (valleyCount w), ValleyAnalytic.slope^t :=
    sum_nonneg (fun _ _ => pow_nonneg ValleyAnalytic.slope_pos.le _)
  have hclock := hbudget.trans ((mul_le_mul_of_nonneg_left hbud hsum0).trans
    (mul_le_mul_of_nonneg_right hsum (by linarith)))
  have hparts := ones_add_heavy w ha
  rw [hone] at hparts
  have hkcount : (w.length:ℝ) ≤ (∑ t ∈ range (valleyCount w), (r t:ℝ))+H := by
    exact_mod_cast (by omega : w.length ≤ (∑ t ∈ range (valleyCount w), r t)+H)
  have hsumr : (0:ℝ) ≤ ∑ t ∈ range (valleyCount w), (r t:ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs := mul_le_mul_of_nonneg_right (show (0.69:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hsumr
  have hgeom : (w.length:ℝ) ≤ C*Real.log M := by
    nlinarith only [hs,hclock,hkcount,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (sub_nonneg.mpr hlog),
      mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ Real.log M)]
  have hdft := HeavyExponentDefect.defect_lt_heavy_div_floor w ha hd hi (M:=M) (by omega) hmin
  have hmr : (w.countP (fun a => decide (2 ≤ a)) : ℝ) ≤ H := by exact_mod_cast hm
  have hval := hdft.trans_le (div_le_div_of_nonneg_right hmr (by positivity))
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hpos := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hpos
  exact ⟨M, hfloor, hgeom, sub_pos.mpr hpos, hval, hsmall⟩

private theorem coarse_defect {δ : ℝ} {H M : ℕ} (hH : H ≤ 22) (hM : 1 < M)
    (h : δ < (H:ℝ)/M) : δ ≤ 22/((M:ℝ)-1) := by
  have hM' : (1:ℝ)<M := by exact_mod_cast hM
  have hH' : (H:ℝ)≤22 := by exact_mod_cast hH
  apply h.le.trans
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  nlinarith [mul_nonneg (show 0 ≤ 22-(H:ℝ) by linarith) (show 0 ≤ (M:ℝ)-1 by linarith)]

/-- Every positive integral nontrivial cycle word contains at least sixteen heavy edges. -/
theorem sixteen_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 16 ≤ w.countP (fun a => decide (2 ≤ a)) := by
  by_contra! hm
  obtain ⟨M,hfloor,hgeom,hpos,hdft,hsmall⟩ := heavy_constraints w ha hd hi hne
    (H:=15) (C:=2500) (by decide) (by omega) (by norm_num [sum_range_succ])
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have h := coarse_period_cap w.length w.sum M 2500 (by omega) (by omega) (by decide)
    (by decide) hgeom hpos (coarse_defect (by decide) (by omega) hdft) hsmall
  have hb : w.length < 47468 := by
    norm_num at h
    omega
  have hg := gap_before_47468 w.length w.sum (by omega) hb hpos
  have hMR : (1000000:ℝ)<M := by exact_mod_cast hfloor
  have hh := (lt_div_iff₀ (show (0:ℝ)<M by linarith)).mp (hg.trans_lt hdft)
  norm_num at hh
  linarith

theorem seventeen_le_heavy_of_defect (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1)
    (hfixed : (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤
      (5:ℝ) * w.countP (fun a => decide (2 ≤ a)) / 8000000) :
    17 ≤ w.countP (fun a => decide (2 ≤ a)) := by
  by_contra! hm
  obtain ⟨M,hfloor,hgeom,hpos,hdft,hsmall⟩ := heavy_constraints w ha hd hi hne
    (H:=16) (C:=4000) (by decide) (by omega) (by norm_num [sum_range_succ])
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have h := coarse_period_cap w.length w.sum M 4000 (by omega) (by omega) (by decide)
    (by decide) hgeom hpos (coarse_defect (by decide) (by omega) hdft) hsmall
  have hb : w.length < 79335 := by
    norm_num at h
    omega
  have hg := gap_before_79335 w.length w.sum (by omega) hb hpos
  have hcnt : (w.countP (fun a => decide (2 ≤ a)) : ℝ) < 17 := by exact_mod_cast hm
  linarith only [hg,hfixed,hcnt]

end CollatzConjecture.HeavyCount
