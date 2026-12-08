import Collatz.Community.Ledger.HeavyExponentDefect

namespace CollatzConjecture.HeavyFiniteRungs
open Finset ValleyDiophantine ValleyAnalytic ValleyBlocks BinaryAlphabet

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

theorem gap_before_190537 (k s : ℕ) (hk : 0 < k) (hb : k < 190537)
    (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3) :
    1/(274000:ℝ) ≤ (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have happrox := certified_slope
  rw [show (325919355854421968365 / 205632218873398596256 : ℚ).den =
    205632218873398596256 by decide +kernel, abs_lt] at happrox
  push_cast at happrox
  have hlo : (176251:ℝ)/111202 < OneSidedShapes.slope := by linarith only [happrox.1]
  have hhi : OneSidedShapes.slope < (125743 - 1/189300:ℝ)/79335 := by linarith only [happrox.2]
  unfold OneSidedShapes.slope at hlo hhi
  have hlo' := (lt_div_iff₀ hp).mp hlo
  have hhi' := (div_lt_iff₀ hp).mp hhi
  have hlow : 0 < 111202*Real.log 3 - 176251*Real.log 2 := by linarith only [hlo']
  have hupp : 1/(274000:ℝ) < 125743*Real.log 2 - 79335*Real.log 3 := by
    linarith only [hhi', Real.log_two_gt_d9]
  have ha : 176251*k < 111202*s := by
    by_contra! he
    have hc : (111202:ℝ)*s ≤ 176251*k := by exact_mod_cast he
    nlinarith only [mul_le_mul_of_nonneg_right hc hp.le, hpos,
      mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) hlow]
  have hh : 125743*k ≤ 79335*s := by
    by_contra! hh
    have a := Nat.mul_le_mul_left 79335 (Nat.succ_le_of_lt ha)
    have b := Nat.mul_le_mul_left 111202 (Nat.succ_le_of_lt hh)
    omega
  have ha' : (176251:ℝ)*k + 1 ≤ 111202*s := by exact_mod_cast ha
  have hh' : (125743:ℝ)*k ≤ 79335*s := by exact_mod_cast hh
  nlinarith only [hupp,
    mul_nonneg (show 0 ≤ (111202:ℝ)*s-176251*k-1 by linarith only [ha'])
      (by linarith only [hupp] : 0 ≤ 125743*Real.log 2-79335*Real.log 3),
    mul_nonneg (sub_nonneg.mpr hh') hlow.le]

theorem gap_before_10781274 (k s : ℕ) (hk : 0 < k) (hb : k < 10781274)
    (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3) :
    1/(15600000:ℝ) ≤ (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have happrox := certified_slope
  rw [show (325919355854421968365 / 205632218873398596256 : ℚ).den =
    205632218873398596256 by decide +kernel, abs_lt] at happrox
  push_cast at happrox
  have hlo : (16785921:ℝ)/10590737 < OneSidedShapes.slope := by linarith only [happrox.1]
  have hhi : OneSidedShapes.slope < (301994 - 1/10800000:ℝ)/190537 := by linarith only [happrox.2]
  unfold OneSidedShapes.slope at hlo hhi
  have hlo' := (lt_div_iff₀ hp).mp hlo
  have hhi' := (div_lt_iff₀ hp).mp hhi
  have hlow : 0 < 10590737*Real.log 3 - 16785921*Real.log 2 := by linarith only [hlo']
  have hupp : 1/(15600000:ℝ) < 301994*Real.log 2 - 190537*Real.log 3 := by
    linarith only [hhi', Real.log_two_gt_d9]
  have ha : 16785921*k < 10590737*s := by
    by_contra! he
    have hc : (10590737:ℝ)*s ≤ 16785921*k := by exact_mod_cast he
    nlinarith only [mul_le_mul_of_nonneg_right hc hp.le, hpos,
      mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) hlow]
  have hh : 301994*k ≤ 190537*s := by
    by_contra! hh
    have a := Nat.mul_le_mul_left 190537 (Nat.succ_le_of_lt ha)
    have b := Nat.mul_le_mul_left 10590737 (Nat.succ_le_of_lt hh)
    omega
  have ha' : (16785921:ℝ)*k + 1 ≤ 10590737*s := by exact_mod_cast ha
  have hh' : (301994:ℝ)*k ≤ 190537*s := by exact_mod_cast hh
  nlinarith only [hupp,
    mul_nonneg (show 0 ≤ (10590737:ℝ)*s-16785921*k-1 by linarith only [ha'])
      (by linarith only [hupp] : 0 ≤ 301994*Real.log 2-190537*Real.log 3),
    mul_nonneg (sub_nonneg.mpr hh') hlow.le]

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
    (hne : cycleRoot w ≠ 1) {H G : ℕ} (hH : H ≤ 19)
    (hm : w.countP (fun a => decide (2 ≤ a)) ≤ H)
    (hcoef : (∑ j ∈ range H, (1.585:ℝ)^j) ≤ G) :
    ∃ M : ℕ, 1000000 < M ∧ (w.length:ℝ)*Real.log 2 ≤ (H:ℝ)*Real.log 2 + G*budget M ∧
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
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)< 2))).mpr
    linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have hsum : (∑ t ∈ range (valleyCount w), ValleyAnalytic.slope^t) ≤
      ∑ t ∈ range H, (1.585:ℝ)^t :=
    calc
      _ ≤ ∑ t ∈ range (valleyCount w), (1.585:ℝ)^t :=
        sum_le_sum (fun t _ => pow_le_pow_left₀ ValleyAnalytic.slope_pos.le hslope t)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hvH) (by intros; positivity)
  have hbud : 0 ≤ budget M := by
    have hMR : (3:ℝ) ≤ M := by exact_mod_cast (by omega : 3 ≤ M)
    apply Real.log_nonneg
    change 1 ≤ ((M:ℝ)+1)/2
    linarith
  have hclock := hbudget.trans (mul_le_mul_of_nonneg_right (hsum.trans hcoef) hbud)
  have hparts := ones_add_heavy w ha
  rw [hone] at hparts
  have hkcount : (w.length:ℝ) ≤ (∑ t ∈ range (valleyCount w), (r t:ℝ))+H := by
    exact_mod_cast (by omega : w.length ≤ (∑ t ∈ range (valleyCount w), r t)+H)
  have hgeom : (w.length:ℝ)*Real.log 2 ≤ (H:ℝ)*Real.log 2 + G*budget M := by
    linarith only [hclock,mul_le_mul_of_nonneg_right hkcount OneSidedShapes.log_two_pos.le]
  have hdft := HeavyExponentDefect.defect_lt_heavy_div_floor w ha hd hi (M:=M) (by omega) hmin
  have hmr : (w.countP (fun a => decide (2 ≤ a)) : ℝ) ≤ H := by exact_mod_cast hm
  have hval := hdft.trans_le (div_le_div_of_nonneg_right hmr (by positivity))
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hpos := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hpos
  exact ⟨M, hfloor, hgeom, sub_pos.mpr hpos, hval, hsmall⟩


private theorem dyadic_cap {k H G M b : ℕ} (hcap : M ≤ 2^b)
    (hgeo : (k:ℝ)*Real.log 2 ≤ H*Real.log 2 + G*budget M) : k ≤ H + G*b := by
  have hM : (M:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hcap
  have h1 : (1:ℝ) ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hbud : budget M ≤ (b:ℝ)*Real.log 2 := by
    rw [←Real.log_pow]
    apply Real.log_le_log (by positivity : 0 < ((M:ℝ)+1)/2)
    linarith
  have hG := mul_le_mul_of_nonneg_left hbud (Nat.cast_nonneg (α:=ℝ) G)
  have h : (k:ℝ)*Real.log 2 ≤ ((H:ℝ)+G*b)*Real.log 2 := by linarith only [hgeo,hG]
  exact_mod_cast (le_of_mul_le_mul_right h OneSidedShapes.log_two_pos)

private theorem minimum_cap {δ : ℝ} {M H D : ℕ} (hM : 0< M) (hD : 0< D)
    (hg : 1/(D:ℝ) ≤ δ) (hd : δ < (H:ℝ)/M) : M < H*D := by
  have h := (div_lt_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast hM)).mp (hg.trans_lt hd)
  rw [one_mul] at h
  exact_mod_cast h

private theorem intermediate_cap {k s M H G : ℕ} (hH : H≤ 19) (hG : G≤ 10798)
    (hk : 0< k) (hM : 0< M)
    (hgeom : (k:ℝ)*Real.log 2 ≤ H*Real.log 2+G*budget M)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hdft : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (H:ℝ)/M)
    (hsmall : k < 2^334) : M < H*15600000 := by
  have hq : k < Logs23.qBr' := hsmall.trans_le (by decide +kernel)
  have hgap := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm k s hk hq)
  push_cast at hgap
  rw [abs_of_pos hpos] at hgap
  have hcap := minimum_cap hM (by decide : 0 < 10^101) (by exact_mod_cast hgap) hdft
  have hlim : M ≤ 2^340 := by
    exact hcap.le.trans ((Nat.mul_le_mul_right _ hH).trans (by decide +kernel))
  have hper := dyadic_cap hlim hgeom
  have hlim' : k < 10781274 := by omega
  exact minimum_cap hM (by decide : 0 < 15600000) (gap_before_10781274 k s hk hlim' hpos) hdft

/-- The penultimate one-sided record already bounds every period with at most eighteen heavy edges. -/
theorem length_lt_190537_of_heavy_le_eighteen (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : w.countP (fun a => decide (2 ≤ a)) ≤ 18) :
    w.length < 190537 := by
  obtain ⟨M,hfloor,hgeom,hpos,hdft,hsmall⟩ := heavy_constraints w ha hd hi hne
    (H:=18) (G:=6812) (by decide) hm (by norm_num [sum_range_succ])
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hmcap := intermediate_cap (by decide) (by decide) (by omega : 0< w.length) (by omega)
    hgeom hpos hdft hsmall
  have hN : M+1 ≤ 3*2^27 := by omega
  have hNR : (M:ℝ)+1 ≤ (3:ℝ)*2^27 := by exact_mod_cast hN
  have hb : budget M ≤ Real.log 3+26*Real.log 2 := by
    rw [show (26:ℝ)*Real.log 2 = Real.log ((2:ℝ)^26) by rw [Real.log_pow]; norm_num,
      ←Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
    apply Real.log_le_log (by positivity : 0 < ((M:ℝ)+1)/2)
    linarith only [hNR]
  have h3 : Real.log 3 ≤ (1.585:ℝ)*Real.log 2 := by
    linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]
  have h : (w.length:ℝ)*Real.log 2 < 190537*Real.log 2 := by
    push_cast at hgeom
    linarith only [hgeom,hb,h3,OneSidedShapes.log_two_pos]
  exact_mod_cast lt_of_mul_lt_mul_right h OneSidedShapes.log_two_pos.le

/-- The adjacent convergent bounds the entire search range for nineteen heavy edges as well. -/
theorem length_lt_313200_of_heavy_le_nineteen (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : w.countP (fun a => decide (2 ≤ a)) ≤ 19) :
    w.length < 313200 := by
  obtain ⟨M,hfloor,hgeom,hpos,hdft,hsmall⟩ := heavy_constraints w ha hd hi hne
    (H:=19) (G:=10798) (by decide) hm (by norm_num [sum_range_succ])
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hmcap := intermediate_cap (by decide) (by decide) (by omega : 0< w.length) (by omega)
    hgeom hpos hdft hsmall
  have hN : M ≤ 2^29 := by omega
  have hp := dyadic_cap hN hgeom
  omega

end CollatzConjecture.HeavyFiniteRungs
