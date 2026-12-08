import Collatz.Community.Ledger.EffectivePeriodCounts
import Collatz.Community.Ledger.ValleyWordGeometry
import Collatz.Community.Ledger.CycleCounterexampleReduction
import Collatz.Community.Ledger.MerleTwoLogBound
import Collatz.Community.Ledger.SuccessorFrontier
import Mathlib
import Collatz.Ledger.CycleSuffix
import Collatz.Ledger.CycleRealization
import Collatz.Community.Ledger.PrimitiveCycleStates

/-! An exact, finite logarithm certificate and the resulting one-valley height obstruction. -/

namespace CollatzConjecture.ValleyDiophantine

open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def partialLog (a n : ℕ) : ℚ :=
  ∑ i ∈ range n, (1 / (a : ℚ))^(2*i+1) / (2*i+1)

private def errorLog (a n : ℕ) : ℚ :=
  (1 / (a : ℚ))^(2*n+1) / (1 - (1 / (a : ℚ))^2)

private theorem analytic_log_bounds (a n : ℕ) (ha : 1 < a) :
    ((2 * partialLog a n : ℚ) : ℝ) ≤ Real.log ((1+1/(a:ℝ))/(1-1/(a:ℝ))) ∧
    Real.log ((1+1/(a:ℝ))/(1-1/(a:ℝ))) ≤
      ((2 * (partialLog a n + errorLog a n) : ℚ) : ℝ) := by
  have hac : (1:ℝ) < a := by exact_mod_cast ha
  have hlt : 1/(a:ℝ) < 1 := (div_lt_one (by positivity)).mpr hac
  have hlo := Real.sum_range_le_log_div (by positivity : 0 ≤ 1 / (a:ℝ)) hlt n
  have hhi := Real.log_div_le_sum_range_add (by positivity : 0 ≤ 1 / (a:ℝ)) hlt n
  unfold partialLog errorLog
  push_cast
  constructor <;> linarith

private theorem log2_certificate :
    (6931471805599453094172321214581765680755001343 : ℝ)/10000000000000000000000000000000000000000000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471805599453094172321214581765680755001344 : ℝ)/10000000000000000000000000000000000000000000000 := by
  have h := analytic_log_bounds 3 55 (by decide)
  norm_num only [show (1+1/(3:ℝ))/(1-1/(3:ℝ))=2 by norm_num] at h
  have hL : (6931471805599453094172321214581765680755001343:ℚ)/10000000000000000000000000000000000000000000000 ≤ 2 * partialLog 3 55 := by decide +kernel
  have hU : 2 * (partialLog 3 55 + errorLog 3 55) ≤ (6931471805599453094172321214581765680755001344:ℚ)/10000000000000000000000000000000000000000000000 := by decide +kernel
  have hl := Rat.cast_le (K := ℝ) |>.mpr hL
  have hu := Rat.cast_le (K := ℝ) |>.mpr hU
  push_cast at hl hu h
  exact ⟨hl.trans h.1,h.2.trans hu⟩

private theorem log3_certificate :
    (10986122886681096913952452369225257046474905578 : ℝ)/10000000000000000000000000000000000000000000000 ≤ Real.log 3 ∧
    Real.log 3 ≤ (10986122886681096913952452369225257046474905579 : ℝ)/10000000000000000000000000000000000000000000000 := by
  have h := analytic_log_bounds 2 85 (by decide)
  norm_num only [show (1+1/(2:ℝ))/(1-1/(2:ℝ))=3 by norm_num] at h
  have hL : (10986122886681096913952452369225257046474905578:ℚ)/10000000000000000000000000000000000000000000000 ≤ 2 * partialLog 2 85 := by decide +kernel
  have hU : 2 * (partialLog 2 85 + errorLog 2 85) ≤ (10986122886681096913952452369225257046474905579:ℚ)/10000000000000000000000000000000000000000000000 := by decide +kernel
  have hl := Rat.cast_le (K := ℝ) |>.mpr hL
  have hu := Rat.cast_le (K := ℝ) |>.mpr hU
  push_cast at hl hu h
  exact ⟨hl.trans h.1,h.2.trans hu⟩

/-- A rational approximation whose verified precision separates every odd period
through 10^20 from an exactly integral slope. -/
theorem certified_slope :
    |OneSidedShapes.slope - ((325919355854421968365 / 205632218873398596256 : ℚ) : ℝ)| <
      1 / (((325919355854421968365 / 205632218873398596256 : ℚ).den : ℝ))^2 := by
  have hr : (325919355854421968365 / 205632218873398596256 : ℚ).den = 205632218873398596256 := by decide +kernel
  rw [hr, abs_lt]
  unfold OneSidedShapes.slope
  push_cast
  have h2 := log2_certificate
  have h3 := log3_certificate
  have hp := OneSidedShapes.log_two_pos
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hp).mpr
    linarith only [h2.2,h3.1]
  · apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hp).mpr
    linarith only [h2.1,h3.2]

theorem shape_gap_for_period_le (k s : ℕ) (hk : 0 < k) (hK : k ≤ 10^20) :
    1 / (10:ℝ)^21 < |(s : ℝ)*Real.log 2 - (k : ℝ)*Real.log 3| := by
  let r : ℚ := 325919355854421968365 / 205632218873398596256
  have hr : r.den = 205632218873398596256 := by decide +kernel
  have hs := ConvergentSpacing.abs_log_difference r certified_slope (s:ℤ) k hk
    (by rw [hr]; omega)
  rw [hr] at hs
  push_cast at hs
  apply lt_of_lt_of_le _ hs
  linarith only [Real.log_two_gt_d9]

open BinaryAlphabet

/-- A uniform upper bound on every common phase floor for any positive integral
cycle word in the certified range. No primitive-word or fixed-valley premise
is required. -/
theorem minimum_shape_bound (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hk : w.length ≤ 10^20) (m : ℕ)
    (hm : 0 < m) (hfloor : ∀ i, m ≤ phaseHeight w i) :
    3*m < 10^21*w.length := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hk0 := List.length_pos_iff.mpr hw
  have hδ := shape_gap_for_period_le w.length w.sum hk0 hk
  have hgt : (3:ℝ)^w.length < (2:ℝ)^w.sum := by
    unfold cycleDenominator at hd
    exact_mod_cast (sub_pos.mp hd)
  have hlog := Real.log_lt_log (by positivity : 0 < (3:ℝ)^w.length) hgt
  rw [Real.log_pow,Real.log_pow] at hlog
  rw [abs_of_pos (sub_pos.mpr hlog)] at hδ
  have hupper := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : (∑ i : Fin w.length, (phaseHeight w i : ℝ)⁻¹) ≤ (w.length:ℝ) * (m:ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _i : Fin w.length, (m:ℝ)⁻¹ :=
        sum_le_sum (fun i _ => inv_anti₀ hmR (by exact_mod_cast hfloor i))
      _ = _ := by simp
  have hU : 1 / (10:ℝ)^21 < (w.length:ℝ) / (3*m) := by
    calc
      _ < _ := hδ.trans hupper
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have hprod := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hU
  exact_mod_cast (show (3:ℝ)*m < 10^21*w.length by linarith)

/-- Any valley attaining the global cycle minimum can initiate at most 134
successive odd shortcut growth edges throughout the finite period range. -/
theorem minimum_run_ceiling (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hk : w.length ≤ 10^20) (m r : ℕ)
    (hm : 0 < m) (hfloor : ∀ i, m ≤ phaseHeight w i)
    (hrun : 2^(r+1) ≤ m+1) : r ≤ 133 := by
  have hm' := minimum_shape_bound w hd hi hk m hm hfloor
  by_contra! h
  have hp : 2^135 ≤ (2:ℕ)^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end CollatzConjecture.ValleyDiophantine

/-! Actual-cycle consequence of the classical Simons--de Weger valley-growth
argument and Eric Merle's formal two-log interpolation estimate. -/

namespace CollatzConjecture.ValleyAnalytic

open Finset BinaryAlphabet ValleyBlocks

theorem actual_geometry (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    ∃ i : Fin w.length, (∀ j, phaseHeight w i ≤ phaseHeight w j) ∧ 1 < phaseHeight w i ∧
      (w.length : ℝ) ≤ 12 * slope ^ (valleyCount w) * Real.log (phaseHeight w i) := by
  obtain ⟨i,r,X,hfloor,hM,h0,_,_,hones,hD,hstep⟩ := actual_minimum_valleys w ha hd hi hne
  have hc := CycleCounterexampleReduction.nontrivial_one_density w ha hd hi hne
  refine ⟨i,hfloor,hM,period_le_log_min (by omega) r X h0 hD hstep ?_⟩
  omega

private theorem logCost_mono_nat (k : ℕ) :
    10^12 * (((Nat.log 2 k + 1 : ℕ) : ℝ)^5) ≤ logCost k := by
  have h := Real.natLog_le_logb k 2
  unfold Real.logb at h
  norm_num only [Nat.cast_ofNat] at h
  unfold logCost
  push_cast
  gcongr

/-- One joint logarithmic height restriction on every sufficiently long integral word. -/
theorem actual_height_bound (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hk : 2^334 ≤ w.length)
    {M : ℕ} (hM : 0 < M) (hfloor : ∀ j, M ≤ phaseHeight w j) :
    Real.exp (-logCost w.length) ≤ (w.length : ℝ) / M := by
  have hm := Logs23.two_log_lower_thm w.sum w.length hk
  have hden : (3 : ℝ)^w.length < (2 : ℝ)^w.sum := by exact_mod_cast (sub_pos.mp hd)
  have hp := Real.log_lt_log (by positivity : 0 < (3:ℝ)^w.length) hden
  rw [Real.log_pow, Real.log_pow] at hp
  rw [abs_of_pos (sub_pos.mpr hp)] at hm
  have hd' := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hs : (∑ i : Fin w.length, (phaseHeight w i : ℝ)⁻¹) ≤ (w.length : ℝ) * (M:ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _i : Fin w.length, (M:ℝ)⁻¹ :=
        sum_le_sum (fun i _ => inv_anti₀ hMR (by exact_mod_cast hfloor i))
      _ = _ := by simp
  calc
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (logCost_mono_nat w.length))
    _ ≤ _ := hm
    _ ≤ _ := hd'.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) (by norm_num)

/-- For every loss ε>0, the intrinsic number of valleys of every sufficiently
long nontrivial integral cycle word is at least
(1−ε) log(length)/log(log 3/log 2). All arithmetic estimates are proved. -/
theorem eventual_valley_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ w : List ℕ, w.length = k → (∀ a ∈ w, 0 < a) →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w ≠ 1 →
      (1-ε)*Real.log k ≤ (valleyCount w : ℝ) * Real.log slope := by
  filter_upwards [eventually_many_valleys_fraction hε, Filter.eventually_ge_atTop (2^334)]
    with k hk hk'
  intro w he ha hd hi hne
  subst k
  obtain ⟨i,hfloor,hM,hgeom⟩ := actual_geometry w ha hd hi hne
  exact hk _ _ (by omega) hgeom (actual_height_bound w hd hi hk' (by omega) hfloor)

/-- For each fixed number of valleys, all nontrivial integral word periods are bounded. -/
theorem bounded_valleys_bounded_length (B : ℕ) :
    ∃ K : ℕ, ∀ w : List ℕ, (∀ a ∈ w, 0 < a) →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w ≠ 1 →
      valleyCount w ≤ B → w.length < K := by
  have he := eventual_valley_lower_bound (by norm_num : (0:ℝ) < 1/2)
  have hα : 0 ≤ Real.log slope := Real.log_nonneg (by linarith [three_halves_le_slope])
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (2 * (B:ℝ) * Real.log slope)
  obtain ⟨K,h⟩ := Filter.eventually_atTop.mp (he.and hl)
  refine ⟨K,fun w ha hd hi hn hb => ?_⟩
  by_contra! hbad
  obtain ⟨h1,h2⟩ := h w.length hbad
  have h3 := h1 w rfl ha hd hi hn
  have h4 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb : (valleyCount w : ℝ) ≤ B) hα
  change 2 * (B:ℝ) * Real.log slope < Real.log w.length at h2
  linarith

end CollatzConjecture.ValleyAnalytic

namespace CollatzConjecture.ValleyAnalytic

open BinaryAlphabet ValleyBlocks
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem dyadic_cost_cube (n : ℕ) (hn : 334 ≤ n) :
    (24 * 10^12)^3 * (n+1)^15 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hscale : (32 : ℕ) * (n + 2) ≤ 33 * (n + 1) := by omega
    have hh := Nat.pow_le_pow_left hscale 15
    rw [mul_pow, mul_pow] at hh
    have hmain : (32:ℕ)^15 * (n+2)^15 ≤ 32^15 * (2*(n+1)^15) := by
      calc
        _ ≤ _ := hh
        _ ≤ (32^15*2)*(n+1)^15 :=
          Nat.mul_le_mul_right _ (by decide +kernel : (33:ℕ)^15 ≤ 32^15 * 2)
        _ = _ := by ring
    have hdr := Nat.le_of_mul_le_mul_left hmain (by decide +kernel : 0 < (32:ℕ)^15)
    calc
      _ ≤ (24*10^12)^3*(2*(n+1)^15) := Nat.mul_le_mul_left _ hdr
      _ = 2*((24*10^12)^3*(n+1)^15) := by ring
      _ ≤ 2*2^n := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- A computable restriction preserving the exact dyadic size of the period. -/
theorem dyadic_valley_budget (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (hk : 2^334 ≤ w.length) :
    (w.length : ℝ) ≤ slope^(valleyCount w) *
      ((12 * (1+10^12)) * ((Nat.log 2 w.length : ℝ)+1)^5) := by
  let k := w.length
  let n := Nat.log 2 k
  let m := valleyCount w
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^334) hk
  have hkR : (0:ℝ)<k := by exact_mod_cast hk0
  have hn0 : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨i,hfloor,hM,hgeom⟩ := actual_geometry w ha hd hi hne
  let M := phaseHeight w i
  have hMR : (0:ℝ)<M := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have hδ := Logs23.two_log_lower_thm w.sum k hk
  have hden : (3:ℝ)^k < (2:ℝ)^w.sum := by exact_mod_cast (sub_pos.mp hd)
  have hpos := Real.log_lt_log (by positivity : (0:ℝ)<3^k) hden
  rw [Real.log_pow,Real.log_pow] at hpos
  rw [abs_of_pos (sub_pos.mpr hpos)] at hδ
  have hU := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
  have hs : (∑ j : Fin w.length, (phaseHeight w j : ℝ)⁻¹) ≤ (k : ℝ)*(M:ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _j : Fin w.length, (M:ℝ)⁻¹ :=
        Finset.sum_le_sum (fun j _ => inv_anti₀ hMR (by exact_mod_cast hfloor j))
      _ = _ := by simp [k]
  have hsmall : Real.exp (-(10^12 * ((n:ℝ)+1)^5)) ≤ (k:ℝ)/M := by
    calc
      _ ≤ _ := by simpa [n] using hδ
      _ ≤ _ := hU.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hlog := Real.log_le_log (Real.exp_pos _) hsmall
  rw [Real.log_exp, Real.log_div hkR.ne' hMR.ne'] at hlog
  have hkN : (k:ℝ) ≤ (2:ℝ)^(n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hkL := Real.log_le_log hkR hkN
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hkL
  have hL : Real.log k ≤ (n:ℝ)+1 := hkL.trans <|
    mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hpow1 : (n:ℝ)+1 ≤ ((n:ℝ)+1)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn0 (show 1 ≤ 5 by decide)
  have hC : 12 * Real.log M ≤ (12 * (1+10^12)) * ((n:ℝ)+1)^5 := by linarith
  have hhh := mul_le_mul_of_nonneg_left hC (pow_nonneg slope_pos.le m)
  change (k:ℝ) ≤ 12 * slope^m * Real.log M at hgeom
  change (k:ℝ) ≤ slope^m * ((12 * (1+10^12)) * ((n:ℝ)+1)^5)
  linarith only [hgeom, hhh]

/-- The constants in Merle's two-log bound and the valley-growth estimate
already guarantee a fixed fraction of the asymptotic rate throughout its
entire large-period range. -/
theorem effective_valley_lower_bound (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (hk : 2^334 ≤ w.length) :
    2*Real.log w.length ≤ 3*(valleyCount w : ℝ)*Real.log slope := by
  let k := w.length
  let n := Nat.log 2 k
  let m := valleyCount w
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^334) hk
  have hkR : (0:ℝ)<k := by exact_mod_cast hk0
  have hn : 334 ≤ n := (Nat.le_log_iff_pow_le (by decide) hk0.ne').mpr hk
  have hdisc := (dyadic_cost_cube n hn).trans (Nat.pow_log_le_self 2 hk0.ne')
  let T : ℝ := 24 * 10^12 * ((n:ℝ)+1)^5
  have hT : 0 < T := by dsimp [T]; positivity
  have hcube : T^3 ≤ (k:ℝ) := by
    dsimp [T]
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hdisc
  have hTLog := Real.log_le_log (pow_pos hT 3) hcube
  rw [Real.log_pow] at hTLog
  have hrate : (k:ℝ) ≤ slope^m * T := by
    apply (dyadic_valley_budget w ha hd hi hne hk).trans
    dsimp [k, m, T, n]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num :
      (12:ℝ)*(1+10^12) ≤ 24*10^12) (by positivity)) (pow_nonneg slope_pos.le _)
  have hlast := Real.log_le_log hkR hrate
  rw [Real.log_mul (pow_pos slope_pos m).ne' hT.ne', Real.log_pow] at hlast
  change 2 * Real.log k ≤ 3 * (m:ℝ) * Real.log slope
  push_cast at hTLog
  linarith only [hlast,hTLog]

private theorem dyadic_ratio (n : ℕ) (hn : 334 ≤ n) :
    2^334 * (n+1)^5 ≤ 335^5 * 2^n := by
  induction n, hn using Nat.le_induction with
  | base => simp [Nat.mul_comm]
  | succ n hn ih =>
    have hs : (32 : ℕ)*(n+2) ≤ 33*(n+1) := by omega
    have h5 := Nat.pow_le_pow_left hs 5
    rw [mul_pow,mul_pow] at h5
    have hh : 32^5*(n+2)^5 ≤ 32^5*(2*(n+1)^5) := by
      calc
        _ ≤ _ := h5
        _ ≤ (32^5*2)*(n+1)^5 :=
          Nat.mul_le_mul_right _ (by decide : (33:ℕ)^5 ≤ 32^5 * 2)
        _ = _ := by ring
    have h6 := Nat.le_of_mul_le_mul_left hh (by decide : 0 < (32:ℕ)^5)
    calc
      _ ≤ 2^334 * (2*(n+1)^5) := Nat.mul_le_mul_left _ h6
      _ = 2 * (2^334*(n+1)^5) := by ring
      _ ≤ 2 * (335^5*2^n) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem valley_count_ge_375 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (hk : 2^334 ≤ w.length) : 375 ≤ valleyCount w := by
  by_contra! hbad
  let n := Nat.log 2 w.length
  have hk0 : 0 < w.length := lt_of_lt_of_le (by decide +kernel : 0 < (2:ℕ)^334) hk
  have hn : 334 ≤ n := (Nat.le_log_iff_pow_le (by decide) hk0.ne').mpr hk
  have hA : slope ≤ 317/200 := by
    have h0 : (3:ℝ)^200 ≤ 2^317 := by norm_num1
    have h1 := Real.log_le_log (by positivity) h0
    rw [Real.log_pow,Real.log_pow] at h1
    unfold slope
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    push_cast at h1
    linarith
  have hav : slope^(valleyCount w) ≤ (317/200:ℝ)^374 :=
    (pow_le_pow_left₀ slope_pos.le hA _).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 317/200) (show valleyCount w ≤ 374 by omega))
  have hcert : (317/200:ℝ)^374 * (12*(1+10^12)*335^5) < 2^334 := by
    norm_num1
  have hratNat := (dyadic_ratio n hn).trans
    (Nat.mul_le_mul_left (335^5) (Nat.pow_log_le_self 2 hk0.ne'))
  have hrat : (2:ℝ)^334 * ((n:ℝ)+1)^5 ≤ 335^5 * (w.length : ℝ) := by
    exact_mod_cast hratNat
  have hcost := dyadic_valley_budget w ha hd hi hne hk
  change (w.length:ℝ) ≤ slope^(valleyCount w) * (12*(1+10^12)*((n:ℝ)+1)^5) at hcost
  have ha' := mul_le_mul_of_nonneg_right hav
    (show (0:ℝ) ≤ 12*(1+10^12)*((n:ℝ)+1)^5 by positivity)
  have hk' := mul_le_mul_of_nonneg_left (hcost.trans ha') (by positivity : (0:ℝ) ≤ 335^5)
  have hc' := mul_lt_mul_of_pos_right hcert (by positivity : (0:ℝ) < ((n:ℝ)+1)^5)
  linarith only [hk',hc',hrat]

end CollatzConjecture.ValleyAnalytic

/-! Explicit numerical obstructions to eight or fewer odd-map valleys, using
the valley-growth geometry and the finite and large-period logarithmic estimates. -/

namespace CollatzConjecture.FewValleyNumeric

open ValleyDiophantine ValleyAnalytic

set_option exponentiation.threshold 600
set_option maxRecDepth 16000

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

/-- A one-sided certificate from the lower approximant 1054/665. -/
private theorem small_gap_one (k s : ℕ) (hk : 0 < k) (hb : k ≤ 7800)
    (hδ : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    1/(2000:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have he0 : 0 < 665*Real.log 3-1054*Real.log 2 := by
    linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have he1 : 665*Real.log 3-1054*Real.log 2 ≤ 45/(10:ℝ)^6 := by
    linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]
  have he : 1054*k < 665*s := by
    by_contra! hh
    have hc : (665:ℝ)*s ≤ 1054*k := by exact_mod_cast hh
    nlinarith only [hδ, mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) he0,
      mul_le_mul_of_nonneg_right hc OneSidedShapes.log_two_pos.le]
  have he' : (1054:ℝ)*k + 1 ≤ 665*s := by exact_mod_cast he
  have hkr : (k:ℝ) ≤ 7800 := by exact_mod_cast hb
  nlinarith only [mul_le_mul_of_nonneg_right he' OneSidedShapes.log_two_pos.le,
    mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (α:=ℝ) k), hkr, Real.log_two_gt_d9]

private theorem small_gap_two (k s : ℕ) (hk : 0 < k) (hb : k ≤ 25000) :
    1/(300000:ℝ) ≤ |(s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3| := by
  apply near_gap (r:=125743/79335) (by decide +kernel) k s 300000 hk _ (by decide) (by decide +kernel)
  rw [show (125743/79335:ℚ).den=79335 by decide +kernel]; omega

private theorem bounded_regime {k M K b D : ℕ} (hM : 0<M) (hK : k≤K)
    (hD : 0<D) (h1 : 1/(D:ℝ) < (k:ℝ)/(3*M))
    (hproduct : D*K ≤ 3*2^b)
    (hgeo : (k:ℝ) ≤ 231*Real.log M) :
    (k:ℝ) < 231 * (b:ℝ) * 0.694 ∨ b=0 := by
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  have hc := (div_lt_div_iff₀ (by exact_mod_cast hD) (by positivity)).mp h1
  have hc' : 3*M < D*k := by exact_mod_cast (show (3:ℝ)*M < D*k by linarith)
  have hMcap : M ≤ 2^b := by
    have H := (Nat.mul_le_mul_left D hK).trans hproduct
    omega
  have hl := Real.log_le_log hMR (show (M:ℝ)≤2^b by exact_mod_cast hMcap)
  rw [Real.log_pow] at hl
  by_cases hb : b=0
  · exact Or.inr hb
  · left
    have h2 : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
    have h3 := mul_lt_mul_of_pos_left h2 (by exact_mod_cast (Nat.pos_of_ne_zero hb) : 0<(b:ℝ))
    linarith

/-- The polynomial cost of two-log interpolation is already below one
two-hundredth of k throughout the full large-denominator range. -/
private theorem exponential_dominates {n : ℕ} (hn : 334 ≤ n) :
    10^15 * (n+1)^5 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h : (10:ℕ)*(n+2) ≤ 11*(n+1) := by omega
    have hp := Nat.pow_le_pow_left h 5
    have hgrow : (n+2)^5 ≤ 2*(n+1)^5 := by
      rw [mul_pow,mul_pow] at hp
      norm_num only [Nat.reducePow] at hp
      omega
    rw [pow_succ]
    change 10^15*(n+2)^5 < _
    omega

private theorem large_regime {k M : ℕ} (hk : 2^334 ≤ k) (hM : 0<M)
    (hgeo : (k:ℝ) ≤ 231*Real.log M)
    (hcost : Real.exp (-(10^12*((Nat.log 2 k+1:ℕ):ℝ)^5)) ≤ (k:ℝ)/(3*M)) : False := by
  let n := Nat.log 2 k
  have hk0 : 0<k := by omega
  have hkR : (0:ℝ)<k := by exact_mod_cast hk0
  have hmR : (0:ℝ)<M := by exact_mod_cast hM
  have hn : 334 ≤ n := (Nat.le_log_iff_pow_le (by decide) hk0.ne').mpr hk
  have h1 := Real.log_le_log (Real.exp_pos _) hcost
  rw [Real.log_exp, Real.log_div hkR.ne' (by positivity), Real.log_mul (by norm_num) hmR.ne'] at h1
  change -(10^12*((n+1:ℕ):ℝ)^5) ≤ _ at h1
  have hkcap : (k:ℝ) ≤ 2^(n+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le
  have hl := Real.log_le_log hkR hkcap
  rw [Real.log_pow] at hl
  have hkl : Real.log k ≤ ((n+1:ℕ):ℝ) := hl.trans (by
    simpa using mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (Nat.cast_nonneg (α:=ℝ) (n+1)))
  have hpow : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤n+1)
  have hn5 : ((n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ)^5 := by
    simpa using (pow_le_pow_right₀ hpow (by decide : 1 ≤ 5))
  have hD : (10:ℝ)^15*((n+1:ℕ):ℝ)^5 < (k:ℝ) := by
    exact_mod_cast ((exponential_dominates hn).trans_le (Nat.pow_log_le_self 2 hk0.ne'))
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  nlinarith only [hD, hkl, hgeo, h1, hn5,h3, pow_nonneg (zero_le_one.trans hpow) 5]

/-- The disjoint period ranges contradict the displayed height geometry. -/
theorem impossible_log_floor (k s M : ℕ) (hk0 : 3631 ≤ k) (hM : 0 < M)
    (hgeom : (k:ℝ) ≤ 231*Real.log M) (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3)
    (hs : |(s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3| < (k:ℝ)/(3*M)) : False := by
  have hkp : 0 < k := by omega
  by_cases ha : k ≤ 7800
  · have hh := (small_gap_one k s hkp ha hpos).trans_lt (by simpa only [abs_of_pos hpos] using hs : _ < (k:ℝ)/(3*M))
    by_cases ha' : k ≤ 4600
    · have H := bounded_regime (b:=22) hM ha' (by decide : 0<2000) hh (by decide) hgeom
      norm_num at H
      have hk : (3631:ℝ) ≤ k := by exact_mod_cast hk0
      linarith
    · have H := bounded_regime (b:=23) hM ha (by decide : 0<2000) hh (by decide) hgeom
      norm_num at H
      have hk : (4600:ℝ) < k := by exact_mod_cast (Nat.lt_of_not_ge ha')
      linarith
  by_cases hb : k ≤ 25000
  · have hh := (small_gap_two k s hkp hb).trans_lt hs
    have H := bounded_regime (b:=32) hM hb (by decide : 0<300000) hh (by decide) hgeom
    norm_num at H
    have hk : (7800:ℝ) < k := by exact_mod_cast (Nat.lt_of_not_ge ha)
    linarith
  by_cases hc : k ≤ 10^20
  · have hh := (shape_gap_for_period_le k s hkp hc).trans hs
    have H := bounded_regime (b:=137) hM hc (by decide : 0<10^21) (by exact_mod_cast hh)
      (by decide +kernel) hgeom
    norm_num at H
    have hk : (25000:ℝ) < k := by exact_mod_cast (Nat.lt_of_not_ge hb)
    linarith
  by_cases hd : k < 2^334
  · have hq : k < Logs23.qBr' := hd.trans_le (by decide +kernel)
    have hh := (Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm k s hkp hq))
    push_cast at hh
    have H := bounded_regime (b:=675) hM hd.le (by decide : 0<10^101)
      (by exact_mod_cast hh.trans_lt hs) (by decide +kernel) hgeom
    norm_num at H
    have hk : (10:ℝ)^20 < k := by exact_mod_cast (Nat.lt_of_not_ge hc)
    linarith
  exact large_regime (Nat.le_of_not_gt hd) hM hgeom
    ((Logs23.two_log_lower_thm s k (Nat.le_of_not_gt hd)).trans hs.le)

open Finset BinaryAlphabet ValleyBlocks

/-- The certified height budget from a chain of at most eight valleys. -/
private theorem eight_valleys_height {k M m : ℕ} (hm : m ≤ 8) (hM : 0 < M)
    (r X : ℕ → ℕ) (hX : X 0 = M)
    (hdiv : ∀ i < m, 2^(r i+1) ≤ X i+1)
    (hstep : ∀ i < m, (X (i+1):ℝ)+1 ≤ (3/2:ℝ)^r i*((X i:ℝ)+1))
    (hones : 1231*k ≤ 2966 * ∑ i ∈ range m, r i) :
    (k:ℝ) ≤ 231*Real.log M := by
  have hu := sum_ascents_le m r X hdiv hstep
  rw [hX] at hu
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : budget M ≤ Real.log M := Real.log_le_log (by positivity) (by
    change ((M:ℝ)+1)/2 ≤ _; linarith)
  have hα : ValleyAnalytic.slope ≤ (1.585:ℝ) := by
    unfold ValleyAnalytic.slope
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have hsum : ∑ i ∈ range m, ValleyAnalytic.slope^i ≤
      ∑ i ∈ range 8, (1.585:ℝ)^i := by
    calc
      _ ≤ ∑ i ∈ range m, (1.585:ℝ)^i :=
        sum_le_sum (fun i _ => pow_le_pow_left₀ slope_pos.le hα i)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm) (by intros; positivity)
  have hn := hu.trans (mul_le_mul_of_nonneg_left hlog
    (sum_nonneg (fun i _ => pow_nonneg slope_pos.le i)))
  have hn' := hn.trans (mul_le_mul_of_nonneg_right hsum (Real.log_nonneg hMR))
  norm_num [sum_range_succ] at hn'
  have hC : (1231:ℝ)*k ≤ 2966 * ∑ i ∈ range m, (r i : ℝ) := by exact_mod_cast hones
  have hr : (0:ℝ) ≤ ∑ i ∈ range m, (r i:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left (show (0.693:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hr
  linarith only [hC,hn',hh,Real.log_nonneg hMR]

/-- Every actual positive integral nontrivial cycle word has at least nine
odd-map valleys, with all logarithmic lower bounds supplied by checked proofs. -/
theorem nine_le_valleys (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    9 ≤ valleyCount w := by
  obtain ⟨i,r,X,hfloor,hM,h0,_,_,hones,hdiv,hstep⟩ :=
    actual_minimum_valleys w ha hd hi hne
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hc := SuccessorPacking.nontrivial_one_density w ha hd hi hne
  rw [hones] at hc
  by_contra! hval
  have hgeom := eight_valleys_height (by omega : valleyCount w ≤ 8) (by omega : 0 < phaseHeight w i)
    r X h0 hdiv hstep hc.le
  have hgt : (3:ℝ)^w.length < (2:ℝ)^w.sum := by exact_mod_cast (sub_pos.mp hd)
  have hlog := Real.log_lt_log (by positivity : 0 < (3:ℝ)^w.length) hgt
  rw [Real.log_pow,Real.log_pow] at hlog
  apply impossible_log_floor w.length w.sum (phaseHeight w i) hk (by omega) hgeom (sub_pos.mpr hlog)
  rw [abs_of_pos (sub_pos.mpr hlog)]
  have hM' : (0:ℝ) < phaseHeight w i := by exact_mod_cast (by omega : 0 < phaseHeight w i)
  calc
    _ < _ := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
    _ ≤ (1/3:ℝ) * ∑ _j : Fin w.length, (phaseHeight w i : ℝ)⁻¹ := by
      gcongr with j
      exact_mod_cast hfloor j
    _ = _ := by simp; ring

/-- Pointwise cycle exclusion for the complete class with at most eight valleys. -/
theorem root_one_of_at_most_eight_valleys (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : valleyCount w ≤ 8) : cycleRoot w = 1 := by
  by_contra hn
  have h := nine_le_valleys w ha hd hi hn
  omega

end CollatzConjecture.FewValleyNumeric

namespace CollatzConjecture.ThreeGapObstruction

open BinaryAlphabet Finset

/-- The fixed small fraction of the period needed by the three-gap obstruction
already holds at every possible nontrivial period. -/
theorem actual_floor (w : List ℕ) (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w ≠ 1) {M : ℕ} (hM : 0<M)
    (hfloor : ∀ i, M ≤ phaseHeight w i) :
    200*Real.log ((M:ℝ)+1) ≤ (w.length:ℝ)*Real.log 3 := by
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hpow : (3:ℝ)^w.length < (2:ℝ)^w.sum := by exact_mod_cast sub_pos.mp hd
  have hlog := Real.log_lt_log (by positivity : (0:ℝ)<3^w.length) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hbudget : |(w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3| <
      (w.length:ℝ)/(3*M) := by
    rw [abs_of_pos (sub_pos.mpr hlog)]
    have hp : (0:ℝ) < M := by exact_mod_cast hM
    calc
      _ < _ := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
      _ ≤ (1/3:ℝ) * ∑ _j : Fin w.length, (M:ℝ)⁻¹ := by
        gcongr with j
        exact_mod_cast hfloor j
      _ = _ := by simp; ring
  have h231 : 231*Real.log M < (w.length:ℝ) :=
    lt_of_not_ge (fun h => FewValleyNumeric.impossible_log_floor
      w.length w.sum M hk hM h (sub_pos.mpr hlog) hbudget)
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hm := Real.log_le_log (by positivity : 0 < (M:ℝ)+1) (show (M:ℝ)+1 ≤ 2*M by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hm
  have hh : (3631:ℝ) ≤ w.length := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ Real.log 3 by linarith [Real.log_three_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) w.length)
  linarith [Real.log_two_lt_d9]

end CollatzConjecture.ThreeGapObstruction

namespace CollatzConjecture.TwoMismatchArc

open Finset

/-- Positions where two rotations of the same full word disagree. -/
def mismatches {α : Type*} [DecidableEq α] (w : List α) (i j : ℕ) : Finset ℕ :=
  (range w.length).filter (fun r => (w.rotate i)[r]? ≠ (w.rotate j)[r]?)

/-- Cutting after one of two marked sites gives an unmarked initial segment
whose complement has at most half the circumference plus one position. -/
private theorem empty_prefix {k a b : ℕ} (hab : a < b) (hb : b < k) :
    ∃ c L : ℕ, L ≤ k ∧ 2 * (k - L) ≤ k + 2 ∧
      ∀ t < L, (t+c)%k ≠ a ∧ (t+c)%k ≠ b := by
  by_cases h : k ≤ 2 * (b-a)
  · refine ⟨a+1, b-a-1, by omega, by omega, ?_⟩
    intro t ht
    rw [Nat.mod_eq_of_lt (by omega : t + (a+1) < k)]
    omega
  · refine ⟨b+1, k-b-1+a, by omega, by omega, ?_⟩
    intro t ht
    by_cases he : t+(b+1) < k
    · rw [Nat.mod_eq_of_lt he]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ t+(b+1)),
        Nat.mod_eq_of_lt (by omega : t+(b+1)-k < k)]
      omega

private theorem recut {α : Type*} (A B : List α) {k : ℕ}
    (hA : A.length = k) (hB : B.length = k) (hne : A ≠ B)
    {a b : ℕ} (hab : a < b) (hb : b < k)
    (heq : ∀ r < k, r ≠ a → r ≠ b → A[r]? = B[r]?) :
    ∃ c : ℕ, ∃ p u v : List α, A.rotate c = p ++ u ∧ B.rotate c = p ++ v ∧
      u ≠ v ∧ 2*u.length ≤ k+2 := by
  obtain ⟨c,L,hL,hshort,hsafe⟩ := empty_prefix hab hb
  have hlenA : (A.rotate c).length = k := (List.length_rotate _ _).trans hA
  have hlenB : (B.rotate c).length = k := (List.length_rotate _ _).trans hB
  have hp : (A.rotate c).take L = (B.rotate c).take L := by
    apply List.ext_getElem?'
    intro t ht
    have htL : t < L := by simpa [List.length_take, hlenA, hlenB, Nat.min_eq_left hL] using ht
    have hta : t < A.length := hA ▸ htL.trans_le hL
    have htb : t < B.length := hB ▸ htL.trans_le hL
    have htc := hsafe t htL
    simpa only [List.getElem?_take, ite_eq_left htL, List.getElem?_rotate hta,
      List.getElem?_rotate htb, hA, hB] using
        (heq ((t+c)%k) (Nat.mod_lt _ (by omega)) htc.1 htc.2)
  let p := (A.rotate c).take L
  let u := (A.rotate c).drop L
  let v := (B.rotate c).drop L
  have ha : A.rotate c = p ++ u := (List.take_append_drop _ _).symm
  have hbr : B.rotate c = p ++ v := by
    dsimp [p,v]
    rw [hp, List.take_append_drop]
  refine ⟨c, p, u, v, ha, hbr, ?_, ?_⟩
  · intro huv
    exact hne (List.rotate_eq_rotate.mp (ha.trans (huv ▸ hbr.symm)))
  · simpa [u, List.length_drop, hlenA] using hshort

/-- Two differing positions in distinct rotations always yield the required
short suffix after rotating both words through the same number of steps. -/
theorem exists_short_suffix {α : Type*} [DecidableEq α] (w : List α) (i j : ℕ)
    (hm : (mismatches w i j).card = 2) :
    ∃ c : ℕ, ∃ p u v : List α, w.rotate (i+c) = p ++ u ∧
      w.rotate (j+c) = p ++ v ∧ u ≠ v ∧ 2*u.length ≤ w.length+2 := by
  obtain ⟨a,b,hab,hset⟩ := card_eq_two.mp hm
  have hmem (n : ℕ) : n ∈ mismatches w i j ↔ n = a ∨ n = b := by simp [hset]
  have ha := (mem_filter.mp ((hmem a).mpr (Or.inl rfl)))
  have hb := (mem_filter.mp ((hmem b).mpr (Or.inr rfl)))
  have hne : w.rotate i ≠ w.rotate j := by intro h; exact ha.2 (by rw [h])
  have hboth (r : ℕ) (hr : r < w.length) (hra : r ≠ a) (hrb : r ≠ b) :
      (w.rotate i)[r]? = (w.rotate j)[r]? := by
    by_contra hh
    exact ((hmem r).mp (mem_filter.mpr ⟨mem_range.mpr hr,hh⟩)).elim hra hrb
  rcases lt_or_gt_of_ne hab with h | h
  · simpa [List.rotate_rotate] using recut (w.rotate i) (w.rotate j) (List.length_rotate _ _) (List.length_rotate _ _) hne h (mem_range.mp hb.1) hboth
  · simpa [List.rotate_rotate] using recut (w.rotate i) (w.rotate j) (List.length_rotate _ _) (List.length_rotate _ _) hne h (mem_range.mp ha.1) (fun r hr h₁ h₂ => hboth r hr h₂ h₁)

end CollatzConjecture.TwoMismatchArc

namespace CollatzConjecture.MerleArc

set_option exponentiation.threshold 400

/-- Dyadic loss for the relative gap of the powers, using a fixed convergent
below the transition and Merle's explicit two-logarithm estimate above it. -/
def loss (k : ℕ) : ℕ :=
  if k < 2^334 then 336 else 2*10^12*(Nat.log 2 k+1)^5

private theorem poly_le_exp (t : ℕ) : 100*10^12*(335+t)^5 ≤ 2^(334+t) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have hd : (335+t+1)^5 ≤ 2*(335+t)^5 := by ring_nf; omega
    calc
      100*10^12*(335+(t+1))^5 = 100*10^12*(335+t+1)^5 := by rw [Nat.add_assoc]
      _ ≤ 100*10^12*(2*(335+t)^5) := Nat.mul_le_mul_left _ hd
      _ = 100*10^12*(335+t)^5*2 := by ring
      _ ≤ 2^(334+t)*2 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [←pow_succ, Nat.add_assoc]

theorem scaled_loss_le {k : ℕ} (hk : 3631 ≤ k) : 1000*(loss k+1) ≤ 93*k := by
  unfold loss
  split_ifs with h
  · omega
  · have hl : 334 ≤ Nat.log 2 k :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by omega)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hl
    have hp := poly_le_exp t
    have hp' := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
    rw [ht] at hp' ⊢
    have hh : 50*(2*10^12*(334+t+1)^5) ≤ k := by
      convert hp.trans hp' using 1; ring
    omega

theorem inverse_dyadic_le_gap (s k : ℕ) (hk : 0 < k) :
    (1:ℝ) / 2^(loss k) ≤ |(s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3| := by
  unfold loss
  split_ifs with h
  · have hq : 2^334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
    have hb := Logs23.bridge_gap_thm k (s : ℤ) hk (h.trans_le hq)
    push_cast at hb
    calc
      (1:ℝ)/2^336 ≤ 1/10^101 := by norm_num
      _ ≤ _ := Logs23.bridge_value_thm.trans hb
  · let n := Nat.log 2 k+1
    have hcost : (10:ℝ)^12*(n:ℝ)^5 ≤ ((2 * 10^12 * n^5 : ℕ) : ℝ)*Real.log 2 := by
      push_cast
      have hlog : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)^5 by positivity) (sub_nonneg.mpr hlog)]
    calc
      (1:ℝ)/2^(2*10^12*n^5) = Real.exp (-(((2*10^12*n^5 : ℕ):ℝ)*Real.log 2)) := by
        rw [←Real.log_pow, Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ ≤ Real.exp (-((10:ℝ)^12*(n:ℝ)^5)) := Real.exp_le_exp.mpr (neg_le_neg hcost)
      _ ≤ _ := Logs23.two_log_lower_thm s k (le_of_not_gt h)

/-- Relative denominator estimate for every word of positive denominator. -/
theorem denominator_bound (w : List ℕ) (hw : 0 < w.length)
    (hd : 0 < cycleDenominator w) :
    (2:ℕ)^w.sum ≤ (2^(loss w.length)+1)*cycleDenominatorNat w := by
  have he := cycleDenominatorNat_add w hd
  have hr : (3:ℝ)^w.length < (2:ℝ)^w.sum := by
    exact_mod_cast (show (3:ℕ)^w.length < (2:ℕ)^w.sum by exact_mod_cast sub_pos.mp hd)
  have h₃ : 0 < (3:ℝ)^w.length := by positivity
  have hd' : (0:ℝ) < 2^(loss w.length) := by positivity
  have hex : Real.log ((2:ℝ)^w.sum/3^w.length) =
      (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have habs := inverse_dyadic_le_gap w.sum w.length hw
  rw [←hex, abs_of_pos (Real.log_pos ((one_lt_div h₃).2 hr))] at habs
  have hu := habs.trans (Real.log_le_sub_one_of_pos (by positivity))
  have haux : (1:ℝ)/2^(loss w.length) ≤ (2^w.sum-3^w.length)/3^w.length := by
    convert hu using 1; field_simp
  have hmul := (div_le_div_iff₀ hd' h₃).mp haux
  have hre : (cycleDenominatorNat w : ℝ) + 3^w.length = 2^w.sum := by exact_mod_cast he
  have hpow : (3:ℕ)^w.length ≤ 2^(loss w.length)*cycleDenominatorNat w := by
    have hh : (3:ℝ)^w.length ≤ 2^(loss w.length)*(cycleDenominatorNat w:ℝ) := by
      rw [←hre] at hmul
      linarith
    exact_mod_cast hh
  rw [←he, Nat.add_mul, Nat.one_mul]
  omega

/-- For any distinct rotations sharing a prefix, the complementary arc must
pay for the positive gap of powers. The bound is uniform in the exponent sum. -/
theorem suffix_power_bound {w p u v : List ℕ} {i j : ℕ}
    (hw : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (huv : u ≠ v) (hl : w.rotate i = p++u) (hr : w.rotate j = p++v) :
    (2:ℕ)^w.length < (2^(loss w.length)+1)*3^u.length := by
  have hk : 0 < w.length := by
    by_contra! hn
    obtain rfl := List.length_eq_zero_iff.mp (by omega : w.length = 0)
    norm_num [cycleDenominator] at hd
  exact pow_length_lt_mul_pow_suffix_of_denominator_bound hw huv hd hi hl hr
    (denominator_bound w hk hd)

/-- A purely integral linear form of the suffix bound, using 3^41 < 2^65. -/
theorem suffix_length_bound {w p u v : List ℕ} {i j : ℕ}
    (hw : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (huv : u ≠ v) (hl : w.rotate i = p++u) (hr : w.rotate j = p++v) :
    41*w.length < 41*(loss w.length+1)+65*u.length := by
  have h0 := suffix_power_bound hw hd hi huv hl hr
  have hg : (2:ℕ)^(loss w.length)+1 ≤ 2^(loss w.length+1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := loss w.length); omega
  have h := h0.trans_le (Nat.mul_le_mul_right (3^u.length) hg)
  have ht := (Nat.pow_lt_pow_left h (by decide : 41 ≠ 0))
  have hu : ((2:ℕ)^(loss w.length+1)*3^u.length)^41 ≤ 2^(41*(loss w.length+1)+65*u.length) := by
    calc
      _ = 2^(41*(loss w.length+1))*(3^41)^u.length := by
        rw [mul_pow, ←pow_mul, ←pow_mul, ←pow_mul]; ring_nf
      _ ≤ 2^(41*(loss w.length+1))*(2^65)^u.length :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^41 ≤ 2^65) _)
      _ = _ := by rw [←pow_mul, pow_add]
  have hh := ht.trans_le hu
  rw [←pow_mul, Nat.mul_comm w.length] at hh
  by_contra! hfalse
  exact (not_le_of_gt hh) (Nat.pow_le_pow_right (by decide) hfalse)

end CollatzConjecture.MerleArc

namespace CollatzConjecture.MerleArc

private theorem odd_start_of_ending_one {w : List ℕ} {x : ℕ}
    (h : AffineWord w x 1) (hw : ∀ a ∈ w, 0 < a) : x%2=1 := by
  cases h with
  | nil => decide
  | @cons a w x y _ hs _ =>
    have ha := hw a (by simp)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have he : 2*(2^b*y) = 3*x+1 := by simpa only [pow_succ] using (by
      simpa only [pow_succ, Nat.mul_comm (2^b) 2, Nat.mul_assoc] using hs : 2*(2^b*y) = 3*x+1)
    omega

private theorem replicate_of_affine_one {w : List ℕ}
    (h : AffineWord w 1 1) (hw : ∀ a ∈ w, 0<a) : w = List.replicate w.length 2 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases h with
    | @cons _ _ _ y _ hs ht =>
      have hw' : ∀ b ∈ w, 0<b := fun b hb => hw b (List.mem_cons_of_mem _ hb)
      have hy := odd_start_of_ending_one ht hw'
      have hd : y ∣ 4 := ⟨2^a, by simpa [Nat.mul_comm] using hs.symm⟩
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
      have he : y=1 := by
        rcases (by omega : y=1 ∨ y=3) with h' | h'
        · exact h'
        · norm_num [h'] at hd
      subst y
      have ha : a=2 := (Nat.pow_right_inj (by decide : 1<2)).mp (by simpa using hs)
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg₂ List.cons ha (ih ht hw')

/-- All positive integral words rooted at one are the repeated trivial word. -/
theorem replicate_of_root_one {w : List ℕ} (hw : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (hroot : cycleRoot w=1) :
    w = List.replicate w.length 2 := by
  have he := (cycleRoot_eq_cycleValue hd hi).symm.trans hroot
  have hv : cycleValue w=1 := by exact_mod_cast he
  have ha := affineWord_of_integral_root hd hi
  rw [hv] at ha
  exact replicate_of_affine_one ha hw

/-- Distinct rotations of a positive integral word agree on strictly less than
three sevenths of the cyclic word in a contiguous block. -/
theorem common_prefix_lt_three_sevenths {w p u v : List ℕ} {i j : ℕ}
    (hw : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (huv : u ≠ v) (hl : w.rotate i = p++u) (hr : w.rotate j = p++v) :
    7*p.length < 3*w.length := by
  have hn : cycleRoot w ≠ 1 := by
    intro hroot
    have he := replicate_of_root_one hw hd hi hroot
    have hrot : w.rotate i = w.rotate j := by
      conv_lhs => rw [he, List.rotate_replicate]
      conv_rhs => rw [he, List.rotate_replicate]
    rw [hl,hr] at hrot
    exact huv (List.append_cancel_left hrot)
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w hw hd hi hn
  have hs := scaled_loss_le hk
  have ha := suffix_length_bound hw hd hi huv hl hr
  have he := congrArg List.length hl
  simp only [List.length_rotate, List.length_append] at he
  omega

/-- Once three sevenths of their exponents agree consecutively, two rotations
of an integral word are equal in every position. -/
theorem rotate_eq_of_take_eq {w : List ℕ} (i j t : ℕ)
    (hw : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (ht : 3*w.length ≤ 7*t)
    (hm : (w.rotate i).take t = (w.rotate j).take t) : w.rotate i = w.rotate j := by
  let p := (w.rotate i).take t
  let u := (w.rotate i).drop t
  let v := (w.rotate j).drop t
  have hl : w.rotate i = p ++ u := (List.take_append_drop t _).symm
  have hr : w.rotate j = p ++ v := by
    dsimp [p,v]; rw [hm,List.take_append_drop]
  by_contra hne
  have huv : u ≠ v := by intro he; exact hne (hl.trans (he ▸ hr.symm))
  have hc := common_prefix_lt_three_sevenths hw hd hi huv hl hr
  simp only [p,List.length_take,List.length_rotate] at hc
  omega

/-- No pair of rotations of any positive integral cycle word has Hamming distance two. -/
theorem mismatch_count_ne_two {w : List ℕ} (i j : ℕ)
    (hw : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : (TwoMismatchArc.mismatches w i j).card ≠ 2 := by
  intro hm
  obtain ⟨c,p,u,v,hl,hr,huv,hs⟩ := TwoMismatchArc.exists_short_suffix w i j hm
  have ha := common_prefix_lt_three_sevenths hw hd hi huv hl hr
  have hk : 3631 ≤ w.length := by
    apply SuccessorPacking.nontrivial_length_ge_3631 w hw hd hi
    intro hn
    have he := replicate_of_root_one hw hd hi hn
    have hrot : w.rotate (i+c)=w.rotate (j+c) := by
      conv_lhs => rw [he, List.rotate_replicate]
      conv_rhs => rw [he, List.rotate_replicate]
    rw [hl,hr] at hrot
    exact huv (List.append_cancel_left hrot)
  have he := congrArg List.length hl
  simp only [List.length_rotate, List.length_append] at he
  omega


end CollatzConjecture.MerleArc

namespace CollatzConjecture.ThreeMismatchExtraction

open Finset TwoMismatchArc

variable {α : Type*} [DecidableEq α]

private def dist : List α → List α → ℕ
  | a::u,b::v => (if a=b then 0 else 1) + dist u v
  | _,_ => 0

private theorem dist_eq_sum (u v : List α) (h : u.length = v.length) :
    dist u v = ∑ r ∈ range u.length, (if u[r]? = v[r]? then (0:ℕ) else 1) := by
  induction u generalizing v with
  | nil => cases v <;> simp [dist]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.length_cons, Finset.sum_range_succ',dist,ih v h]
      simp [Nat.add_comm]

private theorem dist_rotations (w : List α) (i j : ℕ) :
    dist (w.rotate i) (w.rotate j) = (mismatches w i j).card := by
  rw [dist_eq_sum _ _ (by simp), List.length_rotate]
  unfold mismatches
  simpa only [Nat.cast_id, ite_not] using
    (Finset.sum_boole (R:=ℕ) (fun r => (w.rotate i)[r]? ≠ (w.rotate j)[r]?) (range w.length))

private theorem eq_of_no_mismatches (u v : List α) (h : u.length = v.length)
    (h0 : dist u v = 0) : u = v := by
  induction u generalizing v with
  | nil => simpa using (List.length_eq_zero_iff.mp (by simpa using h.symm : v.length = 0)).symm
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [dist, Nat.add_eq_zero_iff] at h0
      have hab : a=b := by by_contra hh; simp [hh] at h0
      subst b
      rw [ih v (by simpa using h) h0.2]

private theorem cut_at_mismatch (u v : List α) (h : u.length = v.length)
    (hpos : 0 < dist u v) :
    ∃ p : List α, ∃ a b : α, ∃ s t : List α,
      u = p ++ a :: s ∧ v = p ++ b :: t ∧ a ≠ b ∧ s.length = t.length ∧
      dist u v = 1 + dist s t := by
  induction u generalizing v with
  | nil => cases v <;> simp [dist] at hpos
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have hh : u.length=v.length := by simpa using h
      by_cases hab : a=b
      · subst b
        obtain ⟨p,a',b',s,t,hu,hv,hab,hst,hd⟩ := ih v hh (by simpa [dist] using hpos)
        exact ⟨a::p,a',b',s,t,by simp [hu],by simp [hv],hab,hst,by simpa [dist] using hd⟩
      · exact ⟨[],a,b,u,v,rfl,rfl,hab,hh,by simp [dist,hab]⟩

/-- Jointly rotate the two words just after their last mismatch. The three
disagreeing entries are kept individually; all remaining letters occur in
three aligned (possibly empty) common blocks. -/
theorem aligned_three (w : List α) (i j : ℕ) (hm : (mismatches w i j).card = 3) :
    ∃ cut : ℕ, ∃ P Q R : List α, ∃ a b c a' b' c' : α,
      w.rotate (i+cut) = P ++ a :: (Q ++ b :: (R ++ [c])) ∧
      w.rotate (j+cut) = P ++ a' :: (Q ++ b' :: (R ++ [c'])) ∧
      a ≠ a' ∧ b ≠ b' ∧ c ≠ c' := by
  have d3 := (dist_rotations w i j).trans hm
  obtain ⟨L,a,a',u,v,hu,hv,ha,hlen,h3⟩ := cut_at_mismatch (w.rotate i) (w.rotate j)
    (by simp) (by omega)
  obtain ⟨Q,b,b',s,t,hs,ht,hb,hlen',h2⟩ := cut_at_mismatch u v hlen (by omega)
  obtain ⟨R,c,c',f,g,hf,hg,hc,hlen'',h1⟩ := cut_at_mismatch s t hlen' (by omega)
  have hfg := eq_of_no_mismatches f g hlen'' (by omega)
  subst g
  let A := L ++ a :: (Q ++ b :: (R ++ [c]))
  let B := L ++ a' :: (Q ++ b' :: (R ++ [c']))
  have hA : w.rotate i = A ++ f := by simp [hu,hs,hf,A,List.append_assoc]
  have hB : w.rotate j = B ++ f := by simp [hv,ht,hg,B,List.append_assoc]
  have hlenAB : A.length = B.length := by simp [A,B]
  refine ⟨A.length, f++L,Q,R,a,b,c,a',b',c',?_,?_,ha,hb,hc⟩
  · rw [← List.rotate_rotate, hA, List.rotate_append_length_eq]
    simp only [A,List.append_assoc]
  · rw [← List.rotate_rotate, hB, hlenAB, List.rotate_append_length_eq]
    simp only [B,List.append_assoc]

end CollatzConjecture.ThreeMismatchExtraction

namespace CollatzConjecture.ThreeGapGeometry

/-- Three matching runs, each followed by the clock of an exceptional exponent. -/
def lengths (p q r : ℕ) : Fin 3 → ℕ := ![p,q,r]
def starts (p q : ℕ) : Fin 3 → ℕ := ![0,p+1,p+q+2]
def endpoint (p q r : ℕ) (j : Fin 3) : ℕ := starts p q j + lengths p q r j

/-- Forward clock of a position, after resetting zero at index `m`. -/
def clock (k m b e : ℕ) : ℕ := ((b + (k-m)) % k + e) % k

theorem clock_rotate {α : Type*} (w : List α) (m b e : ℕ) (hm : m ≤ w.length) :
    w.rotate (m + clock w.length m b e) = w.rotate (b+e) := by
  have dropMod (u v : ℕ) : w.rotate (u + v % w.length) = w.rotate (u+v) := by
    rw [← List.rotate_rotate, ← List.rotate_rotate]
    simpa only [List.length_rotate] using List.rotate_mod (w.rotate u) v
  unfold clock
  rw [dropMod, ← Nat.add_assoc, ← List.rotate_rotate, dropMod, List.rotate_rotate, Nat.add_assoc]
  have he : m + (b + (w.length - m) + e) = w.length + (b+e) := by omega
  rw [he, ← List.rotate_rotate, List.rotate_length]

private theorem clock_wrap {s e k : ℕ} (hs : s<k) (he : e<k) :
    (s+e)%k = s+e ∨ (s+e)%k+k = s+e := by
  by_cases h : s+e<k
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Measured forward from *any* fixed index, two distinct later endpoints
from the same copy have enough clocks between them for the whole later run. -/
theorem clock_separation (p q r k m b : ℕ) (hk : p+q+r+3=k)
    (i j : Fin 3) (hne : i≠j)
    (hij : clock k m b (endpoint p q r i) ≤ clock k m b (endpoint p q r j)) :
    clock k m b (endpoint p q r i) + lengths p q r j ≤ clock k m b (endpoint p q r j) := by
  let s := (b+(k-m))%k
  have hs : s<k := Nat.mod_lt _ (by omega)
  have hex (a : Fin 3) : endpoint p q r a < k := by
    fin_cases a <;> simp [endpoint, starts, lengths] <;> omega
  have hx := clock_wrap hs (hex i)
  have hy := clock_wrap hs (hex j)
  change (s + endpoint p q r i) % k ≤ (s + endpoint p q r j) % k at hij
  change (s + endpoint p q r i) % k + lengths p q r j ≤ (s + endpoint p q r j) % k
  fin_cases i <;> fin_cases j <;> first | contradiction | (simp [endpoint,starts,lengths] at hx hy hij ⊢; omega)

private theorem cut_at_prefix {α : Type*} {w u v : List α} {b : ℕ}
    (h : w.rotate b = u ++ v) : w.rotate (b+u.length) = v ++ u := by
  rw [← List.rotate_rotate,h,List.rotate_append_length_eq]

/-- At the three simultaneous starts the two copies share their first L letters. -/
theorem prefixes {α : Type*} {w P Q R : List α} {x y : ℕ} {a b c a' b' c' : α}
    (hx : w.rotate x = P ++ a :: (Q ++ b :: (R ++ [c])))
    (hy : w.rotate y = P ++ a' :: (Q ++ b' :: (R ++ [c']))) (t : Fin 3) :
    (w.rotate (x+starts P.length Q.length t)).take (lengths P.length Q.length R.length t) =
      (w.rotate (y+starts P.length Q.length t)).take (lengths P.length Q.length R.length t) := by
  have step (u v z : List α) (i : ℕ) (s h f : α)
      (hi : w.rotate i = u ++ s :: (v ++ h :: (z ++ [f]))) :
      w.rotate (i+(u.length+1)) = v ++ h :: (z ++ f :: (u ++ [s])) := by
    have hc := cut_at_prefix (u:=u++[s]) (v:= v ++ h :: (z ++ [f])) (by simpa using hi)
    simpa using hc
  have hx1 := step _ _ _ _ _ _ _ hx
  have hy1 := step _ _ _ _ _ _ _ hy
  have hx2 := step _ _ _ _ _ _ _ hx1
  have hy2 := step _ _ _ _ _ _ _ hy1
  fin_cases t
  · simp [starts,lengths,hx,hy]
  · simp [starts,lengths,hx1,hy1]
  · change (w.rotate (x+(P.length+Q.length+2))).take R.length =
        (w.rotate (y+(P.length+Q.length+2))).take R.length
    have ex : x+(P.length+Q.length+2) = x+(P.length+1)+(Q.length+1) := by omega
    have ey : y+(P.length+Q.length+2) = y+(P.length+1)+(Q.length+1) := by omega
    rw [ex,ey,hx2,hy2]
    simp

end CollatzConjecture.ThreeGapGeometry

/-! Matching cyclic exponent blocks give a ternary separation at the two endpoint heights. -/

namespace CollatzConjecture.ThreeGapEndpoint

theorem phase_eq_of_height_eq (w : List ℕ) (i j : ℕ)
    (hp : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (h : cycleValue (w.rotate i) = cycleValue (w.rotate j)) :
    w.rotate i = w.rotate j := by
  have hprod (t : ℕ) :
      cycleValue (w.rotate t) * cycleDenominatorNat w = wordNumerator (w.rotate t) := by
    have hdt : 0 < cycleDenominator (w.rotate t) := by rwa [cycleDenominator_list_rotate]
    have hit : (cycleRoot (w.rotate t)).den = 1 := (cycleRoot_den_list_rotate w t hd).trans hi
    have hh : cycleValue (w.rotate t) * cycleDenominatorNat (w.rotate t) =
        wordNumerator (w.rotate t) := Nat.div_mul_cancel ((cycleRoot_den_eq_one_iff_dvd _ hdt).mp hit)
    simpa only [cycleDenominatorNat, List.length_rotate, (List.rotate_perm w t).sum_eq] using hh
  apply eq_of_wordNumerator_eq (by simp) ((List.rotate_perm w i).sum_eq.trans
    (List.rotate_perm w j).sum_eq.symm)
    (fun a ha => hp a (List.mem_rotate.mp ha)) (fun a ha => hp a (List.mem_rotate.mp ha))
  rw [← hprod i, ← hprod j, h]

theorem prefix_path (w : List ℕ) (i L : ℕ)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hL : L ≤ w.length) :
    AffineWord ((w.rotate i).take L) (cycleValue (w.rotate i)) (cycleValue (w.rotate (i+L))) := by
  have hdt : 0 < cycleDenominator (w.rotate i) := by rwa [cycleDenominator_list_rotate]
  have hit : (cycleRoot (w.rotate i)).den = 1 := (cycleRoot_den_list_rotate w i hd).trans hi
  have hL' : L ≤ (w.rotate i).length := by simpa using hL
  have h := affineWord_prefix_of_integral_root ((w.rotate i).take L) ((w.rotate i).drop L)
    (by simpa using hdt) (by simpa using hit)
  rw [List.take_append_drop, ← List.rotate_eq_drop_append_take hL', List.rotate_rotate] at h
  exact h

/-- The rotations themselves must be different. A nonprimitive word may have
several indices representing the same phase. -/
theorem matching_endpoint_bound (w : List ℕ) (i j L : ℕ)
    (hp : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hL : L ≤ w.length) (hm : (w.rotate i).take L = (w.rotate j).take L)
    (hne : w.rotate i ≠ w.rotate j) :
    3^L ≤ max (cycleValue (w.rotate (i+L))) (cycleValue (w.rotate (j+L))) := by
  have hi' := prefix_path w i L hd hi hL
  have hj' := prefix_path w j L hd hi hL
  rw [← hm] at hj'
  have hdiv := affineWord_end_difference_dvd hj' hi'
  have hlen : ((w.rotate i).take L).length = L := by simp [Nat.min_eq_left hL]
  rw [hlen] at hdiv
  have hmod : cycleValue (w.rotate (i+L)) ≡ cycleValue (w.rotate (j+L)) [MOD 3 ^ L] := by
    apply Nat.modEq_iff_dvd.mpr
    simpa using hdiv
  by_contra! h
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h
  have heq := phase_eq_of_height_eq w (i+L) (j+L) hp hd hi (hmod.eq_of_lt_of_lt ha hb)
  rw [← List.rotate_rotate, ← List.rotate_rotate] at heq
  exact hne (List.rotate_eq_rotate.mp heq)

end CollatzConjecture.ThreeGapEndpoint

/-! Three common gaps in two copies of the same trajectory. Integer endpoint
separation forces one of the copies to be high at each gap. The time required
to reach two such endpoints exceeds the available period. -/

namespace CollatzConjecture.ThreeGapObstruction

/-- 3^63 < 2^100 gives the uniform upper slope 37/100 in base three. -/
theorem ascent_slope : 100*Real.log (3/2) ≤ 37*Real.log 3 := by
  have h : (3/2:ℝ)^100 ≤ 3^37 := by norm_num
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl ⊢
  exact hl

/-- The raw arithmetic incompatibility. L counts only the agreeing exponents;
each of the three mismatches contributes one further clock. -/
theorem incompatible {k : ℕ} (hk : 253 ≤ k) (L T : Fin 3 → ℕ) (c : Fin 3 → Bool)
    (hs : L 0 + L 1 + L 2 + 3 = k) (ht : ∀ i, T i ≤ k)
    (hgap : ∀ i, 200 * L i ≤ k + 74*T i)
    (hsep : ∀ i j, i ≠ j → c i = c j → T i ≤ T j → T i + L j ≤ T j) : False := by
  have hmax (i : Fin 3) : 8 * L i ≤ 3*k := by have := hgap i; have := ht i; omega
  obtain ⟨i,j,hij,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have bad (x y : Fin 3) (hxy : x ≠ y) (hcol : c x = c y) (hT : T x ≤ T y) : False := by
    have hpair := hsep x y hxy hcol hT
    have hu := ht y
    have hv := hgap x
    have h1 := hmax 0
    have h2 := hmax 1
    have h3 := hmax 2
    fin_cases x <;> fin_cases y <;> norm_num at hv hpair hu
    all_goals first | contradiction | omega
  rcases le_total (T i) (T j) with h | h
  · exact bad i j hij hc h
  · exact bad j i hij.symm hc.symm h

/-- Combined height and cyclic packing obstruction for a minimum M.
Neither alphabet bounds nor restrictions on exceptional exponents occur. -/
theorem impossible_of_height {k M : ℕ} (hk : 253 ≤ k) (L T : Fin 3 → ℕ) (c : Fin 3 → Bool)
    (hs : L 0 + L 1 + L 2 + 3 = k) (ht : ∀ i, T i ≤ k)
    (hmin : 200*Real.log ((M:ℝ)+1) ≤ (k:ℝ)*Real.log 3)
    (hheight : ∀ i, (3:ℝ)^(L i) ≤ (3/2:ℝ)^(T i)*((M:ℝ)+1))
    (hsep : ∀ i j, i ≠ j → c i = c j → T i ≤ T j → T i + L j ≤ T j) : False := by
  apply incompatible hk L T c hs ht _ hsep
  intro i
  have hlog := Real.log_le_log (by positivity) (hheight i)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow] at hlog
  have hlf := mul_le_mul_of_nonneg_left ascent_slope (Nat.cast_nonneg (T i) : (0:ℝ) ≤ _)
  have hh : (200*(L i : ℝ))*Real.log 3 ≤ ((k:ℝ) + 74*(T i:ℝ))*Real.log 3 := by
    linarith
  exact_mod_cast (le_of_mul_le_mul_right hh (Real.log_pos (by norm_num : (1:ℝ) < 3)))

end CollatzConjecture.ThreeGapObstruction

namespace CollatzConjecture.ThreeGapObstruction

open BinaryAlphabet

private theorem odd_phase_growth (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    (cycleValue (w.rotate 1):ℝ) + 1 ≤ (3/2:ℝ) * ((cycleValue w:ℝ)+1) := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a u =>
    rw [rotate_one_cons]
    have he := ValleyBlocks.head_edge a u hd hi
    have hge : 2 ≤ 2^a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (ha a (by simp) : 1 ≤ a)
    have hcmp := (Nat.mul_le_mul_right (cycleValue (u++[a])) hge).trans he.le
    have hR : 2*(cycleValue (u++[a]):ℝ) ≤ 3*(cycleValue (a::u):ℝ)+1 := by exact_mod_cast hcmp
    linarith

/-- Prefix height growth from any phase, including when the prefix wraps.
The extra one makes every odd step cost at most a factor of three halves. -/
theorem growth_from_phase (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (m t : ℕ) :
    (cycleValue (w.rotate (m+t)):ℝ) ≤
      (3/2:ℝ)^t * ((cycleValue (w.rotate m):ℝ)+1) := by
  suffices hh : (cycleValue (w.rotate (m+t)):ℝ)+1 ≤
      (3/2:ℝ)^t * ((cycleValue (w.rotate m):ℝ)+1) by linarith
  induction t with
  | zero => simp
  | succ t ih =>
    let v := w.rotate (m+t)
    have hvr : 0<cycleDenominator v := by rwa [cycleDenominator_list_rotate]
    have hvi := (cycleRoot_den_list_rotate w (m+t) hd).trans hi
    have he := odd_phase_growth v (fun a h => ha a (List.mem_rotate.mp h)) hvr hvi
    calc
      (cycleValue (w.rotate (m+(t+1))):ℝ)+1 = (cycleValue (v.rotate 1):ℝ)+1 := by
        simp only [v,List.rotate_rotate,Nat.add_assoc]
      _ ≤ (3/2:ℝ) * ((cycleValue v:ℝ)+1) := he
      _ ≤ (3/2:ℝ) * ((3/2:ℝ)^t*((cycleValue (w.rotate m):ℝ)+1)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

end CollatzConjecture.ThreeGapObstruction

namespace CollatzConjecture.ThreeGapActual

open ThreeGapGeometry ThreeGapObstruction ThreeGapEndpoint BinaryAlphabet PrimitiveCycleReduction Finset

/-- No two rotations of a nontrivial positive integral cycle word differ in exactly three
places, for arbitrary values of their three exceptional exponents. -/
theorem exclude_three_mismatches (w : List ℕ) (i j : ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w ≠ 1) :
    (TwoMismatchArc.mismatches w i j).card ≠ 3 := by
  classical
  intro hcard
  obtain ⟨cut,P,Q,R,a,b,c,a',b',c',hx,hy,ha',_,_⟩ :=
    ThreeMismatchExtraction.aligned_three w i j hcard
  let x := i+cut
  let y := j+cut
  let L := lengths P.length Q.length R.length
  let S := starts P.length Q.length
  let E := endpoint P.length Q.length R.length
  have hsize := List.length_rotate w x
  rw [hx] at hsize
  simp only [List.length_append,List.length_cons,List.length_nil] at hsize
  have hs : P.length+Q.length+R.length+3=w.length := by omega
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hw : 0<w.length := by omega
  have hxy : w.rotate x ≠ w.rotate y := by
    rw [hx,hy]
    simp [ha']
  have lower (t : Fin 3) : 3 ^ L t ≤ max (cycleValue (w.rotate (x+E t)))
      (cycleValue (w.rotate (y+E t))) := by
    have hL : L t ≤ w.length := by fin_cases t <;> simp [L,lengths] <;> omega
    have hneq : w.rotate (x+S t) ≠ w.rotate (y+S t) := by
      rwa [← List.rotate_rotate w x (S t), ← List.rotate_rotate w y (S t), ne_eq,List.rotate_eq_rotate]
    have h0 := matching_endpoint_bound w (x+S t) (y+S t) (L t) ha hd hi hL (prefixes hx hy t) hneq
    simpa only [Nat.add_assoc,L,S,E,endpoint] using h0
  obtain ⟨m,_,hmin⟩ := (univ : Finset (Fin w.length)).exists_min_image
    (phaseHeight w) ⟨⟨0,hw⟩,mem_univ _⟩
  let M := phaseHeight w m
  have hM : M = cycleValue (w.rotate m.val) := phaseHeight_eq_cycleValue_rotate w hd hi m
  have hfloor := actual_floor w ha hd hi hne (phaseHeight_pos w hd m) (fun z => hmin z (mem_univ _))
  let C (t : Fin 3) : Bool := decide (3^L t ≤ cycleValue (w.rotate (x+E t)))
  let B (d : Bool) : ℕ := if d then x else y
  have chosen (t : Fin 3) : 3^L t ≤ cycleValue (w.rotate (B (C t)+E t)) := by
    by_cases h : 3^L t ≤ cycleValue (w.rotate (x+E t))
    · simp [B,C,h]
    · have hl := lower t
      simp only [le_max_iff] at hl
      simpa [B,C,h] using hl.resolve_left h
  let T (t : Fin 3) := clock w.length m.val (B (C t)) (E t)
  apply impossible_of_height (M:=M) (by omega : 253≤w.length) L T C hs (fun t =>
    Nat.le_of_lt (Nat.mod_lt _ hw)) hfloor
  · intro t
    have hgr := growth_from_phase w ha hd hi m.val (T t)
    have hrot : w.rotate (m.val+T t) = w.rotate (B (C t)+E t) :=
      clock_rotate w m.val (B (C t)) (E t) m.isLt.le
    rw [hrot,← hM] at hgr
    exact (show (3:ℝ)^L t ≤ (cycleValue (w.rotate (B (C t)+E t)):ℝ) by exact_mod_cast chosen t).trans hgr
  · intro u v huv hc ht
    change clock w.length m.val (B (C u)) (E u) ≤ clock w.length m.val (B (C v)) (E v) at ht
    change clock w.length m.val (B (C u)) (E u) + L v ≤ clock w.length m.val (B (C v)) (E v)
    rw [hc] at ht ⊢
    exact clock_separation P.length Q.length R.length w.length m.val (B (C v)) hs u v huv ht

end CollatzConjecture.ThreeGapActual

namespace CollatzConjecture.ThreeGapRational

open BinaryAlphabet MatchingBlocks Finset

/-- Numerator in lowest terms of a positive rational phase. -/
def numerator (v : List ℕ) : ℕ := (cycleRoot v).num.toNat

private theorem rotate_iterate (w : List ℕ) (i : Fin w.length) (n : ℕ) :
    w.rotate (((finRotate w.length : Fin w.length → Fin w.length)^[n]) i).val =
      w.rotate (i.val+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',rotate_finRotate,ih,List.rotate_rotate,Nat.add_assoc]

theorem scaled_prefix (w : List ℕ) (i L : ℕ) (hw : 0<w.length)
    (hd : 0<cycleDenominator w) (hl : L ≤ w.length) :
    ScaledWord (cycleRoot w).den ((w.rotate i).take L) (numerator (w.rotate i))
      (numerator (w.rotate (i+L))) := by
  let z : Fin w.length := ⟨i % w.length,Nat.mod_lt _ hw⟩
  have hz : w.rotate z.val = w.rotate i := List.rotate_mod w i
  have hend := rotate_iterate w z L
  rw [← List.rotate_rotate w z.val L,hz,List.rotate_rotate] at hend
  have h := scaledWord_profileWord (finRotate w.length : Fin w.length → Fin w.length)
    (phaseExponent w) (phaseHeight w) (cycleRoot w).den (phaseHeight_edge w hd) L z
  rw [profileWord_phaseExponent w L hl, hz] at h
  simpa only [phaseHeight,phaseRoot,hz,hend,numerator] using h

theorem rotation_eq_of_numerator_eq (w : List ℕ) (i j : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w)
    (he : numerator (w.rotate i) = numerator (w.rotate j)) :
    w.rotate i = w.rotate j := by
  have hw : 0<w.length := by
    by_contra! h
    have hn : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hn,cycleDenominator] at hd
  let z (t : ℕ) : Fin w.length := ⟨t % w.length, Nat.mod_lt _ hw⟩
  have hz (t : ℕ) : w.rotate (z t).val = w.rotate t := List.rotate_mod w t
  have scale (t : ℕ) : ((cycleRoot w).den:ℚ)*cycleRoot (w.rotate t) =
      (numerator (w.rotate t):ℚ) := by
    simpa only [phaseRoot,phaseHeight,hz,numerator] using den_mul_phaseRoot w hd (z t)
  have hh : ((cycleRoot w).den:ℚ) ≠ 0 := by exact_mod_cast (cycleRoot w).den_pos.ne'
  have hr : cycleRoot (w.rotate i) = cycleRoot (w.rotate j) :=
    mul_left_cancel₀ hh (by rw [scale,scale,he])
  have hdq : (cycleDenominator w : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [cycleRoot,cycleDenominator_list_rotate] at hr
  apply eq_of_wordNumerator_eq (by simp) ((List.rotate_perm w i).sum_eq.trans (List.rotate_perm w j).sum_eq.symm)
    (fun _ h => ha _ (List.mem_rotate.mp h)) (fun _ h => ha _ (List.mem_rotate.mp h))
  exact_mod_cast (div_left_inj₀ hdq).mp hr

theorem matching_endpoint_bound (w : List ℕ) (i j L : ℕ) (hw : 0<w.length)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hl : L ≤ w.length)
    (hm : (w.rotate i).take L = (w.rotate j).take L) (hne : w.rotate i ≠ w.rotate j) :
    3^L ≤ max (numerator (w.rotate (i+L))) (numerator (w.rotate (j+L))) := by
  have hi := scaled_prefix w i L hw hd hl
  have hj := scaled_prefix w j L hw hd hl
  rw [← hm] at hj
  have hmod := scaledWord_end_modEq hi hj
  simp only [List.length_take,List.length_rotate,Nat.min_eq_left hl] at hmod
  by_contra! hh
  obtain ⟨hx,hy⟩ := max_lt_iff.mp hh
  have he := rotation_eq_of_numerator_eq w (i+L) (j+L) ha hd (hmod.eq_of_lt_of_lt hx hy)
  rw [← List.rotate_rotate, ← List.rotate_rotate] at he
  exact hne (List.rotate_eq_rotate.mp he)

theorem growth (w : List ℕ) (i t : ℕ) (hw : 0<w.length) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) :
    (numerator (w.rotate (i+t)):ℝ) ≤ (3/2:ℝ)^t*((numerator (w.rotate i):ℝ)+(cycleRoot w).den) := by
  let z (j : ℕ) : Fin w.length := ⟨j % w.length, Nat.mod_lt _ hw⟩
  have hz (j : ℕ) : w.rotate (z j).val = w.rotate j := List.rotate_mod w j
  have hedge (j : ℕ) : 2 * numerator (w.rotate (j+1)) ≤ 3*numerator (w.rotate j)+(cycleRoot w).den := by
    have hnext := rotate_finRotate w (z j)
    rw [hz,List.rotate_rotate] at hnext
    have h2 : 2 ≤ 2^phaseExponent w (z j) := by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (phaseExponent_pos w ha (z j) : 1 ≤ _)
    have h := (Nat.mul_le_mul_right _ h2).trans (phaseHeight_edge w hd (z j)).le
    simpa only [numerator,phaseHeight,phaseRoot,hnext,hz] using h
  suffices h : (numerator (w.rotate (i+t)):ℝ)+(cycleRoot w).den ≤
      (3/2:ℝ)^t*((numerator (w.rotate i):ℝ)+(cycleRoot w).den) by
    linarith [Nat.cast_nonneg (α:=ℝ) (cycleRoot w).den]
  induction t with
  | zero => simp
  | succ t ih =>
    have he : 2*(numerator (w.rotate (i+t+1)):ℝ) ≤ 3*(numerator (w.rotate (i+t)):ℝ)+(cycleRoot w).den := by
      exact_mod_cast hedge (i+t)
    rw [pow_succ]
    simp only [←Nat.add_assoc] 
    linarith

/-- A positive rational cycle whose height is everywhere at least the integer M has
logarithmic defect strictly less than k/(3M). -/
theorem defect_lt_of_scaled_floor (w : List ℕ) (hw : 0<w.length)
    (hd : 0<cycleDenominator w) {M : ℕ} (hM : 0<M)
    (hf : ∀ i, M*(cycleRoot w).den ≤ phaseHeight w i) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 < (w.length:ℝ)/(3*M) := by
  let : Nonempty (Fin w.length) := ⟨⟨0,hw⟩⟩
  let Y (i : Fin w.length) : ℝ := phaseHeight w i
  let b : ℝ := (cycleRoot w).den
  have hb : 0<b := by dsimp [b]; exact_mod_cast (cycleRoot w).den_pos
  have hY (i) : 0<Y i := by dsimp [Y]; exact_mod_cast phaseHeight_pos w hd i
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  have hstep (i : Fin w.length) :
      (phaseExponent w i:ℝ)*Real.log 2 + Real.log (Y ((finRotate w.length) i)) -
        Real.log (Y i) - Real.log 3 < 1/(3*M) := by
    have hfpos := hY i
    have hnext := hY ((finRotate w.length) i)
    have hE : (2:ℝ)^phaseExponent w i * Y ((finRotate w.length) i) = 3*Y i+b := by
      dsimp [Y,b]
      exact_mod_cast phaseHeight_edge w hd i
    have hId : (2:ℝ)^phaseExponent w i*Y ((finRotate w.length) i)/(Y i*3) =
        1+b/(3*Y i) := by rw [hE]; field_simp [(hY i).ne']
    have hit := congrArg Real.log hId
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (hY _).ne',
      Real.log_pow,Real.log_mul (hY _).ne' (by norm_num)] at hit
    have hfac : 0 < b/(3*Y i) := by positivity
    have hsmall := Real.log_lt_sub_one_of_pos (by positivity : 0<1+b/(3*Y i))
      (show 1+b/(3*Y i) ≠ 1 by linarith)
    have hratio : b/(3*Y i) ≤ 1/(3*(M:ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hbound : (M:ℝ)*b ≤ Y i := by dsimp [Y,b]; exact_mod_cast hf i
      linarith
    linarith
  have hsum := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => hstep i)
  simp only [sum_sub_distrib,sum_add_distrib,←sum_mul,←Nat.cast_sum,MatchingBlocks.sum_phaseExponent,
    Equiv.sum_comp (finRotate w.length) (fun i => Real.log (Y i)),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [div_eq_mul_one_div]
  linarith

set_option exponentiation.threshold 2200 in
/-- If the common reduced denominator has small logarithm, then the least
cleared height plus the denominator satisfies the three-gap growth budget. -/
theorem floor_bound (w : List ℕ) (hk : 3631≤w.length) (hd : 0<cycleDenominator w)
    (m : ℕ) (hfloor : ∀ i, m≤phaseHeight w i)
    (hbpow : (cycleRoot w).den^1400 ≤ 3^w.length) :
    200*Real.log ((m:ℝ)+(cycleRoot w).den) ≤ (w.length:ℝ)*Real.log 3 := by
  let b := (cycleRoot w).den
  let M := m/b
  have hb : 0<b := (cycleRoot w).den_pos
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hpow : (b:ℝ)^1400 ≤ 3^w.length := by exact_mod_cast hbpow
  have hblog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow] at hblog
  norm_num only [Nat.cast_ofNat] at hblog
  have hkr : (3631:ℝ)≤w.length := by exact_mod_cast hk
  have h3lo : (109:ℝ)/100 * w.length ≤ (w.length:ℝ)*Real.log 3 := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [Real.log_three_gt_d9]
  change 200*Real.log ((m:ℝ)+b) ≤ _
  have hlt : m < (M+1)*b := by simpa only [M,mul_comm b] using Nat.lt_mul_div_succ m hb
  by_cases hM : M=0
  · rw [hM] at hlt
    simp only [zero_add,one_mul] at hlt
    have hltR : (m:ℝ)<b := by exact_mod_cast hlt
    have hlog := Real.log_le_log (by positivity : 0<(m:ℝ)+b) (show (m:ℝ)+b ≤ 2*b by linarith)
    rw [Real.log_mul (by norm_num) hbR.ne'] at hlog
    linarith [Real.log_two_lt_d9]
  · have hMp : 0<M := Nat.pos_of_ne_zero hM
    have hMR : (1:ℝ)≤M := by exact_mod_cast hMp
    have hprod : (3:ℝ)^w.length < (2:ℝ)^w.sum := by exact_mod_cast sub_pos.mp hd
    have hpos := Real.log_lt_log (by positivity) hprod
    rw [Real.log_pow,Real.log_pow] at hpos
    have hnum := defect_lt_of_scaled_floor w (by omega) hd hMp
      (fun j => (Nat.div_mul_le_self m b).trans (hfloor j))
    have hh : 231*Real.log M < (w.length:ℝ) :=
      lt_of_not_ge (fun h => FewValleyNumeric.impossible_log_floor w.length w.sum M hk hMp h
        (sub_pos.mpr hpos) (by rw [abs_of_pos (sub_pos.mpr hpos)]; exact hnum))
    have hx : (m:ℝ)<((M:ℝ)+1)*b := by exact_mod_cast hlt
    have hscale : (m:ℝ)+b ≤ (3*b)*M := by linarith only [hx,mul_le_mul_of_nonneg_right hMR hbR.le]
    have hlog := Real.log_le_log (by positivity : 0<(m:ℝ)+b) hscale
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hbR.ne'] at hlog
    linarith only [hlog,hh,hblog,h3lo,hkr,Real.log_three_lt_d9]

open ThreeGapGeometry ThreeGapObstruction

/-- Every positive rational cycle word of length at least 3631 with exactly three
disagreements between two rotations has an exponentially large reduced denominator.
The statement applies to arbitrary positive exponents and requires no primitivity. -/
theorem denominator_bound (w : List ℕ) (i j : ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hk : 3631≤w.length)
    (hcard : (TwoMismatchArc.mismatches w i j).card = 3) :
    3^w.length < (cycleRoot w).den^1400 := by
  classical
  by_contra! hbpow
  obtain ⟨cut,P,Q,R,a,b,c,a',b',c',hx,hy,ha',_,_⟩ :=
    ThreeMismatchExtraction.aligned_three w i j hcard
  let x := i+cut
  let y := j+cut
  let L := lengths P.length Q.length R.length
  let S := starts P.length Q.length
  let E := endpoint P.length Q.length R.length
  have hsize := List.length_rotate w x
  rw [hx] at hsize
  simp only [List.length_append,List.length_cons,List.length_nil] at hsize
  have hs : P.length+Q.length+R.length+3=w.length := by omega
  have hw : 0<w.length := by omega
  have hxy : w.rotate x ≠ w.rotate y := by
    rw [hx,hy]
    simp [ha']
  have lower (t : Fin 3) : 3 ^ L t ≤ max (numerator (w.rotate (x+E t)))
      (numerator (w.rotate (y+E t))) := by
    have hL : L t ≤ w.length := by fin_cases t <;> simp [L,lengths] <;> omega
    have hneq : w.rotate (x+S t) ≠ w.rotate (y+S t) := by
      rwa [← List.rotate_rotate w x (S t), ← List.rotate_rotate w y (S t), ne_eq,List.rotate_eq_rotate]
    have h0 := matching_endpoint_bound w (x+S t) (y+S t) (L t) hw ha hd hL (prefixes hx hy t) hneq
    simpa only [Nat.add_assoc,L,S,E,endpoint] using h0
  obtain ⟨m,_,hmin⟩ := (univ : Finset (Fin w.length)).exists_min_image
    (phaseHeight w) ⟨⟨0,hw⟩,mem_univ _⟩
  let M := phaseHeight w m
  let d := (cycleRoot w).den
  let A := M+d-1
  have hR : (A:ℝ)+1=(M:ℝ)+d := by
    have hdn : 0<d := (cycleRoot w).den_pos
    exact_mod_cast (show A+1=M+d by dsimp [A]; omega)
  have hM : M = numerator (w.rotate m.val) := rfl
  have hf := floor_bound w hk hd M (fun z => hmin z (mem_univ _)) hbpow
  have hfloor : 200*Real.log ((A:ℝ)+1) ≤ (w.length:ℝ)*Real.log 3 := by rwa [hR]
  let C (t : Fin 3) : Bool := decide (3^L t ≤ numerator (w.rotate (x+E t)))
  let B (d : Bool) : ℕ := if d then x else y
  have chosen (t : Fin 3) : 3^L t ≤ numerator (w.rotate (B (C t)+E t)) := by
    by_cases h : 3^L t ≤ numerator (w.rotate (x+E t))
    · simp [B,C,h]
    · have hl := lower t
      simp only [le_max_iff] at hl
      simpa [B,C,h] using hl.resolve_left h
  let T (t : Fin 3) := clock w.length m.val (B (C t)) (E t)
  apply impossible_of_height (M:=A) (by omega : 253≤w.length) L T C hs (fun t =>
    Nat.le_of_lt (Nat.mod_lt _ hw)) hfloor
  · intro t
    have hgr := growth w m.val (T t) hw ha hd
    have hrot : w.rotate (m.val+T t) = w.rotate (B (C t)+E t) :=
      clock_rotate w m.val (B (C t)) (E t) m.isLt.le
    rw [hrot,← hM] at hgr
    rw [hR]
    exact (show (3:ℝ)^L t ≤ (numerator (w.rotate (B (C t)+E t)):ℝ) by exact_mod_cast chosen t).trans hgr
  · intro u v huv hc ht
    change clock w.length m.val (B (C u)) (E u) ≤ clock w.length m.val (B (C v)) (E v) at ht
    change clock w.length m.val (B (C u)) (E u) + L v ≤ clock w.length m.val (B (C v)) (E v)
    rw [hc] at ht ⊢
    exact clock_separation P.length Q.length R.length w.length m.val (B (C v)) hs u v huv ht


set_option exponentiation.threshold 2600 in
/-- The denominator grows exponentially over the full family, including every
short word. -/
theorem denominator_bound_uniform (w : List ℕ) (i j : ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hcard : (TwoMismatchArc.mismatches w i j).card = 3) :
    3^w.length < (cycleRoot w).den^2500 := by
  let b := (cycleRoot w).den
  have hbpos : 0<b := (cycleRoot w).den_pos
  by_cases hk : 3631 ≤ w.length
  · exact (denominator_bound w i j ha hd hk hcard).trans_le (Nat.pow_le_pow_right hbpos (by decide))
  have hb1 : b ≠ 1 := by
    intro hi
    apply ThreeGapActual.exclude_three_mismatches w i j ha hd hi _ hcard
    intro hroot
    have he := MerleArc.replicate_of_root_one ha hd hi hroot
    have hr : w.rotate i = w.rotate j := by
      conv_lhs => rw [he,List.rotate_replicate]
      conv_rhs => rw [he,List.rotate_replicate]
    simp [TwoMismatchArc.mismatches,hr] at hcard
  have hdvd : b ∣ cycleDenominatorNat w := by
    rw [show b = _ from cycleRoot_den w hd]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp (cycleDenominatorNat_coprime_two w hd)
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp (cycleDenominatorNat_coprime_three w hd)
  have hb5 : 5≤b := by
    by_contra! hh
    interval_cases b <;> omega
  change 3^w.length < b^2500
  calc
    3^w.length ≤ 3^(16*227) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = ((3:ℕ)^16)^227 := pow_mul _ _ _
    _ ≤ ((5:ℕ)^11)^227 := Nat.pow_le_pow_left (by decide : 3^16 ≤ 5^11) _
    _ = 5^(11*227) := (pow_mul _ _ _).symm
    _ < 5^2500 := Nat.pow_lt_pow_right (by decide) (by decide)
    _ ≤ b^2500 := Nat.pow_le_pow_left hb5 _

end CollatzConjecture.ThreeGapRational
