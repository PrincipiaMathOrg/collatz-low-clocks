import Collatz.Community.Ledger.TwentyHeavyMinima
import Collatz.Community.Ledger.FiniteHeavyPeriodBounds

namespace CollatzConjecture.HeavyExtendedRungs
open HeavyFiniteRungs Finset ValleyDiophantine ValleyAnalytic ValleyBlocks BinaryAlphabet

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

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
    (hne : cycleRoot w ≠ 1) {H G : ℕ} (hH : H ≤ 22)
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

private theorem intermediate_cap {k s M H G : ℕ} (hH : H≤ 22) (hG : G≤ 43001)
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
  have h20 : k ≤ 10^20 := by omega
  have hcert := (shape_gap_for_period_le k s hk h20).le
  rw [abs_of_pos hpos] at hcert
  have hcap20 := minimum_cap hM (by decide : 0 < 10^21) (by exact_mod_cast hcert) hdft
  have hlim20 : M ≤ 2^75 := hcap20.le.trans ((Nat.mul_le_mul_right _ hH).trans (by decide +kernel))
  have hper20 := dyadic_cap hlim20 hgeom
  have hlim' : k < 10781274 := by omega
  exact minimum_cap hM (by decide : 0 < 15600000) (gap_before_10781274 k s hk hlim' hpos) hdft

theorem length_lt_497000_of_heavy_le_20 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : w.countP (fun a => decide (2 ≤ a)) ≤ 20) :
    w.length < 497000 := by
  obtain ⟨M,hfloor,hgeom,hpos,hdft,hsmall⟩ := heavy_constraints w ha hd hi hne
    (H:=20) (G:=17116) (by decide) hm (by norm_num [sum_range_succ])
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hmcap := intermediate_cap (by decide) (by decide) (by omega : 0< w.length) (by omega)
    hgeom hpos hdft hsmall
  have hN : M ≤ 2^29 := by omega
  have hp := dyadic_cap hN hgeom
  omega

theorem length_lt_787000_of_heavy_le_21 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : w.countP (fun a => decide (2 ≤ a)) ≤ 21) :
    w.length < 787000 := by
  obtain ⟨M,hfloor,hgeom,hpos,hdft,hsmall⟩ := heavy_constraints w ha hd hi hne
    (H:=21) (G:=27129) (by decide) hm (by norm_num [sum_range_succ])
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hmcap := intermediate_cap (by decide) (by decide) (by omega : 0< w.length) (by omega)
    hgeom hpos hdft hsmall
  have hN : M ≤ 2^29 := by omega
  have hp := dyadic_cap hN hgeom
  omega

theorem length_lt_1247100_of_heavy_le_22 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : w.countP (fun a => decide (2 ≤ a)) ≤ 22) :
    w.length < 1247100 := by
  obtain ⟨M,hfloor,hgeom,hpos,hdft,hsmall⟩ := heavy_constraints w ha hd hi hne
    (H:=22) (G:=43001) (by decide) hm (by norm_num [sum_range_succ])
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hmcap := intermediate_cap (by decide) (by decide) (by omega : 0< w.length) (by omega)
    hgeom hpos hdft hsmall
  have hN : M ≤ 2^29 := by omega
  have hp := dyadic_cap hN hgeom
  omega

theorem multiple_190537_of_small_defect (k s : ℕ) (hk : 0 < k) (hb : k < 1247100)
    (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3) :
    (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 < 1/280000 → ∃ d : ℕ, 0 < d ∧ k = 190537*d ∧ s = 301994*d := by
  intro hsmall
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

  have eq : 301994*k = 190537*s := by
    by_contra! hx
    have hlt : 301994*k < 190537*s := lt_of_le_of_ne hh hx
    have hh' : (301994:ℝ)*k + 1 ≤ 190537*s := by exact_mod_cast hlt
    nlinarith only [hsmall, mul_le_mul_of_nonneg_right hh' hp.le,
      mul_pos (by exact_mod_cast hk : 0 < (k:ℝ))
        (by linarith only [hupp] : 0 < 301994*Real.log 2 - 190537*Real.log 3),
      Real.log_two_gt_d9]
  have hcop : Nat.Coprime 190537 301994 := by decide +kernel
  have hdiv : 190537 ∣ k := hcop.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hdiv
  refine ⟨d,by omega,hd,?_⟩
  omega

theorem multiple_79335_of_small_defect (k s : ℕ) (hk : 0 < k) (hb : k < 190537)
    (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3) :
    (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 < 1/115000 → ∃ d : ℕ, 0 < d ∧ k = 79335*d ∧ s = 125743*d := by
  intro hsmall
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

  have eq : 125743*k = 79335*s := by
    by_contra! hx
    have hlt : 125743*k < 79335*s := lt_of_le_of_ne hh hx
    have hh' : (125743:ℝ)*k + 1 ≤ 79335*s := by exact_mod_cast hlt
    nlinarith only [hsmall, mul_le_mul_of_nonneg_right hh' hp.le,
      mul_pos (by exact_mod_cast hk : 0 < (k:ℝ))
        (by linarith only [hupp] : 0 < 125743*Real.log 2 - 79335*Real.log 3),
      Real.log_two_gt_d9]
  have hcop : Nat.Coprime 79335 125743 := by decide +kernel
  have hdiv : 79335 ∣ k := hcop.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hdiv
  refine ⟨d,by omega,hd,?_⟩
  omega

end CollatzConjecture.HeavyExtendedRungs

namespace CollatzConjecture.Heavy20Shapes
open HeavyCyclic HeavyAlternative HeavyExtendedRungs HeavyFiniteRungs BinaryAlphabet

private theorem pos_defect (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  exact sub_pos.mpr hl

theorem shape_of_twenty (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : (heavy w).card = 20) :
    (w.length = 79335 ∧ w.sum = 125743) ∨
    (w.length = 190537 ∧ w.sum = 301994) ∨
    (w.length = 381074 ∧ w.sum = 603988) := by
  have hc := card_heavy w
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hp := pos_defect w hd
  have hbound := length_lt_497000_of_heavy_le_20 w ha hd hi hne (by omega)
  have floor (i : Fin (heavy w).card) : (1000000:ℝ) ≤ endpoint w i := by
    exact_mod_cast (CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne
      (finRotate w.length (edge w i))).le
  have clip (h B : ℕ) (hh : h < 20) (hB : (1000000:ℝ) ≤ 2^B)
      (hc : (B:ℝ)*(20+excess 1.585 h) < w.length) :=
    HeavyClipActual.heavy_clipped_cap w ha hd hi (by norm_num) floor B h hB
      (by omega) (by simpa only [hm, Nat.cast_ofNat] using hc)
  by_cases h1 : w.length < 47468
  · have l := HeavyCount.gap_before_47468 _ _ (by omega) h1 hp
    have hu := HeavyVerifiedActual.defect_le_five_eighths_million w ha hd hi hne
    rw [←hc, hm] at hu
    norm_num only [Nat.cast_ofNat] at hu
    linarith
  by_cases h2 : w.length < 79335
  · have l := HeavyCount.gap_before_79335 _ _ (by omega) h2 hp
    have ub := clip 14 25 (by decide) (by norm_num) (by
      norm_num [excess, Finset.sum_range_succ]
      have h : (47468:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h1)
      linarith)
    rw [hm] at ub
    norm_num only [Nat.cast_ofNat] at ub
    linarith
  by_cases h3 : w.length < 190537
  · have ub := clip 15 25 (by decide) (by norm_num) (by
      norm_num [excess, Finset.sum_range_succ]
      have h : (79335:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h2)
      linarith)
    rw [hm] at ub
    norm_num only [Nat.cast_ofNat] at ub
    obtain ⟨d,hd0,hd1,hd2⟩ := multiple_79335_of_small_defect _ _ (by omega) h3 hp (by linarith)
    have hd : d=1 ∨ d=2 := by omega
    rcases hd with h | h
    · left
      omega
    · have hrec : 1/(274000:ℝ) ≤ 125743*Real.log 2-79335*Real.log 3 := by
        apply gap_before_190537 (k:=79335) (s:=125743) (by decide) (by decide)
        rw [hd1,hd2,h] at hp
        norm_num at hp ⊢
        linarith
      rw [hd1,hd2,h] at ub
      norm_num only [Nat.cast_ofNat] at ub
      linarith
  have ub := clip 17 27 (by decide) (by norm_num) (by
    norm_num [excess, Finset.sum_range_succ]
    have h : (190537:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h3)
    linarith)
  rw [hm] at ub
  norm_num only [Nat.cast_ofNat] at ub
  obtain ⟨d,hd0,hd1,hd2⟩ := multiple_190537_of_small_defect _ _ (by omega) (by omega) hp (by linarith)
  have : d=1 ∨ d=2 := by omega
  omega

private theorem small_of_shape (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card = 20) {D B h M K : ℕ}
    (hk : K ≤ w.length) (hM : 0 < M) (hh : h < 20) (hBM : (M:ℝ) ≤ 2^B)
    (hgeo : (B:ℝ)*(20+excess 1.585 h)< K)
    (hdft : 1/(D:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3)
    (hn : ((20:ℝ)-(h+1))*(1/(M:ℝ))+(h+1)*(1/(2:ℝ)^B) < 1/(D:ℝ)) :
    ∃ i : Fin (heavy w).card, endpoint w i < M := by
  by_contra! hf
  have h := HeavyClipActual.heavy_clipped_cap w ha hd hi
    (M:=(M:ℝ)) (by exact_mod_cast hM) (fun i => by exact_mod_cast hf i)
    B h hBM (by omega) (by
      rw [hm, Nat.cast_ofNat]
      exact hgeo.trans_le (by exact_mod_cast hk))
  rw [hm, Nat.cast_ofNat] at h
  linarith

theorem endpoint_small_79335 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=20) (hk : w.length=79335) :
    ∃ i : Fin (heavy w).card, endpoint w i < 1106000 := by
  have hg := gap_before_190537 w.length w.sum (by omega) (by omega) (pos_defect w hd)
  apply small_of_shape w ha hd hi hm (D:=274000) (B:=29) (h:=15) (K:=79335)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) hg
  norm_num

theorem endpoint_small_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=20) (hk : w.length=190537) :
    ∃ i : Fin (heavy w).card, endpoint w i < 46810000 := by
  have hg := gap_before_10781274 w.length w.sum (by omega) (by omega) (pos_defect w hd)
  apply small_of_shape w ha hd hi hm (D:=15600000) (B:=44) (h:=16) (K:=190537)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) hg
  norm_num

theorem endpoint_small_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=20) (hk : w.length=381074) (hs : w.sum=603988) :
    ∃ i : Fin (heavy w).card, endpoint w i < 7835000 := by
  have hp := pos_defect w hd
  rw [hk,hs] at hp
  norm_num at hp
  have hg := gap_before_10781274 190537 301994 (by decide) (by decide) (by
    norm_num
    linarith)
  have ht : 1/(7800000:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num at hg ⊢
    linarith
  apply small_of_shape w ha hd hi hm (D:=7800000) (B:=35) (h:=18) (K:=381074)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
end CollatzConjecture.Heavy20Shapes

namespace CollatzConjecture.Heavy21Shapes
open HeavyCyclic HeavyAlternative HeavyExtendedRungs HeavyFiniteRungs BinaryAlphabet

private theorem pos_defect (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  exact sub_pos.mpr hl

theorem shape_of_twenty_one (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : (heavy w).card = 21) :
    (w.length = 79335 ∧ w.sum = 125743) ∨
    (w.length = 190537 ∧ w.sum = 301994) ∨
    (w.length = 381074 ∧ w.sum = 603988) ∨
    (w.length = 571611 ∧ w.sum = 905982) := by
  have hc := card_heavy w
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hp := pos_defect w hd
  have hbound := length_lt_787000_of_heavy_le_21 w ha hd hi hne (by omega)
  have floor (i : Fin (heavy w).card) : (1000000:ℝ) ≤ endpoint w i := by
    exact_mod_cast (CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne
      (finRotate w.length (edge w i))).le
  have clip (h B : ℕ) (hh : h < 21) (hB : (1000000:ℝ) ≤ 2^B)
      (hc : (B:ℝ)*(21+excess 1.585 h) < w.length) :=
    HeavyClipActual.heavy_clipped_cap w ha hd hi (by norm_num) floor B h hB
      (by omega) (by simpa only [hm, Nat.cast_ofNat] using hc)
  by_cases h1 : w.length < 47468
  · have l := HeavyCount.gap_before_47468 _ _ (by omega) h1 hp
    have hu := HeavyVerifiedActual.defect_le_five_eighths_million w ha hd hi hne
    rw [←hc, hm] at hu
    norm_num only [Nat.cast_ofNat] at hu
    linarith
  by_cases h2 : w.length < 79335
  · have l := HeavyCount.gap_before_79335 _ _ (by omega) h2 hp
    have ub := clip 14 25 (by decide) (by norm_num) (by
      norm_num [excess, Finset.sum_range_succ]
      have h : (47468:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h1)
      linarith)
    rw [hm] at ub
    norm_num only [Nat.cast_ofNat] at ub
    linarith
  by_cases h3 : w.length < 190537
  · have ub := clip 15 25 (by decide) (by norm_num) (by
      norm_num [excess, Finset.sum_range_succ]
      have h : (79335:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h2)
      linarith)
    rw [hm] at ub
    norm_num only [Nat.cast_ofNat] at ub
    obtain ⟨d,hd0,hd1,hd2⟩ := multiple_79335_of_small_defect _ _ (by omega) h3 hp (by linarith)
    have hd : d=1 ∨ d=2 := by omega
    rcases hd with h | h
    · left
      omega
    · have hrec : 1/(274000:ℝ) ≤ 125743*Real.log 2-79335*Real.log 3 := by
        apply gap_before_190537 (k:=79335) (s:=125743) (by decide) (by decide)
        rw [hd1,hd2,h] at hp
        norm_num at hp ⊢
        linarith
      rw [hd1,hd2,h] at ub
      norm_num only [Nat.cast_ofNat] at ub
      linarith
  have ub := clip 17 27 (by decide) (by norm_num) (by
    norm_num [excess, Finset.sum_range_succ]
    have h : (190537:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h3)
    linarith)
  rw [hm] at ub
  norm_num only [Nat.cast_ofNat] at ub
  obtain ⟨d,hd0,hd1,hd2⟩ := multiple_190537_of_small_defect _ _ (by omega) (by omega) hp (by linarith)
  have hd : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases hd with h | h | h | h
  · omega
  · omega
  · omega
  · have ub4 := clip 20 27 (by decide) (by norm_num) (by
      rw [hd1,h]
      norm_num [excess, Finset.sum_range_succ])
    rw [hm,hd1,hd2,h] at ub4
    rw [hd1,hd2,h] at hp
    norm_num at ub4 hp
    have hrec := gap_before_10781274 190537 301994 (by decide) (by decide) (by
      norm_num
      linarith only [hp])
    norm_num at hrec
    linarith only [hrec,ub4]

private theorem small_of_shape (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card = 21) {D B h M K : ℕ}
    (hk : K ≤ w.length) (hM : 0 < M) (hh : h < 21) (hBM : (M:ℝ) ≤ 2^B)
    (hgeo : (B:ℝ)*(21+excess 1.585 h)< K)
    (hdft : 1/(D:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3)
    (hn : ((21:ℝ)-(h+1))*(1/(M:ℝ))+(h+1)*(1/(2:ℝ)^B) < 1/(D:ℝ)) :
    ∃ i : Fin (heavy w).card, endpoint w i < M := by
  by_contra! hf
  have h := HeavyClipActual.heavy_clipped_cap w ha hd hi
    (M:=(M:ℝ)) (by exact_mod_cast hM) (fun i => by exact_mod_cast hf i)
    B h hBM (by omega) (by
      rw [hm, Nat.cast_ofNat]
      exact hgeo.trans_le (by exact_mod_cast hk))
  rw [hm, Nat.cast_ofNat] at h
  linarith

theorem endpoint_small_79335 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=21) (hk : w.length=79335) :
    ∃ i : Fin (heavy w).card, endpoint w i < 1383000 := by
  have hg := gap_before_190537 w.length w.sum (by omega) (by omega) (pos_defect w hd)
  apply small_of_shape w ha hd hi hm (D:=274000) (B:=29) (h:=15) (K:=79335)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) hg
  norm_num

theorem endpoint_small_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=21) (hk : w.length=190537) :
    ∃ i : Fin (heavy w).card, endpoint w i < 62410000 := by
  have hg := gap_before_10781274 w.length w.sum (by omega) (by omega) (pos_defect w hd)
  apply small_of_shape w ha hd hi hm (D:=15600000) (B:=44) (h:=16) (K:=190537)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) hg
  norm_num

theorem endpoint_small_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=21) (hk : w.length=381074) (hs : w.sum=603988) :
    ∃ i : Fin (heavy w).card, endpoint w i < 15670000 := by
  have hp := pos_defect w hd
  rw [hk,hs] at hp
  norm_num at hp
  have hg := gap_before_10781274 190537 301994 (by decide) (by decide) (by
    norm_num
    linarith)
  have ht : 1/(7800000:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num at hg ⊢
    linarith
  apply small_of_shape w ha hd hi hm (D:=7800000) (B:=35) (h:=18) (K:=381074)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
theorem endpoint_small_571611 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=21) (hk : w.length=571611) (hs : w.sum=905982) :
    ∃ i : Fin (heavy w).card, endpoint w i < 5270000 := by
  have hp := pos_defect w hd
  rw [hk,hs] at hp
  norm_num at hp
  have hg := gap_before_10781274 190537 301994 (by decide) (by decide) (by
    norm_num
    linarith)
  have ht : 1/(5200000:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num at hg ⊢
    linarith
  apply small_of_shape w ha hd hi hm (D:=5200000) (B:=33) (h:=19) (K:=571611)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
end CollatzConjecture.Heavy21Shapes

namespace CollatzConjecture.Heavy22Shapes
open HeavyCyclic HeavyAlternative HeavyExtendedRungs HeavyFiniteRungs BinaryAlphabet

private theorem pos_defect (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  exact sub_pos.mpr hl

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
private theorem two_rays (k s : ℕ) (hkBig : 190537 ≤ k) (hb : k < 1247100)
    (hpos : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3) :
    (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 < 1/140000 → (∃ d : ℕ, 0 < d ∧ k = 190537*d ∧ s = 301994*d) ∨
      (∃ d : ℕ, 0 < d ∧ k = 79335+190537*d ∧ s = 125743+301994*d) := by
  intro hsmall
  have hk : 0< k := by omega
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have happrox := ValleyDiophantine.certified_slope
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


  have ub : 190537*s ≤ 301994*k+1 := by
    by_contra! hx
    have hh' : (301994:ℝ)*k + 2 ≤ 190537*s := by exact_mod_cast hx
    nlinarith only [hsmall, mul_le_mul_of_nonneg_right hh' hp.le,
      mul_pos (by exact_mod_cast hk : 0 < (k:ℝ))
        (by linarith only [hupp] : 0 < 301994*Real.log 2 - 190537*Real.log 3),
      Real.log_two_gt_d9]
  have hcop : Nat.Coprime 190537 301994 := by decide +kernel
  by_cases h0 : 301994*k = 190537*s
  · left
    have hv : 190537 ∣ k := hcop.dvd_of_dvd_mul_left (h0 ▸ dvd_mul_right _ _)
    obtain ⟨d,hd⟩ := hv
    exact ⟨d,by omega,hd,by omega⟩
  right
  have hh1 : 301994*k+1 = 190537*s := by omega
  have hs0 : 125743 ≤ s := by omega
  obtain ⟨k',hk'⟩ := Nat.exists_eq_add_of_le (show 79335 ≤ k by omega)
  obtain ⟨s',hs'⟩ := Nat.exists_eq_add_of_le hs0
  have h1 : 301994*k' = 190537*s' := by rw [hk',hs'] at hh1; omega
  have hv : 190537 ∣ k' := hcop.dvd_of_dvd_mul_left (h1 ▸ dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hv
  exact ⟨d,by omega,by omega,by omega⟩

theorem shape_of_twenty_two (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hm : (heavy w).card = 22) :
    (w.length = 79335 ∧ w.sum = 125743) ∨
    (w.length = 190537 ∧ w.sum = 301994) ∨
    (w.length = 381074 ∧ w.sum = 603988) ∨
    (w.length = 571611 ∧ w.sum = 905982) ∨
    (w.length = 762148 ∧ w.sum = 1207976) ∨
    (w.length = 952685 ∧ w.sum = 1509970) ∨
    (w.length = 269872 ∧ w.sum = 427737) := by
  have hc := card_heavy w
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hp := pos_defect w hd
  have hbound := length_lt_1247100_of_heavy_le_22 w ha hd hi hne (by omega)
  have floor (i : Fin (heavy w).card) : (1000000:ℝ) ≤ endpoint w i := by
    exact_mod_cast (CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne
      (finRotate w.length (edge w i))).le
  have clip (h B : ℕ) (hh : h < 22) (hB : (1000000:ℝ) ≤ 2^B)
      (hc : (B:ℝ)*(22+excess 1.585 h) < w.length) :=
    HeavyClipActual.heavy_clipped_cap w ha hd hi (by norm_num) floor B h hB
      (by omega) (by simpa only [hm, Nat.cast_ofNat] using hc)
  by_cases h1 : w.length < 47468
  · have l := HeavyCount.gap_before_47468 _ _ (by omega) h1 hp
    have hu := HeavyVerifiedActual.defect_le_five_eighths_million w ha hd hi hne
    rw [←hc, hm] at hu
    norm_num only [Nat.cast_ofNat] at hu
    linarith
  by_cases h2 : w.length < 79335
  · have l := HeavyCount.gap_before_79335 _ _ (by omega) h2 hp
    have ub := clip 14 25 (by decide) (by norm_num) (by
      norm_num [excess, Finset.sum_range_succ]
      have h : (47468:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h1)
      linarith)
    rw [hm] at ub
    norm_num only [Nat.cast_ofNat] at ub
    linarith
  by_cases h3 : w.length < 190537
  · have ub := clip 15 25 (by decide) (by norm_num) (by
      norm_num [excess, Finset.sum_range_succ]
      have h : (79335:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h2)
      linarith)
    rw [hm] at ub
    norm_num only [Nat.cast_ofNat] at ub
    obtain ⟨d,hd0,hd1,hd2⟩ := multiple_79335_of_small_defect _ _ (by omega) h3 hp (by linarith)
    have hd : d=1 ∨ d=2 := by omega
    rcases hd with h | h
    · left
      omega
    · have hrec : 1/(274000:ℝ) ≤ 125743*Real.log 2-79335*Real.log 3 := by
        apply gap_before_190537 (k:=79335) (s:=125743) (by decide) (by decide)
        rw [hd1,hd2,h] at hp
        norm_num at hp ⊢
        linarith
      rw [hd1,hd2,h] at ub
      norm_num only [Nat.cast_ofNat] at ub
      linarith
  have ub := clip 17 27 (by decide) (by norm_num) (by
    norm_num [excess, Finset.sum_range_succ]
    have h : (190537:ℝ) ≤ w.length := by exact_mod_cast (Nat.le_of_not_gt h3)
    linarith)
  rw [hm] at ub
  norm_num only [Nat.cast_ofNat] at ub
  obtain ray | ray := two_rays w.length w.sum (by omega) hbound hp (by linarith)
  · obtain ⟨d,hpos,hd1,hd2⟩ := ray
    have dc : d≤ 6 := by omega
    by_cases d6 : d=6
    · have ub6 := clip 21 26 (by decide) (by norm_num) (by
        rw [hd1,d6]
        norm_num [excess, Finset.sum_range_succ])
      rw [hm,hd1,hd2,d6] at ub6
      rw [hd1,hd2,d6] at hp
      norm_num at ub6 hp
      have hrec := gap_before_10781274 190537 301994 (by decide) (by decide) (by
        norm_num
        linarith only [hp])
      norm_num at hrec
      linarith only [hrec,ub6]
    omega
  · obtain ⟨d,hpos,hd1,hd2⟩ := ray
    by_cases hdOne : d=1
    · omega
    have hh : 460409 ≤ w.length := by omega
    have ub2 := clip 19 26 (by decide) (by norm_num) (by
      have h := (show (460409:ℝ) ≤ w.length by exact_mod_cast hh)
      norm_num [excess, Finset.sum_range_succ]
      linarith)
    rw [hm] at ub2
    norm_num only [Nat.cast_ofNat] at ub2
    have hlow := multiple_190537_of_small_defect w.length w.sum (by omega) hbound hp (by linarith)
    obtain ⟨e,he0,he1,he2⟩ := hlow
    omega

private theorem small_of_shape (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card = 22) {D B h M K : ℕ}
    (hk : K ≤ w.length) (hM : 0 < M) (hh : h < 22) (hBM : (M:ℝ) ≤ 2^B)
    (hgeo : (B:ℝ)*(22+excess 1.585 h)< K)
    (hdft : 1/(D:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3)
    (hn : ((22:ℝ)-(h+1))*(1/(M:ℝ))+(h+1)*(1/(2:ℝ)^B) < 1/(D:ℝ)) :
    ∃ i : Fin (heavy w).card, endpoint w i < M := by
  by_contra! hf
  have h := HeavyClipActual.heavy_clipped_cap w ha hd hi
    (M:=(M:ℝ)) (by exact_mod_cast hM) (fun i => by exact_mod_cast hf i)
    B h hBM (by omega) (by
      rw [hm, Nat.cast_ofNat]
      exact hgeo.trans_le (by exact_mod_cast hk))
  rw [hm, Nat.cast_ofNat] at h
  linarith

theorem endpoint_small_79335 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=22) (hk : w.length=79335) :
    ∃ i : Fin (heavy w).card, endpoint w i < 1658000 := by
  have hg := gap_before_190537 w.length w.sum (by omega) (by omega) (pos_defect w hd)
  apply small_of_shape w ha hd hi hm (D:=274000) (B:=29) (h:=15) (K:=79335)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) hg
  norm_num

theorem endpoint_small_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=22) (hk : w.length=190537) :
    ∃ i : Fin (heavy w).card, endpoint w i < 78010000 := by
  have hg := gap_before_10781274 w.length w.sum (by omega) (by omega) (pos_defect w hd)
  apply small_of_shape w ha hd hi hm (D:=15600000) (B:=44) (h:=16) (K:=190537)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) hg
  norm_num

theorem endpoint_small_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=22) (hk : w.length=381074) (hs : w.sum=603988) :
    ∃ i : Fin (heavy w).card, endpoint w i < 23510000 := by
  have hp := pos_defect w hd
  rw [hk,hs] at hp
  norm_num at hp
  have hg := gap_before_10781274 190537 301994 (by decide) (by decide) (by
    norm_num
    linarith)
  have ht : 1/(7800000:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num at hg ⊢
    linarith
  apply small_of_shape w ha hd hi hm (D:=7800000) (B:=35) (h:=18) (K:=381074)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
theorem endpoint_small_571611 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=22) (hk : w.length=571611) (hs : w.sum=905982) :
    ∃ i : Fin (heavy w).card, endpoint w i < 10530000 := by
  have hp := pos_defect w hd
  rw [hk,hs] at hp
  norm_num at hp
  have hg := gap_before_10781274 190537 301994 (by decide) (by decide) (by
    norm_num
    linarith)
  have ht : 1/(5200000:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num at hg ⊢
    linarith
  apply small_of_shape w ha hd hi hm (D:=5200000) (B:=33) (h:=19) (K:=571611)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
theorem endpoint_small_762148 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=22) (hk : w.length=762148) (hs : w.sum=1207976) :
    ∃ i : Fin (heavy w).card, endpoint w i < 5613000 := by
  have hp := pos_defect w hd
  rw [hk,hs] at hp
  norm_num at hp
  have hg := gap_before_10781274 190537 301994 (by decide) (by decide) (by
    norm_num
    linarith)
  have ht : 1/(3900000:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num at hg ⊢
    linarith
  apply small_of_shape w ha hd hi hm (D:=3900000) (B:=28) (h:=20) (K:=762148)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
theorem endpoint_small_952685 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=22) (hk : w.length=952685) (hs : w.sum=1509970) :
    ∃ i : Fin (heavy w).card, endpoint w i < 3127000 := by
  have hp := pos_defect w hd
  rw [hk,hs] at hp
  norm_num at hp
  have hg := gap_before_10781274 190537 301994 (by decide) (by decide) (by
    norm_num
    linarith)
  have ht : 1/(3120000:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num at hg ⊢
    linarith
  apply small_of_shape w ha hd hi hm (D:=3120000) (B:=35) (h:=20) (K:=952685)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
theorem endpoint_small_269872 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : (heavy w).card=22) (hk : w.length=269872) (hs : w.sum=427737) :
    ∃ i : Fin (heavy w).card, endpoint w i < 1078000 := by
  have hc := ValleyDiophantine.certified_slope
  rw [show (325919355854421968365 / 205632218873398596256 : ℚ).den =
    205632218873398596256 by decide +kernel, abs_lt] at hc
  push_cast at hc
  have h : OneSidedShapes.slope < (427737-1/186400:ℝ)/269872 := by linarith only [hc.2]
  unfold OneSidedShapes.slope at h
  have h' := (div_lt_iff₀ OneSidedShapes.log_two_pos).mp h
  have ht : 1/(269300:ℝ) ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [hk, hs]
    norm_num
    linarith only [h',Real.log_two_gt_d9]
  apply small_of_shape w ha hd hi hm (D:=269300) (B:=39) (h:=17) (K:=269872)
    (by omega) (by decide) (by decide) (by norm_num)
    (by norm_num [excess, Finset.sum_range_succ]) ht
  norm_num
end CollatzConjecture.Heavy22Shapes
