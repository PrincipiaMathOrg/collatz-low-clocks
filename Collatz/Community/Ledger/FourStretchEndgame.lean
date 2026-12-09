import Collatz.Community.Ledger.MerleTwoLogBound
import Collatz.Community.Ledger.SuccessorFrontier

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

namespace CollatzConjecture.FourPeriodicCuts

private theorem postcritical_octave (k : ℕ) (hk : 24 ≤ k) :
    262144 * (k+6) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem absorb_prefactor (A : ℕ) (hA : 2^24 ≤ A) :
    28*(A:ℝ) ≤ (2:ℝ)^((A:ℝ)/262144) := by
  have h0 : A ≠ 0 := by omega
  let k := A.log2
  have hk : 24 ≤ k := (Nat.le_log2 h0).2 hA
  have hkp : 2^k ≤ A := Nat.log2_self_le h0
  have ha : A ≤ 2^(k+1) := (Nat.lt_log2_self (n := A)).le
  have p : 28*A ≤ 2^(k+6) := by
    calc
      _ ≤ 28*2^(k+1) := Nat.mul_le_mul_left _ ha
      _ ≤ 2^(k+6) := by rw [show k+6=(k+1)+5 by omega, pow_add 2 (k+1) 5]; omega
  have b : 262144*(k+6) ≤ A := (postcritical_octave k hk).trans hkp
  have be : ((k+6:ℕ):ℝ) ≤ A/262144 := by
    have br : (262144:ℝ)*((k+6 : ℕ):ℝ) ≤ A := by exact_mod_cast b
    linarith
  calc
    _ ≤ (2:ℝ)^(k+6) := by exact_mod_cast p
    _ = (2:ℝ)^((k+6:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) be

private theorem merle_growth (n : ℕ) (hn : 335 ≤ n) :
    10^12 * n^5 ≤ 2^(n-18) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hz : 10*(n+1) ≤ 11*n := by omega
    have hz' := Nat.pow_le_pow_left hz 5
    have hg : (n+1)^5 ≤ 2*n^5 := by
      simp only [mul_pow] at hz'
      norm_num at hz'
      omega
    rw [show n+1-18 = (n-18)+1 by omega, pow_succ]
    calc
      _ ≤ 10^12*(2*n^5) := Nat.mul_le_mul_left _ hg
      _ = (10^12*n^5)*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem indexed_exponent (k : ℕ) (hk : 2^334 ≤ k) :
    (10:ℝ)^12 * (((Nat.log 2 k + 1 : ℕ) : ℝ)^5) ≤ k/131072 := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  let ν := Nat.log 2 k + 1
  have hν : 335 ≤ ν := by
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hk
    dsimp [ν]; omega
  have hk' : 2^(ν-1) ≤ k := by simpa [ν] using Nat.pow_log_le_self 2 hk0.ne'
  have hh : 131072*(10^12*ν^5) ≤ k := by
    calc
      _ ≤ 131072*2^(ν-18) := Nat.mul_le_mul_left _ (merle_growth ν hν)
      _ = 2^(ν-1) := by
        rw [show ν-1 = (ν-18) + 17 by omega, pow_add]
        ring
      _ ≤ _ := hk'
  have hhr : (131072:ℝ) * (10^12 * (ν:ℝ)^5) ≤ k := by exact_mod_cast hh
  change 10^12*(ν:ℝ)^5 ≤ (k:ℝ)/131072
  linarith

private theorem log_gap_le_twice {A k : ℕ}
    (hD : (3:ℝ)^k < (2:ℝ)^A)
    (htiny : ((2:ℝ)^A-3^k)/2^A < 1/2) :
    |A*Real.log 2-k*Real.log 3| ≤ 2*(((2:ℝ)^A-3^k)/2^A) := by
  let d : ℝ := ((2:ℝ)^A-3^k)/2^A
  change d < 1/2 at htiny
  change _ ≤ 2*d
  have L := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (2:ℝ)^A) (by positivity : 0 < (3:ℝ)^k))
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at L
  have lpos := Real.log_lt_log (by positivity) hD
  rw [Real.log_pow, Real.log_pow] at lpos
  rw [abs_of_nonneg (by linarith)]
  apply L.trans
  apply (sub_le_iff_le_add).2
  apply (div_le_iff₀ (by positivity : 0 < (3:ℝ)^k)).2
  have hd : d*(2:ℝ)^A = (2:ℝ)^A-(3:ℝ)^k := by
    dsimp [d]; field_simp
  have dp : 0 ≤ d := by dsimp [d]; positivity
  have hhalf : (2:ℝ)^A ≤ 2*(3:ℝ)^k := by
    have h := mul_le_mul_of_nonneg_right htiny.le (by positivity : 0 ≤ (2:ℝ)^A)
    linarith
  nlinarith only [hd, mul_nonneg dp (sub_nonneg.mpr hhalf)]

private theorem log_half_two : (1/2:ℝ) ≤ Real.log 2 := by
  convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
  norm_num

private theorem finite_log_gap (A k : ℕ) (hk : 0 < k) (ht : k < 2^24) :
    1/(2:ℝ)^29 ≤ |(A:ℝ)*Real.log 2-k*Real.log 3| := by
  obtain ⟨l2,h2⟩ := Logs23.log_two_bounds
  obtain ⟨l3,h3⟩ := Logs23.log_three_bounds
  push_cast at l3 h3
  have s1 : (85137581:ℝ)*Real.log 2-53715833*Real.log 3 ≤ -(1/(2:ℝ)^29) := by
    have h : (85137581:ℚ)*Logs23.L2hi-53715833*(Logs23.L2lo+Logs23.L32lo) ≤ -(1/2^29) := by decide +kernel
    have hr : ((85137581*Logs23.L2hi-53715833*(Logs23.L2lo+Logs23.L32lo):ℚ):ℝ) ≤ ((-(1/(2:ℚ)^29):ℚ):ℝ) := Rat.cast_le.mpr h
    push_cast at hr
    exact (sub_le_sub (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤85137581))
      (mul_le_mul_of_nonneg_left l3 (by norm_num : (0:ℝ)≤53715833))).trans hr
  have s2 : (0:ℝ) < 272500658*Real.log 2-171928773*Real.log 3 := by
    have h : (0:ℚ) < 272500658*Logs23.L2lo-171928773*(Logs23.L2hi+Logs23.L32hi) := by decide +kernel
    exact lt_of_lt_of_le (by exact_mod_cast h) (sub_le_sub
      (mul_le_mul_of_nonneg_left l2 (by norm_num : (0:ℝ)≤272500658))
      (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤171928773)))
  have hh := Logs23.gap_of_unimodular (p:=85137581) (q:=53715833) (p':=272500658) (q':=171928773)
    (by decide +kernel) (by norm_num; linarith only [s1]) (by norm_num; linarith only [s2])
    k (A:ℤ) hk (by omega)
  push_cast at hh
  rw [abs_of_neg (by linarith : (85137581:ℝ)*Real.log 2 -53715833*Real.log 3<0)] at hh
  linarith

/-- Applies to any physical denominator satisfying the four-cut bound. -/
theorem four_cut_exclusion (A k : ℕ) (hk0 : 2^20 ≤ k) (hD : (3:ℝ)^k < (2:ℝ)^A)
    (bound : ((2:ℝ)^A-3^k)/2^A ≤ 14*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A)) : False := by
  have hk : k ≤ A := by
    by_contra! h
    exact (not_le_of_gt hD) ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.le).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤3) k))
  have Apo : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  let d : ℝ := ((2:ℝ)^A - 3^k)/2^A
  have hy : 2*d ≤ 28*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A) := by
    dsimp only [d]; linarith only [bound]
  by_cases hlarge : 2^24 ≤ A
  · let U : ℝ := (2:ℝ)^(-(A:ℝ)/32768)
    have hr : (2:ℝ)^24 ≤ A := by exact_mod_cast hlarge
    have hup : 2*d ≤ U := by
      apply hy.trans
      calc
        _ ≤ (2:ℝ)^((A:ℝ)/262144)*(2:ℝ)^(-(1303/37197000:ℝ)*A) := by
          exact mul_le_mul_of_nonneg_right (absorb_prefactor A hlarge) (by positivity)
        _ ≤ U := by rw [←Real.rpow_add (by norm_num)]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
    have tiny : U < 1/(10:ℝ)^101 := by
      calc
        _ ≤ (2:ℝ)^(-(512:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2:ℝ)^512)⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
        _ < _ := by norm_num
    have hh : |A*Real.log 2-k*Real.log 3| ≤ U := (log_gap_le_twice hD (by change d < 1/2; linarith)).trans hup
    by_cases hklo : k < 2^334
    · have front : 2^334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
      have h := Logs23.bridge_gap_thm k (A:ℤ) (by omega) (hklo.trans_le front)
      push_cast at h
      exact (not_lt_of_ge ((Logs23.bridge_value_thm.trans h).trans hh)) tiny
    · have hbig := indexed_exponent k (by omega)
      have kr : (k:ℝ) ≤ A := by exact_mod_cast hk
      have ul : U < Real.exp (-(10^12*(((Nat.log 2 k+1:ℕ):ℝ)^5))) := by
        dsimp [U]; rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
        apply Real.exp_lt_exp.mpr
        nlinarith only [Apo,kr,hbig,mul_nonneg Apo.le (sub_nonneg.mpr log_half_two)]
      exact (not_lt_of_ge ((Logs23.two_log_lower_thm A k (by omega)).trans hh)) ul
  · have hpre : 3*k < 2*A := by
      by_contra! contra
      have h1 := pow_le_pow_right₀ (a:= (2:ℝ)) (by norm_num) contra
      have h2 := pow_le_pow_left₀ (a:= (2:ℝ)^3) (by norm_num) (by norm_num : (2:ℝ)^3 ≤ 3^2) k
      have to1 : ((2:ℝ)^A)^2 ≤ (2^3:ℝ)^k := by
        simpa only [←pow_mul, Nat.mul_comm 2 A] using h1
      have to2 : (2^3:ℝ)^k ≤ ((3:ℝ)^k)^2 := by
        simpa only [←pow_mul, Nat.mul_comm 2 k] using h2
      exact (not_le_of_gt (pow_lt_pow_left₀ hD (by positivity) (by decide : 2 ≠ 0))) (to1.trans to2)
    have hlow : 1572864 ≤ A := by omega
    have upper : 2*d < 1/(2:ℝ)^29 := by
      apply lt_of_le_of_lt hy
      by_cases ha : A < 2^21
      · have hr : (A:ℝ) < (2097152:ℝ) := by exact_mod_cast ha
        have lr : (1572864:ℝ) ≤ A := by exact_mod_cast hlow
        have ex : (2:ℝ)^(-(1303/37197000:ℝ)*A) ≤ ((2:ℝ)^55)⁻¹ := by
          rw [←Real.rpow_natCast, ←Real.rpow_neg (by norm_num)]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num); norm_num; linarith
        have b := mul_le_mul_of_nonneg_left ex (show (0:ℝ) ≤ 28*A by positivity)
        norm_num at b ⊢
        linarith
      · have hr : (A:ℝ) < (16777216:ℝ) := by exact_mod_cast (show A<2^24 by omega)
        have lr : (2:ℝ)^21 ≤ A := by exact_mod_cast (show 2^21 ≤ A by omega)
        have ex : (2:ℝ)^(-(1303/37197000:ℝ)*A) ≤ ((2:ℝ)^70)⁻¹ := by
          rw [←Real.rpow_natCast, ←Real.rpow_neg (by norm_num)]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num); norm_num; linarith
        have b := mul_le_mul_of_nonneg_left ex (show (0:ℝ) ≤ 28*A by positivity)
        norm_num at b ⊢
        linarith
    have hab := log_gap_le_twice hD (by change d < 1/2; linarith)
    exact (not_lt_of_ge (finite_log_gap A k (by omega) (by omega))) (hab.trans_lt upper)

/-- The directed Farey neighbor stays above the physical log slope for every
word of fewer than 2^20 odd letters. -/
private theorem short_relative_log (A k : ℕ) (hk : 0 < k) (hk' : k < 2^20)
    (hpos : (k:ℝ)*Real.log 3 < A*Real.log 2) :
    (k:ℝ)/(3*2^40) < A*Real.log 2-k*Real.log 3 := by
  obtain ⟨l2,h2⟩ := Logs23.log_two_bounds
  obtain ⟨l3,h3⟩ := Logs23.log_three_bounds
  push_cast at l3 h3
  have low : (16785921:ℝ)*Real.log 2 < 10590737*Real.log 3 := by
    have h : (16785921:ℚ)*Logs23.L2hi < 10590737*(Logs23.L2lo+Logs23.L32lo) := by decide +kernel
    have b : (((16785921:ℚ)*Logs23.L2hi:ℚ):ℝ) < ((10590737*(Logs23.L2lo+Logs23.L32lo):ℚ):ℝ) := by exact_mod_cast h
    push_cast at b
    linarith only [h2,l3,b]
  have up : (190537:ℝ)/(3*2^40) < 301994*Real.log 2-190537*Real.log 3 := by
    have h : (190537:ℚ)/(3*2^40) < 301994*Logs23.L2lo - 190537*(Logs23.L2hi+Logs23.L32hi) := by decide +kernel
    have b : (((190537:ℚ)/(3*2^40):ℚ):ℝ) < ((301994*Logs23.L2lo - 190537*(Logs23.L2hi+Logs23.L32hi):ℚ):ℝ) := Rat.cast_lt.mpr h
    push_cast at b
    linarith only [l2,h3,b]
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have hlow : 16785921*k < 10590737*A := by
    have prod : ((16785921:ℝ)*k)*Real.log 2 < (10590737*A)*Real.log 2 := by
      linarith only [mul_lt_mul_of_pos_right low kpos, mul_lt_mul_of_pos_left hpos (by norm_num : (0:ℝ)<10590737)]
    have hh := lt_of_mul_lt_mul_right prod (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    exact_mod_cast hh
  have hrat : 301994*k ≤ 190537*A := by
    by_contra! hf
    have h1 : 16785921*k + 1 ≤ 10590737*A := hlow
    have h2 : 190537*A + 1 ≤ 301994*k := hf
    have h1' := Nat.mul_le_mul_left 190537 h1
    have h2' := Nat.mul_le_mul_left 10590737 h2
    linarith only [h1',h2',hk']
  have hr : (301994:ℝ)*k ≤ 190537*A := by exact_mod_cast hrat
  linarith only [mul_lt_mul_of_pos_right up kpos, mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

open BinaryAlphabet
/-- A finite threshold on the odd states implies the needed odd-period floor. -/
theorem period_floor_of_phase_floor (w : List ℕ) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hfloor : ∀ i : Fin w.length, 2^40 ≤ phaseHeight w i) :
    2^20 ≤ w.length := by
  have wne : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have kpos := List.length_pos_iff.mpr wne
  by_contra! hsmall
  have hden : (3:ℕ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hpowers : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast hden
  have hlog := Real.log_lt_log (by positivity) hpowers
  rw [Real.log_pow,Real.log_pow] at hlog
  have low := short_relative_log w.sum w.length kpos hsmall hlog
  rw [CycleHarmonic.phase_log_identity w hd hi] at low
  have top : (∑ i : Fin w.length, Real.log (1+1/(3*(phaseHeight w i : ℝ)))) ≤
      ∑ _i : Fin w.length, (1:ℝ)/(3*2^40) := by
    apply Finset.sum_le_sum
    intro i _
    have fr : (2:ℝ)^40 ≤ phaseHeight w i := by exact_mod_cast hfloor i
    have ep : 0 < 1 + 1 / (3 * (phaseHeight w i:ℝ)) := by positivity
    have e := Real.log_le_sub_one_of_pos ep
    have f := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3*2^40) (mul_le_mul_of_nonneg_left fr (by norm_num : (0:ℝ)≤3))
    linarith only [e,f]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at top
  linarith only [top,low]

/-- This gives an alternative to importing an external period estimate. -/
theorem period_floor_of_low_converges (hcheck : CycleHeightGap.LowConverges (2^40))
    (w : List ℕ) (hp : ∀ a∈w, 0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hroot : cycleRoot w≠1) : 2^20 ≤ w.length :=
  period_floor_of_phase_floor w hd hi (fun i => (CyclePackingFrontier.nontrivial_phase_above hcheck w hp hd hi hroot i).le)

theorem four_cut_finite_residual (w : List ℕ) (hp : ∀ a∈w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hroot : cycleRoot w≠1)
    (bound : ((2:ℝ)^w.sum-3^w.length)/2^w.sum ≤
      14*(w.sum:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*w.sum)) :
    3631 ≤ w.length ∧ w.length < 2^20 ∧ w.sum ≤ 1661952 ∧
      ∃ i : Fin w.length, phaseHeight w i < 2^40 := by
  have hden : (3:ℝ)^w.length < 2^w.sum := by
    exact_mod_cast (show (3:ℕ)^w.length < 2^w.sum by exact_mod_cast sub_pos.mp hd)
  have klo : w.length < 2^20 := lt_of_not_ge (fun hh => four_cut_exclusion w.sum w.length hh hden bound)
  refine ⟨SuccessorPacking.nontrivial_length_ge_3631 w hp hd hi hroot, klo, ?_, ?_⟩
  · have h := SuccessorPacking.nontrivial_sum_ratio w hp hd hi hroot
    omega
  · by_contra! allhigh
    exact (not_le_of_gt klo) (period_floor_of_phase_floor w hd hi allhigh)

theorem four_stretch_uncovered_clock (A k e : ℕ) (hperiod : 2^20 ≤ k)
    (hden : (3:ℕ)^k < 2^A)
    (cut : 150*e ≤ A → ((2:ℝ)^A-3^k)/2^A ≤
      14*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A)) : A < 150*e := by
  by_contra! h
  exact four_cut_exclusion A k hperiod (by exact_mod_cast hden) (cut h)

theorem four_cut_exclusion_of_low_converges (hcheck : CycleHeightGap.LowConverges (2^40))
    (w : List ℕ) (hp : ∀ a∈w, 0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hroot : cycleRoot w≠1)
    (bound : ((2:ℝ)^w.sum-3^w.length)/2^w.sum ≤
      14*(w.sum:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*w.sum)) : False := by
  apply four_cut_exclusion w.sum w.length (period_floor_of_low_converges hcheck w hp hd hi hroot) _ bound
  exact_mod_cast (show (3:ℕ)^w.length < 2^w.sum by exact_mod_cast sub_pos.mp hd)

end CollatzConjecture.FourPeriodicCuts

#print axioms CollatzConjecture.FourPeriodicCuts.four_cut_exclusion

#print axioms CollatzConjecture.FourPeriodicCuts.four_cut_exclusion_of_low_converges

#print axioms CollatzConjecture.FourPeriodicCuts.four_cut_finite_residual
