import Mathlib
import Collatz.Community.Ledger.ThreeStretchDenominator
import Collatz.Community.Ledger.MerleTwoLogBound
import Collatz.Community.Ledger.SuccessorFrontier

/-! Unconditional exclusion of three repeated stretches with gaps of at most one fiftieth of the halving clock. The large-clock proof uses the Merle two-logarithm and finite-bridge theorems. The small-clock proof uses the successor-packing floor and two rational brackets for the logarithm ratio. -/


set_option maxRecDepth 8192
set_option exponentiation.threshold 512

namespace CollatzConjecture.ThreePeriodicCuts

private theorem postcritical_octave (k : ℕ) (hk : 17 ≤ k) :
    1024 * (k+3) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem absorb_prefactor (A : ℕ) (hA : 2^17 ≤ A) :
    4*(A:ℝ) ≤ (2:ℝ)^((A:ℝ)/1024) := by
  have h0 : A ≠ 0 := by omega
  let k := A.log2
  have hk : 17 ≤ k := (Nat.le_log2 h0).2 hA
  have hkp : 2^k ≤ A := Nat.log2_self_le h0
  have ha : A ≤ 2^(k+1) := (Nat.lt_log2_self (n := A)).le
  have p : 4*A ≤ 2^(k+3) := by
    calc
      _ ≤ 4*2^(k+1) := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  have b : 1024*(k+3) ≤ A := (postcritical_octave k hk).trans hkp
  have be : ((k+3:ℕ):ℝ) ≤ A/1024 := by
    have br : (1024:ℝ)*((k+3 : ℕ):ℝ) ≤ A := by exact_mod_cast b
    linarith
  calc
    _ ≤ (2:ℝ)^(k+3) := by exact_mod_cast p
    _ = (2:ℝ)^((k+3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) be

private theorem merle_growth (n : ℕ) (hn : 335 ≤ n) :
    10^12 * n^5 ≤ 2^(n-15) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hz : 10*(n+1) ≤ 11*n := by omega
    have hz' := Nat.pow_le_pow_left hz 5
    have hg : (n+1)^5 ≤ 2*n^5 := by
      simp only [mul_pow] at hz'
      norm_num at hz'
      omega
    rw [show n+1-15 = (n-15)+1 by omega, pow_succ]
    calc
      _ ≤ 10^12*(2*n^5) := Nat.mul_le_mul_left _ hg
      _ = (10^12*n^5)*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem indexed_exponent (k : ℕ) (hk : 2^334 ≤ k) :
    (10:ℝ)^12 * (((Nat.log 2 k + 1 : ℕ) : ℝ)^5) ≤ k/16384 := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  let ν := Nat.log 2 k + 1
  have hν : 335 ≤ ν := by
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hk
    dsimp [ν]; omega
  have hk' : 2^(ν-1) ≤ k := by simpa [ν] using Nat.pow_log_le_self 2 hk0.ne'
  have hh : 16384*(10^12*ν^5) ≤ k := by
    calc
      _ ≤ 16384*2^(ν-15) := Nat.mul_le_mul_left _ (merle_growth ν hν)
      _ = 2^(ν-1) := by
        rw [show ν-1 = (ν-15) + 14 by omega, pow_add]
        ring
      _ ≤ _ := hk'
  have hhr : (16384:ℝ) * (10^12 * (ν:ℝ)^5) ≤ k := by exact_mod_cast hh
  change 10^12*(ν:ℝ)^5 ≤ (k:ℝ)/16384
  linarith

private theorem letter_bits_merle (e : ℕ) : (3:ℝ)^e ≤ (2:ℝ)^((8/5:ℝ)*e) := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^5) (y:=(2:ℝ)^8)
    (by positivity) (by norm_num)
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    Nat.cast_ofNat, mul_one] at h
  have hb : (3:ℝ) ≤ (2:ℝ)^(8/5:ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mp (by linarith)
  rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) hb _

private theorem merle_clock_from_bounds (A k e : ℕ) (hA : 2^17 ≤ A)
    (hk : k ≤ A) (hD : (3:ℝ)^k < (2:ℝ)^A)
    (hbound : ((2:ℝ)^A-3^k)/2^A ≤ 2*(A:ℝ)*3^e*(2:ℝ)^(-(215/5832:ℝ)*A))
    (hsmall : k < 2^334 → 1 / (10:ℝ)^101 ≤ |A*Real.log 2-k*Real.log 3|)
    (hbig : 2^334 ≤ k → Real.exp (-(10^12*(((Nat.log 2 k+1:ℕ):ℝ)^5))) ≤
        |A*Real.log 2-k*Real.log 3|) : A < 50*e := by
  by_contra! he
  have Ar : (2:ℝ)^17 ≤ A := by exact_mod_cast hA
  have Apo : (0:ℝ) < A := by linarith
  have er : 50*(e:ℝ) ≤ A := by exact_mod_cast he
  let d : ℝ := ((2:ℝ)^A-3^k)/2^A
  let U : ℝ := (2:ℝ)^(-(3/1024:ℝ)*A)
  have hexp : (A:ℝ)/1024+(8/5)*e+(-(215/5832)*A) ≤ -(3/1024)*A := by linarith
  have hup : 2*d ≤ U := by
    calc
      _ ≤ 2*(2*(A:ℝ)*3^e*(2:ℝ)^(-(215/5832:ℝ)*A)) :=
        mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = (4*(A:ℝ))*3^e*(2:ℝ)^(-(215/5832:ℝ)*A) := by ring
      _ ≤ (2:ℝ)^((A:ℝ)/1024)*(2:ℝ)^((8/5:ℝ)*e)*(2:ℝ)^(-(215/5832:ℝ)*A) := by
        gcongr
        · exact absorb_prefactor A hA
        · exact letter_bits_merle e
      _ = (2:ℝ)^((A:ℝ)/1024+(8/5)*e+(-(215/5832)*A)) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_add (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have tiny : U < 1/(10:ℝ)^101 := by
    calc
      U ≤ (2:ℝ)^(-(384:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2:ℝ)^384)⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
      _ < _ := by norm_num
  have dlt : d < 1/2 := by
    have : 1/(10:ℝ)^101 < 1 := by norm_num
    linarith
  have L := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (2:ℝ)^A) (by positivity : 0 < (3:ℝ)^k))
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at L
  have lpos := Real.log_lt_log (by positivity) hD
  rw [Real.log_pow, Real.log_pow] at lpos
  have hab : |A*Real.log 2-k*Real.log 3| ≤ 2*d := by
    rw [abs_of_nonneg (by linarith)]
    apply L.trans
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ (by positivity : 0 < (3:ℝ)^k)).2
    have hd : d*(2:ℝ)^A = (2:ℝ)^A-(3:ℝ)^k := by
      dsimp [d]; field_simp
    have dp : 0 ≤ d := by dsimp [d]; positivity
    have hhalf : (2:ℝ)^A ≤ 2*(3:ℝ)^k := by
      have h := mul_le_mul_of_nonneg_right dlt.le (by positivity : 0 ≤ (2:ℝ)^A)
      linarith
    nlinarith only [hd, mul_nonneg dp (sub_nonneg.mpr hhalf)]
  by_cases h : k < 2^334
  · exact (not_lt_of_ge ((hsmall h).trans (hab.trans hup))) tiny
  · have ht := le_of_not_gt h
    have l2 : (1/2:ℝ) ≤ Real.log 2 := by
      have h' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
      rw [Real.log_inv] at h'
      norm_num at h' ⊢
      linarith
    have kr : (k:ℝ) ≤ A := by exact_mod_cast hk
    have huge := indexed_exponent k ht
    have ul : U < Real.exp (-(10^12*(((Nat.log 2 k+1:ℕ):ℝ)^5))) := by
      dsimp [U]; rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply Real.exp_lt_exp.mpr
      nlinarith only [Apo,kr,huge,mul_nonneg Apo.le (sub_nonneg.mpr l2)]
    exact (not_lt_of_ge ((hbig ht).trans (hab.trans hup))) ul

end CollatzConjecture.ThreePeriodicCuts
namespace CollatzConjecture.ThreePeriodicCuts

/-- The relative denominator estimate alone forces a gap of more than one
fiftieth of the halving clock above the stated size. The small and large
two-logarithm inequalities are discharged by Merle's formal proofs. -/
theorem merle_forces_uncovered_clock (A k e : ℕ) (hA : 2^17 ≤ A)
    (hD : (3:ℝ)^k < (2:ℝ)^A)
    (hbound : ((2:ℝ)^A-3^k)/2^A ≤ 2*(A:ℝ)*3^e*(2:ℝ)^(-(215/5832:ℝ)*A)) :
    A < 50*e := by
  have hk : k ≤ A := by
    by_contra! h
    exact (not_le_of_gt hD) ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.le).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤3) k))
  apply merle_clock_from_bounds A k e hA hk hD hbound
  · intro hlow
    by_cases hk0 : 0 < k
    · have frontier : 2^334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
      have h := Logs23.bridge_gap_thm k (A:ℤ) hk0 (hlow.trans_le frontier)
      push_cast at h
      exact Logs23.bridge_value_thm.trans h
    · have hkz : k=0 := by omega
      subst k
      have log2lb : (1/2:ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
        rw [Real.log_inv] at h
        norm_num at h ⊢
        linarith
      have Ap : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
      have a := mul_le_mul_of_nonneg_left log2lb (Nat.cast_nonneg A)
      simp only [Nat.cast_zero,zero_mul,sub_zero,abs_of_nonneg (mul_nonneg
        (Nat.cast_nonneg A) (Real.log_nonneg (by norm_num : (1:ℝ)≤2)))]
      have : (1:ℝ)/10^101 ≤ 1/2 := by norm_num
      linarith
  · exact Logs23.two_log_lower_thm A k

end CollatzConjecture.ThreePeriodicCuts



namespace CollatzConjecture.ThreePeriodicCuts

private noncomputable abbrev gamma := Real.logb 2 3

private theorem below_gamma {p q : ℕ} (h : (2:ℕ)^p < 3^q) : (p:ℝ) < q * gamma := by
  have h' : (2:ℝ)^p < 3^q := by exact_mod_cast h
  have hh := Real.logb_lt_logb (b:=2) (by norm_num) (by positivity) h'
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] using hh

private theorem above_gamma {p q : ℕ} (h : (3:ℕ)^q < 2^p) : (q:ℝ)*gamma < p := by
  have h' : (3:ℝ)^q < 2^p := by exact_mod_cast h
  have hh := Real.logb_lt_logb (b:=2) (by norm_num) (by positivity) h'
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] using hh

/-- The integer qA-pk is positive, so it is at least one. -/
private theorem gap_from_integer_cut {A k p q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hpos : (k:ℝ)*gamma < A) (hlo : (p:ℝ) < q*gamma)
    (hwidth : (2:ℝ) * (q*gamma-p) * k < 1) :
    1 < (2:ℝ)*q*((A:ℝ)-k*gamma) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hreal : (p:ℝ)*k < q*A := by
    nlinarith only [mul_lt_mul_of_pos_right hlo hk', mul_lt_mul_of_pos_left hpos hq']
  have hint : p*k < q*A := by exact_mod_cast hreal
  have hstep : p*k+1 ≤ q*A := hint
  have hstep' : (p:ℝ)*k+1 ≤ q*A := by exact_mod_cast hstep
  linarith only [hwidth, hstep']

private theorem relative_gap_lower (A k : ℕ) (c : ℝ) (hc : c < 1)
    (hd : 2*c < (1-c)*((A:ℝ)-k*gamma))
    (hpos : 0 ≤ (A:ℝ)-k*gamma) :
    c < ((2:ℝ)^A - 3^k)/2^A := by
  let t : ℝ := (A:ℝ)-k*gamma
  have hlog : (1/2:ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have ht : t/2 ≤ Real.log 2 * t := by
    change ((A:ℝ)-k*gamma)/2 ≤ Real.log 2 * ((A:ℝ)-k*gamma)
    linarith only [mul_le_mul_of_nonneg_right hlog hpos]
  have he := Real.add_one_le_exp (Real.log 2 * t)
  rw [←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at he
  have hra : (2:ℝ)^t = (2:ℝ)^A / 3^k := by
    have hp : (2:ℝ)^((k:ℝ)*gamma) = (3:ℝ)^k := by
      change (2:ℝ)^((k:ℝ)*Real.logb 2 3) = _
      rw [←Real.logb_pow, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [show t = (A:ℝ)-k*gamma by rfl, Real.rpow_sub (by norm_num), hp, Real.rpow_natCast]
  rw [hra] at he
  have ht' : 1 + t/2 ≤ (2:ℝ)^A / 3^k := by linarith only [ht, he]
  have hc' : 0 ≤ 1-c := by linarith
  have hlo : 1 < (1-c)*((2:ℝ)^A/3^k) := by
    have hl := mul_le_mul_of_nonneg_left ht' hc'
    change 2*c < (1-c)*t at hd
    linarith only [hl, hd]
  rw [←mul_div_assoc] at hlo
  have h := (lt_div_iff₀ (by positivity : (0:ℝ)<3^k)).mp hlo
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [h]

private theorem denominator_ratio_upper (A k e : ℕ) (he : 50*e ≤ A)
    (bound : ((2:ℝ)^A-3^k)/2^A ≤
      2*(A:ℝ)*3^e*(2:ℝ)^(-(215/5832:ℝ)*A)) :
    ((2:ℝ)^A-3^k)/2^A ≤ 2*(A:ℝ)*(2:ℝ)^(-(A:ℝ)/206) := by
  have hgamma := above_gamma (p:=8) (q:=5) (by decide)
  have hg : (5:ℝ)*gamma < 8 := by simpa using hgamma
  have h3 : (3:ℝ)^e ≤ (2:ℝ)^((8/5:ℝ)*e) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp
    rw [Real.logb_pow]
    change (e:ℝ)*gamma ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hg.le (Nat.cast_nonneg e)]
  have he' : (50:ℝ)*e ≤ A := by exact_mod_cast he
  have hpower : (8/5:ℝ)*e + (-(215/5832:ℝ)*A) ≤ -(A:ℝ)/206 := by
    linarith only [he', (Nat.cast_nonneg A : (0:ℝ) ≤ A)]
  calc
    _ ≤ 2*(A:ℝ)*3^e*(2:ℝ)^(-(215/5832:ℝ)*A) := bound
    _ ≤ 2*(A:ℝ)*((2:ℝ)^((8/5:ℝ)*e)*(2:ℝ)^(-(215/5832:ℝ)*A)) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpower) (by positivity)

private theorem neg_power_bound (A t : ℕ) (ht : (t:ℝ) ≤ A/206) :
    (2:ℝ)^(-(A:ℝ)/206) ≤ 1/(2:ℝ)^t := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show -(A:ℝ)/206 ≤ -(t:ℝ) by linarith)
  simpa only [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast, one_div] using h

set_option exponentiation.threshold 1000000 in
/-- A three-stretch relative denominator estimate forces more than one fiftieth
of the halvings into the gaps throughout the finite clock range. -/
theorem three_stretch_gap_small_clock (A k e : ℕ) (hA : A < 131072) (hk : 3631 ≤ k)
    (hcycle : (3:ℕ)^k < 2^A)
    (bound : ((2:ℝ)^A-3^k)/2^A ≤ 2*(A:ℝ)*3^e*(2:ℝ)^(-(215/5832:ℝ)*A)) :
    A < 50*e := by
  by_contra! he
  have upper := denominator_ratio_upper A k e he bound
  have hp := above_gamma hcycle
  have h3 : (3:ℝ) < 2*gamma := by
    simpa using below_gamma (p:=3) (q:=2) (by decide)
  have hk' : (3631:ℝ) ≤ k := by exact_mod_cast hk
  have ha' : (A:ℝ) < 131072 := by exact_mod_cast hA
  have hkg := mul_lt_mul_of_pos_right h3 (show (0:ℝ)<k by linarith)
  have hδ : 0 ≤ (A:ℝ)-k*gamma := by linarith only [hp]
  by_cases small : A < 8192
  · have hs : (A:ℝ) < 8192 := by exact_mod_cast small
    have lo : (1054:ℝ) < 665*gamma := by
      simpa using below_gamma (p:=1054) (q:=665) (by decide +kernel)
    have hi : (15601:ℝ)*gamma < 24727 := by
      simpa using above_gamma (p:=24727) (q:=15601) (by decide +kernel)
    have width : (2:ℝ)*(665*gamma-1054)*k < 1 := by
      nlinarith only [mul_lt_mul_of_pos_right hi (show (0:ℝ)<k by linarith), hkg, hs, hp]
    have close := gap_from_integer_cut (p:=1054) (q:=665) (k:=k) (A:=A)
      (by omega) (by decide) hp (by simpa using lo) (by simpa using width)
    have low := relative_gap_lower A k (1/4096) (by norm_num) (by norm_num at close ⊢; linarith) hδ
    have hb := neg_power_bound A 26 (by norm_num; nlinarith only [hkg, hk', hp])
    have top := upper.trans (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(A:ℝ) by positivity))
    norm_num at top
    linarith
  · have lo : (176251:ℝ) < 111202*gamma := by
      simpa using below_gamma (p:=176251) (q:=111202) (by decide +kernel)
    have hi : (190537:ℝ)*gamma < 301994 := by
      simpa using above_gamma (p:=301994) (q:=190537) (by decide +kernel)
    have width : (2:ℝ)*(111202*gamma-176251)*k < 1 := by
      nlinarith only [mul_lt_mul_of_pos_right hi (show (0:ℝ)<k by linarith), hkg, ha', hp]
    have close := gap_from_integer_cut (p:=176251) (q:=111202) (k:=k) (A:=A)
      (by omega) (by decide) hp (by simpa using lo) (by simpa using width)
    have low := relative_gap_lower A k (1/2097152) (by norm_num) (by norm_num at close ⊢; linarith) hδ
    have hs : (8192:ℝ) ≤ A := by exact_mod_cast (show 8192 ≤ A by omega)
    have hb := neg_power_bound A 39 (by norm_num; linarith)
    have top := upper.trans (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(A:ℝ) by positivity))
    norm_num at top
    linarith

end CollatzConjecture.ThreePeriodicCuts



namespace CollatzConjecture.ThreeStretchPhysical
open TwoBlockWords Function

/-- An actual orbit of least odd period greater than one meets the hypotheses
of the unconditional kernel-verified successor-packing period floor. -/
theorem physical_odd_period_ge_3631 (x k : ℕ) (hx : Odd x)
    (hperiod : minimalPeriod oddStep x = k) (hk : 1 < k) : 3631 ≤ k := by
  have hcl : oddStep^[k] x = x := hperiod ▸ isPeriodicPt_minimalPeriod oddStep x
  have ha := oddWord_affine x k
  rw [hcl] at ha
  have hnon : oddWord x k ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp only [oddWord_length, List.length_nil] at h
    omega
  have hroot := cycleRoot_of_affineWord hnon ha
  have hden : (cycleRoot (oddWord x k)).den = 1 := by simp [hroot]
  have hx1 : x ≠ 1 := by
    intro he
    have hfix : IsPeriodicPt oddStep 1 1 := by
      change 4 / 2^((2^2 : ℕ).factorization 2) = 1
      rw [Nat.factorization_pow_self Nat.prime_two]
      decide
    have hf := hfix.minimalPeriod_le (by decide : 0 < 1)
    rw [he] at hperiod
    omega
  have hne : cycleRoot (oddWord x k) ≠ 1 := by rw [hroot]; exact_mod_cast hx1
  simpa only [oddWord_length] using SuccessorPacking.nontrivial_length_ge_3631
    (oddWord x k) (oddWord_positive x k hx) (cycleDenominator_pos_of_affineWord hnon ha) hden hne

/-- The word shape by itself discharges the nontriviality requirement. -/
theorem physical_three_stretches_period_ge_3631 (x k m n h : ℕ) (u v w a b c : List ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k) (hu : u ≠ []) (hm : 3 ≤ m)
    (hw : oddWord x k = blockPow u m ++ a ++ blockPow v n ++ b ++ blockPow w h ++ c) :
    3631 ≤ k := by
  apply physical_odd_period_ge_3631 x k hx hp
  have hl := List.length_pos_iff.mpr hu
  have h := congrArg List.length hw
  simp only [oddWord_length, List.length_append, length_blockPow] at h
  have h3 := Nat.mul_le_mul_right u.length hm
  omega
end CollatzConjecture.ThreeStretchPhysical


namespace CollatzConjecture.ThreePeriodicCuts

open Function TwoBlockWords ThreeStretchPhysical ThreeStretchWords

/-- In any least-period positive odd Syracuse cycle, three repeated valuation
templates (at least three copies each) leave strictly more than one fiftieth
of the halving clock outside their copies. Any of the three gaps can be empty. -/
theorem uncovered_halvings_of_three_stretches
    (x k : ℕ) (u v w a b c : List ℕ) (m n h : ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = periodWord u v w a b c m n h) :
    (oddWord x k).sum < 50 * (a.sum + b.sum + c.sum) := by
  let A := (oddWord x k).sum
  have bound := physical_denominator_ratio_of_three_stretches x k u v w a b c m n h
    hx hp hu hv hw hm hn hh hword
  obtain ⟨hd, _, _, _⟩ := physical_three_rotated_bounds x k m n h u v w a b c
    hx hp hu hv hw hm hn hh hword
  have hz : (3 : ℤ)^k < 2^A := by
    simpa only [cycleDenominator, oddWord_length, sub_pos] using hd
  by_cases hA : 2^17 ≤ A
  · exact merle_forces_uncovered_clock A k _ hA (by exact_mod_cast hz) bound
  · have hk := physical_three_stretches_period_ge_3631 x k m n h u v w a b c hx hp hu hm hword
    apply three_stretch_gap_small_clock A k _ (lt_of_not_ge hA) hk _ bound
    exact_mod_cast hz

end CollatzConjecture.ThreePeriodicCuts


#print axioms CollatzConjecture.ThreePeriodicCuts.uncovered_halvings_of_three_stretches
