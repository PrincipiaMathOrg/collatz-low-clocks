import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.PhaseCorrection
import Collatz.Community.Ledger.ConditionalLabelSeparation

/-!
# Phase control through an actual first low landing

Supporting file for the existing dyadic task lean-9f78b27ca70b.
All trajectory estimates are unconditional. A first-passage distribution
theorem, wherever needed for asymptotics, is an explicit hypothesis.
-/

namespace CollatzConjecture.PostlandingPhaseRetention

open Function Finset
open scoped BigOperators

def FirstLow (R n h : ℕ) : Prop :=
  shortcutStep^[h] n ≤ R ∧ ∀ i < h, R < shortcutStep^[i] n

theorem step_half (n : ℕ) : n ≤ 2 * shortcutStep n := by
  by_cases he : Even n
  · simp only [shortcutStep, ite_eq_left he]
    rw [Nat.even_iff] at he
    omega
  · simp only [shortcutStep, ite_eq_right he]
    rw [Nat.even_iff] at he
    omega

theorem iterate_half (j n : ℕ) : n ≤ 2^j * shortcutStep^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', pow_succ]
    have hs := Nat.mul_le_mul_left (2^j) (step_half (shortcutStep^[j] n))
    nlinarith

theorem iterate_pos {n : ℕ} (hn : 0 < n) (j : ℕ) :
    0 < shortcutStep^[j] n := by
  have := iterate_half j n
  by_contra! hz
  simp only [Nat.le_zero] at hz
  rw [hz, mul_zero] at this
  omega

theorem firstLow_half {R n h : ℕ} (hn : R < n) (hh : FirstLow R n h) :
    R < 2 * shortcutStep^[h] n := by
  cases h with
  | zero => simp only [FirstLow, iterate_zero_apply] at hh; omega
  | succ h =>
    have hp := hh.2 h (Nat.lt_succ_self h)
    have hs := step_half (shortcutStep^[h] n)
    rw [iterate_succ_apply']
    omega

theorem postlanding_height {R n h : ℕ} (hn : R < n) (hh : FirstLow R n h)
    (j : ℕ) : R < 2^(j+1) * shortcutStep^[h+j] n := by
  have hs := iterate_half j (shortcutStep^[h] n)
  have hf := firstLow_half hn hh
  rw [Nat.add_comm h j, iterate_add_apply]
  rw [pow_succ]
  nlinarith

def factor (n : ℕ) : ℚ := if Even n then 1 else 1 + 1 / (3 * (n : ℚ))

def correctionProduct (t n : ℕ) : ℚ :=
  ∏ i ∈ range t, factor (shortcutStep^[i] n)

theorem factor_one_le (n : ℕ) : 1 ≤ factor n := by
  unfold factor
  split_ifs
  · exact le_rfl
  · have : (0 : ℚ) ≤ 1 / (3 * (n : ℚ)) := by positivity
    linarith

theorem correctionProduct_one_le (t n : ℕ) : 1 ≤ correctionProduct t n := by
  exact one_le_prod₀ (fun i _ => factor_one_le _)

private theorem step_product {n : ℕ} (hn : 0 < n) :
    2 * (shortcutStep n : ℚ) =
      (if Even n then (1 : ℚ) else 3) * n * factor n := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases he : Even n
  · have hs : 2 * shortcutStep n = n := by
      simp only [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    simp only [factor, ite_eq_left he, one_mul, mul_one]
    exact_mod_cast hs
  · have hs : 2 * shortcutStep n = 3*n+1 := by
      simp only [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega
    have hsq : 2 * (shortcutStep n : ℚ) = 3*n+1 := by exact_mod_cast hs
    simp only [factor, ite_eq_right he]
    rw [hsq]
    field_simp

theorem rational_product_identity {n : ℕ} (hn : 0 < n) (t : ℕ) :
    2^t * (shortcutStep^[t] n : ℚ) =
      3^(shortcutOddCount t n) * n * correctionProduct t n := by
  induction t generalizing n with
  | zero => simp [shortcutOddCount, correctionProduct]
  | succ t ih =>
    have hn' : 0 < shortcutStep n := by simpa using iterate_pos hn 1
    have hi := ih hn'
    have hs := step_product hn
    have hp : correctionProduct (t+1) n =
        correctionProduct t (shortcutStep n) * factor n := by
      simp only [correctionProduct, prod_range_succ', iterate_zero_apply,
        iterate_succ_apply]
    rw [iterate_succ_apply, shortcutOddCount, hp, pow_succ]
    by_cases he : Even n
    · simp only [ite_eq_left he, add_zero] at hs ⊢
      calc
        _ = 2 * (2^t * (shortcutStep^[t] (shortcutStep n) : ℚ)) := by ring
        _ = 2 * (3^shortcutOddCount t (shortcutStep n) *
            (shortcutStep n : ℚ) * correctionProduct t (shortcutStep n)) := by rw [hi]
        _ = _ := by
          linear_combination ((3 : ℚ)^shortcutOddCount t (shortcutStep n) * correctionProduct t (shortcutStep n)) * hs
    · simp only [ite_eq_right he, pow_succ] at hs ⊢
      calc
        _ = 2 * (2^t * (shortcutStep^[t] (shortcutStep n) : ℚ)) := by ring
        _ = 2 * (3^shortcutOddCount t (shortcutStep n) *
            (shortcutStep n : ℚ) * correctionProduct t (shortcutStep n)) := by rw [hi]
        _ = _ := by
          linear_combination ((3 : ℚ)^shortcutOddCount t (shortcutStep n) * correctionProduct t (shortcutStep n)) * hs

theorem factor_le_of_floor {n R : ℕ} (hR : 0 < R) (hn : R < n) :
    factor n ≤ 1 + 1 / (3 * (R : ℚ)) := by
  unfold factor
  split_ifs
  · have : (0 : ℚ) ≤ 1 / (3 * (R : ℚ)) := by positivity
    linarith
  · have hRq : (0 : ℚ) < R := by exact_mod_cast hR
    have hnq : (R : ℚ) < n := by exact_mod_cast hn
    gcongr

theorem factor_le_postlanding {R n h : ℕ} (hR : 0 < R) (hn : R < n)
    (hh : FirstLow R n h) (j : ℕ) :
    factor (shortcutStep^[h+j] n) ≤ 1 + 2^(j+1) / (3 * (R : ℚ)) := by
  have hheight := postlanding_height hn hh j
  have hRq : (0 : ℚ) < R := by exact_mod_cast hR
  have hpos : (0 : ℚ) < shortcutStep^[h+j] n := by
    exact_mod_cast iterate_pos (lt_trans hR hn) _
  have hq : (R : ℚ) < 2^(j+1) * (shortcutStep^[h+j] n : ℚ) := by
    exact_mod_cast hheight
  unfold factor
  split_ifs
  · have : (0 : ℚ) ≤ 2^(j+1) / (3 * (R : ℚ)) := by positivity
    linarith
  · have hrec : 1 / (3 * (shortcutStep^[h+j] n : ℚ)) ≤
        2^(j+1) / (3 * (R : ℚ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    linarith

theorem rational_product_bound {R n h : ℕ} (hR : 0 < R) (hn : R < n)
    (hh : FirstLow R n h) (j : ℕ) :
    correctionProduct (h+j) n ≤
      (1 + 1 / (3 * (R : ℚ)))^h *
        ∏ i ∈ range j, (1 + 2^(i+1) / (3 * (R : ℚ))) := by
  unfold correctionProduct
  rw [prod_range_add]
  apply mul_le_mul
  · calc
      (∏ i ∈ range h, factor (shortcutStep^[i] n)) ≤
          ∏ _i ∈ range h, (1 + 1 / (3 * (R : ℚ))) := by
        apply prod_le_prod₀
        · intro i _; exact le_trans (by norm_num : (0 : ℚ) ≤ 1) (factor_one_le _)
        · intro i hi; exact factor_le_of_floor hR (hh.2 i (mem_range.mp hi))
      _ = _ := by simp
  · apply prod_le_prod₀
    · intro i _; exact le_trans (by norm_num : (0 : ℚ) ≤ 1) (factor_one_le _)
    · intro i _; exact factor_le_postlanding hR hn hh i
  · exact prod_nonneg (fun i _ => le_trans (by norm_num : (0 : ℚ) ≤ 1) (factor_one_le _))
  · positivity

noncomputable def correction (t n : ℕ) : ℝ :=
  ∑ i ∈ range t, shortcutLogCorrection (shortcutStep^[i] n)

theorem correction_nonneg (t n : ℕ) : 0 ≤ correction t n :=
  sum_nonneg fun _ _ => shortcutLogCorrection_nonneg _

theorem correction_mono {t u n : ℕ} (htu : t ≤ u) :
    correction t n ≤ correction u n := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono htu)
    (fun i _ _ => shortcutLogCorrection_nonneg _)

private theorem geometric_sum (j : ℕ) :
    (∑ i ∈ range j, (2 : ℝ)^(i+1)) = 2 * (2^j-1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem correction_bound {R n h : ℕ} (hR : 0 < R) (hn : R < n)
    (hh : FirstLow R n h) (j : ℕ) :
    correction (h+j) n ≤ ((h : ℝ) + 2 * (2^j-1)) / (3*R) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hpre (i : ℕ) (hi : i < h) :
      shortcutLogCorrection (shortcutStep^[i] n) ≤ 1 / (3 * (R : ℝ)) := by
    have hheight : (R : ℝ) < shortcutStep^[i] n := by exact_mod_cast hh.2 i hi
    exact (shortcutLogCorrection_le _).trans (by gcongr)
  have hpost (i : ℕ) : shortcutLogCorrection (shortcutStep^[h+i] n) ≤
      (2 : ℝ)^(i+1) / (3*R) := by
    have hheight : (R : ℝ) < 2^(i+1) * (shortcutStep^[h+i] n : ℝ) := by
      exact_mod_cast postlanding_height hn hh i
    have hpos : (0 : ℝ) < shortcutStep^[h+i] n := by
      exact_mod_cast iterate_pos (lt_trans hR hn) _
    apply (shortcutLogCorrection_le _).trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  unfold correction
  rw [sum_range_add]
  calc
    _ ≤ (∑ _i ∈ range h, (1 : ℝ) / (3*R)) +
        ∑ i ∈ range j, (2 : ℝ)^(i+1) / (3*R) := by
      exact add_le_add (sum_le_sum fun i hi => hpre i (mem_range.mp hi))
        (sum_le_sum fun i _ => hpost i)
    _ = _ := by simp only [← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
                rw [geometric_sum]; ring

theorem simultaneous_correction_bound {R n h K s : ℕ}
    (hR : 0 < R) (hn : R < n) (hh : FirstLow R n h) (hK : h ≤ K)
    {t : ℕ} (ht : t ≤ h+s) :
    0 ≤ correction t n ∧
      correction t n ≤ ((K : ℝ) + 2 * (2^s-1)) / (3*R) := by
  refine ⟨correction_nonneg _ _, (correction_mono ht).trans ?_⟩
  apply (correction_bound hR hn hh s).trans
  have hKr : (h : ℝ) ≤ K := by exact_mod_cast hK
  gcongr

theorem log_product (t n : ℕ) :
    Real.log (correctionProduct t n : ℝ) = correction t n := by
  have hf (m : ℕ) : (0 : ℝ) < (factor m : ℝ) := by
    have h := factor_one_le m
    have : (1 : ℝ) ≤ (factor m : ℝ) := by exact_mod_cast h
    linarith
  have hcast : (correctionProduct t n : ℝ) =
      ∏ i ∈ range t, (factor (shortcutStep^[i] n) : ℝ) := by
    simp [correctionProduct]
  rw [hcast, Real.log_prod (fun i _ => (hf _).ne')]
  apply sum_congr rfl
  intro i _
  unfold factor shortcutLogCorrection
  split_ifs <;> simp

theorem log_trajectory {n : ℕ} (hn : 0 < n) (t : ℕ) :
    Real.log (shortcutStep^[t] n : ℝ) = Real.log (n : ℝ) +
      (shortcutOddCount t n : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2 +
        correction t n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxR : (0 : ℝ) < shortcutStep^[t] n := by exact_mod_cast iterate_pos hn t
  have hprod : (0 : ℝ) < (correctionProduct t n : ℝ) := by
    have h := correctionProduct_one_le t n
    have : (1 : ℝ) ≤ (correctionProduct t n : ℝ) := by exact_mod_cast h
    linarith
  have hp : (2 : ℝ)^t * (shortcutStep^[t] n : ℝ) =
      3^shortcutOddCount t n * (n : ℝ) * (correctionProduct t n : ℝ) := by
    exact_mod_cast rational_product_identity hn t
  have hl := congrArg Real.log hp
  rw [Real.log_mul (by positivity) hxR.ne',
    Real.log_mul (by positivity) hprod.ne',
    Real.log_mul (by positivity) hnR.ne', Real.log_pow, Real.log_pow, log_product] at hl
  linarith

noncomputable def phase (q : ℕ) (n : ℕ) : ℝ :=
  q * Real.log n / Real.log 2

noncomputable def phaseError (q K R s : ℕ) (eta : ℝ) : ℝ :=
  (K+s) * eta + q * ((K : ℝ) + 2*(2^s-1)) / (3*R*Real.log 2)

theorem simultaneous_phase {R n h K s q : ℕ} {r : ℤ} {eta : ℝ}
    (hR : 0 < R) (hn : R < n) (hh : FirstLow R n h) (hK : h ≤ K)
    (heta : |(q : ℝ) * Real.log 3 / Real.log 2 - r| ≤ eta)
    {t : ℕ} (ht : t ≤ h+s) :
    ∃ z : ℤ, |phase q (shortcutStep^[t] n) - phase q n - z| ≤
      phaseError q K R s eta := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcor := simultaneous_correction_bound hR hn hh hK ht
  have hlog := log_trajectory (lt_trans hR hn) t
  have ha := shortcutOddCount_le t n
  have haR : (shortcutOddCount t n : ℝ) ≤ K+s := by exact_mod_cast (by omega : shortcutOddCount t n ≤ K+s)
  have heta0 : 0 ≤ eta := (abs_nonneg _).trans heta
  refine ⟨(shortcutOddCount t n : ℤ)*r - (q : ℤ)*t, ?_⟩
  have hid : phase q (shortcutStep^[t] n) - phase q n -
      ((shortcutOddCount t n : ℤ)*r - (q : ℤ)*t : ℤ) =
      (shortcutOddCount t n : ℝ) * ((q : ℝ)*Real.log 3 / Real.log 2-r) +
        q * correction t n / Real.log 2 := by
    simp only [phase, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [hlog]
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ |(shortcutOddCount t n : ℝ) * ((q : ℝ)*Real.log 3 / Real.log 2-r)| +
        |q * correction t n / Real.log 2| := abs_add_le _ _
    _ = (shortcutOddCount t n : ℝ) * |(q : ℝ)*Real.log 3 / Real.log 2-r| +
        q * correction t n / Real.log 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (shortcutOddCount t n)),
        abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg q) hcor.1) hl2.le)]
    _ ≤ (K+s : ℝ)*eta + q * (((K : ℝ)+2*(2^s-1))/(3*R)) / Real.log 2 := by
      gcongr
      exact hcor.2
    _ = _ := by unfold phaseError; ring

noncomputable def phaseLabel (M q n : ℕ) : ZMod M :=
  (⌊(M : ℝ) * phase q n⌋ : ℤ)

def Away (M : ℕ) (E x : ℝ) : Prop :=
  ∀ b : ℤ, (M : ℝ)*E < |(M : ℝ)*x-b|

private theorem floor_stable {x y E : ℝ} (hxy : |y-x| ≤ E)
    (haway : ∀ b : ℤ, E < |x-b|) : ⌊y⌋ = ⌊x⌋ := by
  have hlo := haway ⌊x⌋
  have hhi := haway (⌊x⌋+1)
  have hfloor := Int.floor_le x
  have hceil := Int.lt_floor_add_one x
  rw [abs_of_nonneg (by linarith)] at hlo
  rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith)] at hhi
  exact Int.floor_eq_iff.mpr ⟨by linarith [(abs_le.mp hxy).1],
    by linarith [(abs_le.mp hxy).2]⟩

theorem label_stable {M q n y : ℕ} {E : ℝ} {z : ℤ}
    (hphase : |phase q y - phase q n-z| ≤ E)
    (haway : Away M E (phase q n)) : phaseLabel M q y = phaseLabel M q n := by
  have hscale : |(M : ℝ)*(phase q y-z)-(M : ℝ)*phase q n| ≤ (M : ℝ)*E := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
    convert hphase using 1; congr 1; ring
  have heq := floor_stable hscale haway
  have hi : ⌊(M : ℝ)*(phase q y-z)⌋ = ⌊(M : ℝ)*phase q y⌋ - (M : ℤ)*z := by
    rw [mul_sub]
    norm_cast
    rw [Int.floor_sub_intCast]
  rw [hi] at heq
  have hz := congrArg (fun b : ℤ => (b : ZMod M)) heq
  simpa [phaseLabel] using hz

theorem all_clock_labels {R n h K s q M : ℕ} {r : ℤ} {eta : ℝ}
    (hR : 0 < R) (hn : R < n) (hh : FirstLow R n h) (hK : h ≤ K)
    (heta : |(q : ℝ)*Real.log 3/Real.log 2-r| ≤ eta)
    (haway : Away M (phaseError q K R s eta) (phase q n)) :
    ∀ t ≤ h+s, phaseLabel M q (shortcutStep^[t] n) = phaseLabel M q n := by
  intro t ht
  obtain ⟨z, hz⟩ := simultaneous_phase hR hn hh hK heta ht
  exact label_stable hz haway

#print axioms rational_product_identity
#print axioms rational_product_bound
#print axioms simultaneous_correction_bound
#print axioms simultaneous_phase
#print axioms all_clock_labels

end CollatzConjecture.PostlandingPhaseRetention
