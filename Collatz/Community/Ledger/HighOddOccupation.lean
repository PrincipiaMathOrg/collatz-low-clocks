import Collatz.Community.Ledger.HighOddOccupationBounds

/-!
The new entropy and analytic tail used for the eleven-per-thousand
occupation certificate.  These estimates use no Collatz hypothesis.
-/

namespace CollatzConjecture.HighOddOccupation

/-- The binomial entropy for choosing `t*w` objects out of `(1+t)*w`. -/
noncomputable def occupationEntropy (t : ℝ) : ℝ :=
  (1 + t) * Real.log (1 + t) - t * Real.log t

/-- The entropy bound required by the new occupation fraction. -/
theorem entropy_eleven_per_thousand_lt :
    occupationEntropy (11 / 1000) < 1 / 16 := by
  have hsmall := Real.log_le_sub_one_of_pos
    (by norm_num : (0 : ℝ) < 1 + 11 / 1000)
  have htwo : Real.log 2 < 7 / 10 := by
    linarith [Real.log_two_lt_d9]
  have hpow : Real.log ((100 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 20) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have hhundred : Real.log 100 < 14 / 3 := by linarith
  have hlarge : Real.log (1000 / 11 : ℝ) < 14 / 3 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (1000 / 11 : ℝ) < 100)).trans hhundred
  have hinv : Real.log (11 / 1000 : ℝ) = -Real.log (1000 / 11 : ℝ) := by
    rw [show (11 / 1000 : ℝ) = (1000 / 11 : ℝ)⁻¹ by norm_num, Real.log_inv]
  unfold occupationEntropy
  rw [hinv]
  nlinarith

/-- Cubic growth is absorbed by the exponential after width `4096`. -/
theorem cubic_exponential_le_at_cutoff {w : ℝ} (hw : 4096 ≤ w) :
    8 * w ^ 3 * Real.exp (9 / 40 - w / 80) ≤
      8 * 4096 ^ 3 * Real.exp (9 / 40 - 4096 / 80) := by
  have hwpos : 0 < w / 4096 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hwpos
  have hexponent : 3 * Real.log (w / 4096) ≤ (w - 4096) / 80 := by
    linarith
  have hpower : (w / 4096) ^ 3 ≤ Real.exp ((w - 4096) / 80) := by
    calc
      _ = Real.exp (3 * Real.log (w / 4096)) := by
        simpa only [Nat.cast_ofNat, Real.exp_log hwpos] using
          (Real.exp_nat_mul (Real.log (w / 4096)) 3).symm
      _ ≤ _ := Real.exp_le_exp.mpr hexponent
  have hcubic : w ^ 3 ≤ 4096 ^ 3 * Real.exp ((w - 4096) / 80) := by
    calc
      _ = 4096 ^ 3 * (w / 4096) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
  calc
    _ ≤ 8 * (4096 ^ 3 * Real.exp ((w - 4096) / 80)) *
        Real.exp (9 / 40 - w / 80) := by gcongr
    _ = 8 * 4096 ^ 3 *
        (Real.exp ((w - 4096) / 80) * Real.exp (9 / 40 - w / 80)) := by ring
    _ = 8 * 4096 ^ 3 * Real.exp ((w - 4096) / 80 + (9 / 40 - w / 80)) := by
      rw [Real.exp_add]
    _ = _ := by congr 2; ring

/-- The cutoff comparison is exact; the large exponential is bounded below
by `2^49`, rather than evaluated numerically. -/
theorem tail_at_cutoff_lt :
    (8 : ℝ) * 4096 ^ 3 * Real.exp (9 / 40 - 4096 / 80) < 1 / 1000 := by
  have hp : (2 : ℝ) ^ 49 ≤ (Real.exp 1) ^ 49 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 49
  have he : (2 : ℝ) ^ 49 < Real.exp (2039 / 40) := by
    calc
      _ ≤ (Real.exp 1) ^ 49 := hp
      _ = Real.exp 49 := by rw [← Real.exp_nat_mul]; norm_num
      _ < _ := Real.exp_lt_exp.mpr (by norm_num)
  have hlarge : (8000 : ℝ) * 4096 ^ 3 < Real.exp (2039 / 40) :=
    (by norm_num : (8000 : ℝ) * 4096 ^ 3 < 2 ^ 49).trans he
  have hd : ((8 : ℝ) * 4096 ^ 3) / Real.exp (2039 / 40) < 1 / 1000 := by
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    nlinarith
  norm_num [Real.exp_neg, div_eq_mul_inv] at hd ⊢
  exact hd

/-- The tail needed after the new exact finite certificate, for every real
width at least `4096`. -/
theorem all_real_width_tail {w : ℝ} (hw : 4096 ≤ w) :
    8 * w ^ 3 * Real.exp (9 / 40 - w / 80) < 1 / 1000 :=
  (cubic_exponential_le_at_cutoff hw).trans_lt tail_at_cutoff_lt

end CollatzConjecture.HighOddOccupation

#print axioms CollatzConjecture.HighOddOccupation.entropy_eleven_per_thousand_lt
#print axioms CollatzConjecture.HighOddOccupation.cubic_exponential_le_at_cutoff
#print axioms CollatzConjecture.HighOddOccupation.tail_at_cutoff_lt
#print axioms CollatzConjecture.HighOddOccupation.all_real_width_tail


/-!
Numerical consequences of the eleven-per-thousand occupation target in
paper 210, sections 5--6.  This file proves only real arithmetic: the
occupation, phase discrepancy, and paired-loss arguments are not hypotheses
or conclusions hidden in the numerical theorems below.
-/

namespace CollatzConjecture.HighOddOccupation

/-- A rational lower bound for the exponential appearing in the paired loss.
The bound uses a degree-four positive Taylor polynomial and Mathlib's
certified lower bound for `log 2`. -/
theorem loss_exponential_lower :
    (1003819495 : ℝ) / 1000000000 <
      Real.exp ((11 / 2000 - 13 / 100000000) * Real.log 2) := by
  have hlog : (6931471803 : ℝ) / 10000000000 < Real.log 2 := by
    linarith only [Real.log_two_gt_d9]
  let x : ℝ := (11 / 2000 - 13 / 100000000) * (6931471803 / 10000000000)
  have hx : x ≤ (11 / 2000 - 13 / 100000000) * Real.log 2 := by
    dsimp [x]
    exact mul_le_mul_of_nonneg_left hlog.le (by norm_num)
  have hpoly := Real.sum_le_exp_of_nonneg (x := x) (by dsimp [x]; norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial, x] at hpoly
  have hsmall : (1003819495 : ℝ) / 1000000000 < Real.exp x := by
    dsimp [x]
    linarith only [hpoly]
  exact hsmall.trans_le (Real.exp_le_exp.mpr hx)

/-- A coarse upper bound suffices for the paired-loss tangent condition. -/
theorem loss_exponential_upper :
    Real.exp ((11 / 2000 - 13 / 100000000) * Real.log 2) < (250 : ℝ) / 249 := by
  have hlog : Real.log 2 < (6931471808 : ℝ) / 10000000000 := by
    linarith only [Real.log_two_lt_d9]
  have hx : (11 / 2000 - 13 / 100000000) * Real.log 2 < (1 : ℝ) / 250 := by
    linarith
  calc
    _ < Real.exp (1 / 250 : ℝ) := Real.exp_lt_exp.mpr hx
    _ < 250 / 249 := by
      have hb := Real.exp_bound_div_one_sub_of_interval'
        (by norm_num : (0 : ℝ) < 1 / 250) (by norm_num : (1 : ℝ) / 250 < 1)
      norm_num at hb ⊢
      exact hb

/-- The tangent condition in paper 210 (14), with the new occupation
fraction, the same discrepancy, and the same verification floor `2^71`. -/
theorem loss_tangent_condition :
    (5 : ℝ) / 8 * Real.exp ((11 / 2000 - 13 / 100000000) * Real.log 2) <
      2 * (2 : ℝ) ^ 71 / (3 * (2 : ℝ) ^ 71 + 1) := by
  calc
    _ < (5 : ℝ) / 8 * (250 / 249) :=
      mul_lt_mul_of_pos_left loss_exponential_upper (by norm_num)
    _ < _ := by norm_num

/-- The numerical expression in paper 210 (16), after replacing the
occupation target `1/100` by `11/1000`, is below `0.995225699`.
This is an unconditional numerical inequality, not a theorem asserting
that an actual cycle satisfies the paper's inputs. -/
theorem paper16_ratio_eleven_per_thousand :
    (1 + 1 / (3 * (2 : ℝ) ^ 71)) *
        (1 - 5 / 4 *
          (Real.exp ((11 / 2000 - 13 / 100000000) * Real.log 2) - 1) +
          3 / 4 * (13 / 100000000) * Real.log 2) <
      995225699 / 1000000000 := by
  have hlog : Real.log 2 < (6931471808 : ℝ) / 10000000000 := by
    linarith only [Real.log_two_lt_d9]
  have hcore :
      1 - (5 : ℝ) / 4 *
          (Real.exp ((11 / 2000 - 13 / 100000000) * Real.log 2) - 1) +
          3 / 4 * (13 / 100000000) * Real.log 2 <
      1 - (5 : ℝ) / 4 * (1003819495 / 1000000000 - 1) +
          3 / 4 * (13 / 100000000) * (6931471808 / 10000000000) := by
    nlinarith only [loss_exponential_lower, hlog]
  calc
    _ < (1 + 1 / (3 * (2 : ℝ) ^ 71)) *
        (1 - 5 / 4 * (1003819495 / 1000000000 - 1) +
          3 / 4 * (13 / 100000000) * (6931471808 / 10000000000)) :=
      mul_lt_mul_of_pos_left hcore (by norm_num)
    _ < _ := by norm_num

end CollatzConjecture.HighOddOccupation

#print axioms CollatzConjecture.HighOddOccupation.loss_exponential_lower
#print axioms CollatzConjecture.HighOddOccupation.loss_exponential_upper
#print axioms CollatzConjecture.HighOddOccupation.loss_tangent_condition
#print axioms CollatzConjecture.HighOddOccupation.paper16_ratio_eleven_per_thousand


/-! The analytic upper bound for N09's new window deficit. -/

namespace CollatzConjecture.HighOddOccupation

open Finset
open HighOddOccupationCertificate

set_option maxHeartbeats 800000

/-- A single binomial term gives an exponential entropy bound, with a
fixed positive parameter and no asymptotic assumption. -/
theorem binomial_le_exp_entropy {p : ℝ} (hp : 0 < p) (w r : ℕ)
    (hr : (r : ℝ) ≤ p * (w : ℝ)) :
    ((w + r).choose r : ℝ) ≤ Real.exp ((w : ℝ) * occupationEntropy p) := by
  have hterm : ((w + r).choose r : ℝ) * p ^ r ≤ (p + 1) ^ (w + r) := by
    rw [add_pow]
    have hh := single_le_sum
      (s := range (w + r + 1))
      (f := fun j => p ^ j * (1 : ℝ) ^ (w + r - j) * ((w + r).choose j : ℝ))
      (fun j hj => by positivity) (mem_range.mpr (show r < w + r + 1 by omega))
    simpa only [one_pow, mul_one, mul_comm] using hh
  have hdiv : ((w + r).choose r : ℝ) ≤ (1 + p) ^ (w + r) / p ^ r := by
    apply (le_div_iff₀ (pow_pos hp r)).mpr
    simpa only [add_comm] using hterm
  have heq : (1 + p) ^ (w + r) / p ^ r =
      Real.exp (((w + r : ℕ) : ℝ) * Real.log (1 + p) - (r : ℝ) * Real.log p) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by linarith : 0 < 1 + p),
      Real.exp_nat_mul, Real.exp_log hp]
  have hlog : 0 ≤ Real.log (1 + p) - Real.log p :=
    (sub_pos.mpr (Real.log_lt_log hp (by linarith : p < 1 + p))).le
  have hexponent : (((w + r : ℕ) : ℝ) * Real.log (1 + p) -
      (r : ℝ) * Real.log p) ≤ (w : ℝ) * occupationEntropy p := by
    have hm := mul_le_mul_of_nonneg_right hr hlog
    rw [Nat.cast_add]
    unfold occupationEntropy
    nlinarith
  exact hdiv.trans (heq.le.trans (Real.exp_le_exp.mpr hexponent))

theorem below_threshold_le_fraction (w r : ℕ) (hr : r < threshold w) :
    (r : ℝ) ≤ (11 / 1000 : ℝ) * (w : ℝ) := by
  have hh := Nat.div_mul_le_self (11 * w) 1000
  unfold threshold at hr
  have hn : 1000 * r ≤ 11 * w := by omega
  have hc : (1000 : ℝ) * (r : ℝ) ≤ 11 * (w : ℝ) := by exact_mod_cast hn
  linarith

/-- The denominator factor in the window capacity is less than two. -/
theorem capacity_le_twice_choose (w r : ℕ) (hr : r < threshold w) :
    capacity w r ≤ 2 * ((w : ℝ) + 1) * ((w + r).choose r : ℝ) := by
  have hfrac := below_threshold_le_fraction w r hr
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hnat : 3 * r ≤ w + 1 := by
    have hh := Nat.div_mul_le_self (11 * w) 1000
    unfold threshold at hr
    omega
  have hid : capacity w r = (((w : ℝ) + 1) ^ 3 * ((w + r).choose r : ℝ)) /
      (((w : ℝ) + 1 - 3 * (r : ℝ)) ^ 2) := by
    unfold capacity
    push_cast [Nat.cast_sub hnat]
    rfl
  have ha : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hd : (3 / 4 : ℝ) * ((w : ℝ) + 1) ≤ (w : ℝ) + 1 - 3 * (r : ℝ) := by
    nlinarith
  have hdpos : 0 < (w : ℝ) + 1 - 3 * (r : ℝ) := by linarith
  have hsq : ((w : ℝ) + 1) ^ 2 ≤ 2 * ((w : ℝ) + 1 - 3 * (r : ℝ)) ^ 2 := by
    have hh := pow_le_pow_left₀
      (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((w : ℝ) + 1)) hd 2
    nlinarith [sq_nonneg ((w : ℝ) + 1)]
  rw [hid]
  apply (div_le_iff₀ (sq_pos_of_pos hdpos)).mpr
  calc
    _ = ((w : ℝ) + 1) ^ 2 * (((w : ℝ) + 1) * ((w + r).choose r : ℝ)) := by ring
    _ ≤ (2 * ((w : ℝ) + 1 - 3 * (r : ℝ)) ^ 2) *
        (((w : ℝ) + 1) * ((w + r).choose r : ℝ)) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by ring

theorem capacity_le_entropy (w r : ℕ) (hr : r < threshold w) :
    capacity w r ≤ 2 * ((w : ℝ) + 1) * Real.exp ((w : ℝ) / 16) := by
  have hb := binomial_le_exp_entropy (by norm_num : (0 : ℝ) < 11 / 1000) w r
    (below_threshold_le_fraction w r hr)
  have he : (w : ℝ) * occupationEntropy (11 / 1000) ≤ (w : ℝ) / 16 := by
    have hh := mul_le_mul_of_nonneg_left entropy_eleven_per_thousand_lt.le
      (Nat.cast_nonneg w)
    simpa only [div_eq_mul_inv, one_mul] using hh
  exact (capacity_le_twice_choose w r hr).trans
    (mul_le_mul_of_nonneg_left (hb.trans (Real.exp_le_exp.mpr he)) (by positivity))

/-- The complete analytic deficit estimate, valid at every width used by
the new finite certificate or its infinite tail. -/
theorem deficit_lt_cubic_exp (w : ℕ) (hw : 341 ≤ w) :
    deficit w < 4 * (w : ℝ) ^ 3 * Real.exp ((w : ℝ) / 16) := by
  have hthreshold : threshold w ≤ w := by unfold threshold; omega
  have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have ht : (threshold w : ℝ) ≤ w := by exact_mod_cast hthreshold
  have hdef : deficit w ≤ (threshold w : ℝ) ^ 2 *
      (2 * ((w : ℝ) + 1) * Real.exp ((w : ℝ) / 16)) := by
    unfold deficit
    calc
      _ ≤ ∑ r ∈ range (threshold w), (threshold w : ℝ) *
          (2 * ((w : ℝ) + 1) * Real.exp ((w : ℝ) / 16)) := by
        apply sum_le_sum
        intro r hr
        exact mul_le_mul (by exact_mod_cast Nat.sub_le (threshold w) r)
          (capacity_le_entropy w r (mem_range.mp hr))
          (by unfold capacity; positivity) (by positivity)
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  calc
    deficit w ≤ (threshold w : ℝ) ^ 2 *
        (2 * ((w : ℝ) + 1) * Real.exp ((w : ℝ) / 16)) := hdef
    _ ≤ (w : ℝ) ^ 2 * (2 * ((w : ℝ) + 1) * Real.exp ((w : ℝ) / 16)) := by
      gcongr
    _ < (w : ℝ) ^ 2 * (2 * (2 * (w : ℝ)) * Real.exp ((w : ℝ) / 16)) := by
      gcongr
      exact_mod_cast (show w + 1 < 2 * w by omega)
    _ = _ := by ring

end CollatzConjecture.HighOddOccupation

#print axioms CollatzConjecture.HighOddOccupation.binomial_le_exp_entropy
#print axioms CollatzConjecture.HighOddOccupation.below_threshold_le_fraction
#print axioms CollatzConjecture.HighOddOccupation.capacity_le_twice_choose
#print axioms CollatzConjecture.HighOddOccupation.capacity_le_entropy
#print axioms CollatzConjecture.HighOddOccupation.deficit_lt_cubic_exp


/-!
All-period assembly of N09's new occupation certificate. The one explicit
window-budget input is Weaver's existing generic folded-window count. Its
derivation for actual cycles, and the published effective source inputs,
are identified in the accompanying paper proof; they are not new axioms.
-/

namespace CollatzConjecture.HighOddOccupation

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

open HighOddOccupationCertificate

theorem period_growth (n w : ℕ) (hw : 341 ≤ w) (hn : 0 < n)
    (hwidth : 3 ^ (10 * (w - 3)) < 256 ^ 10 * n ^ 143) :
    (1 / 2 : ℝ) * Real.exp (3 * ((w : ℝ) - 3) / 40) < (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hwidth' : (3 : ℝ) ^ (10 * (w - 3)) < 256 ^ 10 * (n : ℝ) ^ 143 := by
    exact_mod_cast hwidth
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ (10 * (w - 3))) hwidth'
  rw [Real.log_mul (by norm_num : (256 : ℝ) ^ 10 ≠ 0) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    simpa only [show (2 : ℝ) ^ 8 = 256 by norm_num, Nat.cast_ofNat] using
      Real.log_pow (2 : ℝ) 8
  rw [h256] at hl
  have hwcast : ((w - 3 : ℕ) : ℝ) = (w : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  push_cast at hl
  rw [hwcast] at hl
  have hw' : (341 : ℝ) ≤ w := by exact_mod_cast hw
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogthree : (429 : ℝ) / 400 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hmul : 10 * ((w : ℝ) - 3) * (429 / 400) ≤
      10 * ((w : ℝ) - 3) * Real.log 3 := by
    exact mul_le_mul_of_nonneg_left hlogthree.le (by linarith)
  have he : Real.exp (3 * ((w : ℝ) - 3) / 40) < 2 * (n : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hn')]
    nlinarith
  linarith

theorem tail_deficit_bound (n w : ℕ) (hw : 4096 ≤ w) (hn : 0 < n)
    (hwidth : 3 ^ (10 * (w - 3)) < 256 ^ 10 * n ^ 143) :
    deficit w < (n : ℝ) * ((threshold w : ℝ) - 11 / 1000 * (w : ℝ)) := by
  have hw' : (4096 : ℝ) ≤ w := by exact_mod_cast hw
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let T : ℝ := 8 * (w : ℝ) ^ 3 * Real.exp (9 / 40 - (w : ℝ) / 80)
  have htpos : 0 < T := by dsimp [T]; positivity
  have ht := all_real_width_tail hw'
  have hg := period_growth n w (by omega) hn hwidth
  have hscale :
      (1 / 2 * Real.exp (3 * ((w : ℝ) - 3) / 40)) * T =
        4 * (w : ℝ) ^ 3 * Real.exp ((w : ℝ) / 16) := by
    dsimp [T]
    calc
      _ = 4 * (w : ℝ) ^ 3 *
          (Real.exp (3 * ((w : ℝ) - 3) / 40) *
            Real.exp (9 / 40 - (w : ℝ) / 80)) := by ring
      _ = 4 * (w : ℝ) ^ 3 *
          Real.exp (3 * ((w : ℝ) - 3) / 40 + (9 / 40 - (w : ℝ) / 80)) := by
        rw [Real.exp_add]
      _ = _ := by congr 2; ring
  have hA : deficit w < (n : ℝ) * T := by
    calc
      _ < 4 * (w : ℝ) ^ 3 * Real.exp ((w : ℝ) / 16) :=
        deficit_lt_cubic_exp w (by omega)
      _ = (1 / 2 * Real.exp (3 * ((w : ℝ) - 3) / 40)) * T := hscale.symm
      _ < (n : ℝ) * T := mul_lt_mul_of_pos_right hg htpos
  have hm : (11 : ℝ) * (w : ℝ) + 1 ≤ 1000 * (threshold w : ℝ) := by
    exact_mod_cast threshold_margin w
  calc
    deficit w < (n : ℝ) * T := hA
    _ < (n : ℝ) * (1 / 1000) := mul_lt_mul_of_pos_left ht hn'
    _ ≤ (n : ℝ) * ((threshold w : ℝ) - 11 / 1000 * (w : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hn'.le
      linarith

/-- The new finite certificate and infinite tail, assembled without a
finite-period restriction. The budget is the explicit existing folded-window
theorem; this statement does not assert it for actual cycles. -/
theorem all_width_occupation (n w H : ℕ) (hw : 341 ≤ w)
    (hn : 137500000001 ≤ n)
    (hwidth : 3 ^ (10 * (w - 3)) < 256 ^ 10 * n ^ 143)
    (hbudget : (threshold w : ℝ) * (n : ℝ) - deficit w ≤ (w : ℝ) * (H : ℝ)) :
    (11 : ℝ) / 1000 < (H : ℝ) / (n : ℝ) := by
  apply occupation_of_window_budget n w H (deficit w) (by omega) (by omega) hbudget
  by_cases h : w < 4096
  · exact finite_deficit_bound n w hw h (lowerPeriod_le n w hw hn hwidth)
  · exact tail_deficit_bound n w (by omega) (by omega) hwidth

end CollatzConjecture.HighOddOccupation

#print axioms CollatzConjecture.HighOddOccupation.period_growth
#print axioms CollatzConjecture.HighOddOccupation.tail_deficit_bound
#print axioms CollatzConjecture.HighOddOccupation.all_width_occupation
