import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Elementary inversion of the explicit p-adic parity-run estimate. The
external run estimate enters as a hypothesis. -/

namespace CollatzConjecture.PureOddRunEffectiveCutoff

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def cutoff (K : ℕ) : ℕ := (2^156 * K^2)^K

private theorem log_le_half {u : ℝ} (positive : 0 < u) : Real.log u ≤ u / 2 := by
  have half : 0 < u / 2 := by positivity
  have split : Real.log u = Real.log (u / 2) + Real.log 2 := by
    rw [← Real.log_mul half.ne' (by norm_num : (2:ℝ) ≠ 0)]
    congr 1
    ring
  rw [split]
  linarith [Real.log_le_sub_one_of_pos half, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem invert {z K A : ℝ} (zpos : 0 < z) (Kpos : 0 < K)
    (given : z ≤ K * (A + Real.log z)) : z ≤ K * (2 * A + 2 * Real.log K) := by
  have apos : 0 < z / K := div_pos zpos Kpos
  have bound : z / K ≤ A + Real.log z := by
    apply (div_le_iff₀ Kpos).mpr
    simpa only [mul_comm] using given
  have separate : Real.log z = Real.log K + Real.log (z / K) := by
    rw [←Real.log_mul Kpos.ne' apos.ne']
    congr 1
    field_simp
  rw [separate] at bound
  apply ((div_le_iff₀ Kpos).mp ?_).trans_eq (mul_comm _ _)
  linarith [log_le_half apos]

private theorem log_1120 : Real.log 1120 < 8 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 1120)).mpr
  have h : (27/10:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (1120:ℝ) < (27/10)^8 := by norm_num
    _ ≤ (Real.exp 1)^8 := pow_le_pow_left₀ (by norm_num) h _
    _ = Real.exp 8 := by rw [←Real.exp_nat_mul]; norm_num

private theorem log_10000000000001 : Real.log 10000000000001 < 31 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 10000000000001)).mpr
  have h : (27/10:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (10000000000001:ℝ) < (27/10)^31 := by norm_num
    _ ≤ (Real.exp 1)^31 := pow_le_pow_left₀ (by norm_num) h _
    _ = Real.exp 31 := by rw [←Real.exp_nat_mul]; norm_num

/-- An entirely effective cutoff from the exact run-budget inequality. -/
theorem cutoff_of_run_bound {t K : ℕ} (Kpos : 0 < K)
    (bound : ((t/2+1:ℕ):ℝ) ≤ (1 + 10000000000000 * Real.log (560 * ((t:ℝ)+1)))^K) :
    t < cutoff K := by
  let z := Real.log (560 * ((t:ℝ)+1))
  have tr : (0:ℝ) ≤ t := by positivity
  have basePos : 0 < 560 * ((t:ℝ)+1) := by positivity
  have z1 : 1 < z := (Real.lt_log_iff_exp_lt basePos).mpr (by linarith [Real.exp_one_lt_three])
  have zpos : 0 < z := by linarith
  have kr : (0:ℝ) < K := by exact_mod_cast Kpos
  have mono : (t:ℝ)+1 ≤ 2*((t/2+1:ℕ):ℝ) := by
    exact_mod_cast (show t+1 ≤ 2*(t/2+1) by omega)
  let q := 1 + 10000000000000 * z
  have qp : 0 < q := by dsimp [q]; positivity
  have prod : (560:ℝ) * ((t:ℝ)+1) ≤ 1120*q^K := by
    have p : ((t/2+1:ℕ):ℝ) ≤ q^K := bound
    linarith
  have takeLog := Real.log_le_log basePos prod
  change z ≤ Real.log (1120*q^K) at takeLog
  rw [Real.log_mul (by norm_num) (pow_pos qp _).ne', Real.log_pow] at takeLog
  have qlog : Real.log q ≤ 31 + Real.log z := by
    have m : q ≤ 10000000000001*z := by dsimp [q]; linarith
    have lm := Real.log_le_log qp m
    rw [Real.log_mul (by norm_num) zpos.ne'] at lm
    linarith [log_10000000000001]
  have one : (1:ℝ) ≤ K := by exact_mod_cast Kpos
  have zbound : z ≤ (K:ℝ)*(39+Real.log z) := by
    have ma := mul_le_mul_of_nonneg_left qlog kr.le
    nlinarith [log_1120]
  have upper := invert zpos kr zbound
  have managed : 560*((t:ℝ)+1) ≤ Real.exp ((K:ℝ)*(78+2*Real.log K)) :=
    (Real.log_le_iff_le_exp basePos).mp (by norm_num at upper ⊢; exact upper)
  have expbound : Real.exp ((K:ℝ)*(78+2*Real.log K)) ≤ (cutoff K:ℝ) := by
    have eq1 : Real.exp 78 = (Real.exp 1)^78 := by rw [←Real.exp_nat_mul]; norm_num
    have eq2 : Real.exp (2*Real.log K) = (K:ℝ)^2 := by
      rw [show (2:ℝ)=(2:ℕ) by norm_num, Real.exp_nat_mul,Real.exp_log kr]
    have castCutoff : (cutoff K:ℝ) = ((2:ℝ)^156 * (K:ℝ)^2)^K := by
      unfold cutoff
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.exp_nat_mul, Real.exp_add, eq1, eq2, castCutoff]
    have cap : (Real.exp 1)^78 ≤ (2:ℝ)^156 := by
      calc
        (Real.exp 1)^78 ≤ (4:ℝ)^78 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_three]) _
        _ = (2:ℝ)^156 := by norm_num
    have nonneg : 0 ≤ (Real.exp 1)^78 * (K:ℝ)^2 :=
      mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (sq_nonneg _)
    have boundProduct := mul_le_mul_of_nonneg_right cap (sq_nonneg (K:ℝ))
    exact pow_le_pow_left₀ nonneg boundProduct K
  have final : (t:ℝ) < (cutoff K:ℝ) := by linarith [managed.trans expbound]
  exact Nat.cast_lt.mp final

#print axioms invert
#print axioms cutoff_of_run_bound
end CollatzConjecture.PureOddRunEffectiveCutoff
