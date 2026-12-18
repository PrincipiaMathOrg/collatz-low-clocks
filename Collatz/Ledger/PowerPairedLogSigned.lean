import Collatz.Ledger.PowerPairedLogCoefficients
import Collatz.Ledger.PowerPairedLogClear

namespace CollatzConjecture.PowerPairedLog

open MeasureTheory Real Set
noncomputable section

private theorem even_power (x : ℝ) (n : ℕ) : 0 ≤ F x ^ (2*n) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

private theorem norm_bound {a b : ℝ} (n : ℕ) (ha : 6 ≤ a) (ab : a ≤ b) (hb : b ≤ 9) :
    |∫ x in a..b, G n x/x| ≤ ((9/10) / 4^8)^(2*n) * (b-a) := by
  have point : ∀ x ∈ Set.uIoc a b, ‖G n x / x‖ ≤ ((9/10) / 4^8)^(2*n) := by
    rw [uIoc_of_le ab]
    intro x hx
    have hl := ha.trans hx.1.le
    have hr := hx.2.trans hb
    have px : 0 < x := by linarith
    have h1 : |8-x| ≤ x := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [norm_eq_abs, abs_div, abs_of_pos px, div_le_iff₀ px, G, abs_mul, abs_pow, mul_comm _ x]
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (envelope hl hr) _) (by positivity) px.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun x => G n x / x) point
  simpa only [norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] using h

theorem integral_left (n : ℕ) :
    1/2^(60*n+5) ≤ ∫ x in (6:ℝ)..8, G n x/x := by
  let c : ℝ := 1/2^(60*n)
  have hc : 0 ≤ c := by unfold c; positivity
  have h : c = ((1:ℝ)/2^30)^(2*n) := by
    rw [div_pow, one_pow, ← pow_mul, show 30*(2*n) = 60*n by omega]
  calc
    _ = ∫ _x in (13/2:ℝ)..(27/4), c/8 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, pow_add]
      unfold c
      ring
    _ ≤ ∫ x in (13/2:ℝ)..(27/4), G n x / x := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((expandG n).integ (by norm_num) (by norm_num))
      intro x hx
      have xl := hx.1
      have xr := hx.2
      have hpow : c ≤ F x ^ (2*n) := by
        rw [h]
        exact pow_le_pow_left₀ (by positivity) (interior xl xr) _
      have hx8 : 1 ≤ 8-x := by linarith
      have hnx : c ≤ G n x := by
        unfold G
        exact (one_mul c).symm.le.trans (mul_le_mul hx8 hpow hc (by linarith))
      have xp : 0 < x := by linarith
      rw [div_le_div_iff₀ (by norm_num) xp]
      exact mul_le_mul hnx (by linarith) xp.le (hc.trans hnx)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        _ ((expandG n).integ (by norm_num) (by norm_num))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx8 : 0 ≤ 8-x := sub_nonneg.mpr hx.2
      have hx0 : 0 ≤ x := le_trans (by norm_num : (0:ℝ) ≤ 6) hx.1.le
      exact div_nonneg (mul_nonneg hx8 (even_power x n)) hx0

theorem integral_right (n : ℕ) : (∫ x in (8:ℝ)..9, G n x/x) ≤ 0 := by
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have hx8 : 8-x ≤ 0 := sub_nonpos.mpr hx.1
  have hx0 : 0 ≤ x := le_trans (by norm_num : (0:ℝ) ≤ 8) hx.1
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hx8 (even_power x n)) hx0)

theorem form_bounds {A B : ℕ} (n : ℕ) (lo : 3*B < 2*A) (hi : A ≤ 2*B) :
    1/2^(60*n+5) ≤ form A B (G n) ∧
    form A B (G n) ≤ 3*(B:ℝ)*((9/10)/4^8)^(2*n) := by
  have l : 3*(B:ℝ)+1 ≤ 2*A := by exact_mod_cast (show 3*B+1 ≤ 2*A by omega)
  have r : (A:ℝ) ≤ 2*B := by exact_mod_cast hi
  have a : 1 ≤ 2*(A:ℝ)-3*B := by linarith
  have b : 0 ≤ 2*(B:ℝ)-A := by linarith
  have a' : 2*(A:ℝ)-3*B ≤ B := by linarith
  have b' : 2*(B:ℝ)-A ≤ B := by linarith
  have p := integral_left n
  have q := integral_right n
  have p' := (le_abs_self _).trans (norm_bound n (le_refl 6)
    (by norm_num : (6:ℝ) ≤ 8) (by norm_num))
  have q' := (neg_le_abs _).trans (norm_bound n (by norm_num : (6:ℝ) ≤ 8)
    (by norm_num : (8:ℝ) ≤ 9) (le_refl 9))
  unfold form
  constructor
  · have h := mul_le_mul_of_nonneg_right a (le_trans (by positivity) p)
    rw [one_mul] at h
    linarith only [p,h,mul_nonpos_of_nonneg_of_nonpos b q]
  have h1 := mul_le_mul a' p' (le_trans (by positivity) p) (Nat.cast_nonneg B)
  have h2 := mul_le_mul b' q' (neg_nonneg.mpr q) (Nat.cast_nonneg B)
  linarith only [h1,h2]

end

#print axioms integral_left
#print axioms integral_right
#print axioms form_bounds
end CollatzConjecture.PowerPairedLog
