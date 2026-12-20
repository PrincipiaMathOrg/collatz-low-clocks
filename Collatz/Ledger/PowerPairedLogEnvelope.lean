import Mathlib

namespace CollatzConjecture.PowerPairedLog

open Real
noncomputable section

/-- This choice has integral Laurent coefficients in −x and −72/x,
and sup norm below 4⁻⁸, including some room for the length factor. -/
def F (x : ℝ) := (1-6/x)^6 * (7-x) * (8-x)^4 * (9-x)^3

def G (n : ℕ) (x : ℝ) := (8-x) * F x ^ (2*n)

private theorem factor (a p : ℝ) (hp : 0 < p) : a ≤ p * exp (a/p - 1) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a/p - 1)) hp.le
  rwa [sub_add_cancel, mul_div_cancel₀ _ hp.ne'] at h

private theorem product {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (p q r s : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h : 6*(a/p)+b/q+4*(c/r)+3*(d/s) ≤ 14)
    (cost : p^6*q*r^4*s^3 ≤ (9/10) / 4^8) :
    a^6*b*c^4*d^3 ≤ (9/10) / 4^8 := by
  calc
    _ ≤ (p*exp (a/p-1))^6 * (q*exp (b/q-1)) * (r*exp (c/r-1))^4 *
        (s*exp (d/s-1))^3 := by
      gcongr <;> apply factor <;> assumption
    _ = p^6*q*r^4*s^3 * exp (6*(a/p-1)+(b/q-1)+4*(c/r-1)+3*(d/s-1)) := by
      simp only [exp_add]
      rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
        show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, exp_nat_mul, exp_nat_mul, exp_nat_mul]
      ring
    _ ≤ p^6*q*r^4*s^3 * 1 := by
      gcongr
      exact Real.exp_le_one_iff.mpr (by linarith)
    _ ≤ _ := by simpa

set_option maxHeartbeats 800000 in
theorem envelope {x : ℝ} (l : 6 ≤ x) (h : x ≤ 9) : |F x| ≤ (9/10) / 4^8 := by
  have px : 0 < x := by linarith
  have ha : 0 ≤ 1-6/x := sub_nonneg.mpr ((div_le_one px).mpr l)
  have hd : 0 ≤ 9-x := by linarith
  unfold F
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
    abs_of_nonneg ha, abs_of_nonneg hd]
  rcases le_total x 7 with h7|h7
  · rw [abs_of_nonneg (show 0 ≤ 7-x by linarith), abs_of_nonneg (show 0 ≤ 8-x by linarith)]
    refine product ha (by linarith) (by linarith) hd
      0.1043 0.3015 1.3015 2.3015 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ (by norm_num)
    field_simp
    linarith only [sq_nonneg (x-6.6979),l,h]
  rcases le_total x 8 with h8|h8
  · rw [abs_of_nonpos (show 7-x ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ 8-x by linarith)]
    refine product ha (by linarith) (by linarith) hd
      0.1765 0.2855 0.715 1.715 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ (by norm_num)
    field_simp
    linarith only [sq_nonneg (x-7.2864),l,h]
  rw [abs_of_nonpos (show 7-x ≤ 0 by linarith), abs_of_nonpos (show 8-x ≤ 0 by linarith)]
  refine product ha (by linarith) (by linarith) hd
    0.306 1.644 0.644 0.357 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ (by norm_num)
  field_simp
  linarith only [sq_nonneg (x-8.615),l,h]

theorem interior {x : ℝ} (l : 13/2 ≤ x) (h : x ≤ 27/4) : 1/2^30 ≤ F x := by
  have px : 0 < x := by linarith
  have ha : 1/16 ≤ 1-6/x := by field_simp; linarith
  calc
    _ ≤ (1/16:ℝ)^6 * (1/4) * 1^4 * 2^3 := by norm_num
    _ ≤ _ := by
      unfold F
      have hb : 1/4 ≤ 7-x := by linarith
      have hc : 1 ≤ 8-x := by linarith
      have hd : 2 ≤ 9-x := by linarith
      gcongr

theorem budget (n : ℕ) : G n (-1) ≤ 2^(90*n+4) := by
  have h : F (-1) ≤ 2^45 := by norm_num [F]
  have p : 0 ≤ F (-1) := by norm_num [F]
  unfold G
  rw [pow_add, show 90*n = 45*(2*n) by omega, pow_mul (2:ℝ) 45, mul_comm _ ((2:ℝ)^4)]
  gcongr
  norm_num

end

#print axioms envelope
#print axioms interior
#print axioms budget
end CollatzConjecture.PowerPairedLog
