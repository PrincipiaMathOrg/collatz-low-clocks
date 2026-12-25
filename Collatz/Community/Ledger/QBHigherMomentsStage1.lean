import Mathlib

/-! [lean-i] lean-deee864d6161 stage1: Q(B) scaled-measure higher
moments, abstract antiderivative/integrand algebra only.
M(theta) 6-piece A+B/theta and density 1/(theta*log(3/2)) on [1,3/2)
are explicit hypotheses of later stages (thinking-e n-b141c58acf;
CDF/density infrastructure owned by lean-bc542e5fa252, not duplicated).
Exact targets (paper/script, NOT established until Lean accepts the
full assembly): E[M^3]=0.007756914255035, E[M^4]=0.001538101921037,
kurtosis 1.5931918, E[1/M]=5.060227368131.
This stage proves the integrand expansions and antiderivative
derivatives for k=3,4 and the inverse moment, plus exact log-prime
coefficient data. No integral is evaluated here. -/

namespace CollatzConjecture.QBHigherMomentsStage1

open Real

/-- Antiderivative of `(A + B/th)^3 / th`. -/
noncomputable def anti3 (A B th : ℝ) : ℝ :=
  A ^ 3 * log th - (3 * A ^ 2 * B) / th ^ 1 - (3 * A * B ^ 2 / 2) / th ^ 2
    - (B ^ 3 / 3) / th ^ 3

/-- Antiderivative of `(A + B/th)^4 / th`. -/
noncomputable def anti4 (A B th : ℝ) : ℝ :=
  A ^ 4 * log th - (4 * A ^ 3 * B) / th ^ 1 - (3 * A ^ 2 * B ^ 2) / th ^ 2
    - (4 * A * B ^ 3 / 3) / th ^ 3 - (B ^ 4 / 4) / th ^ 4

/-- Antiderivative of `1 / (th * (A + B/th)) = 1 / (A*th + B)`. -/
noncomputable def antiInv (A B th : ℝ) : ℝ := log (A * th + B) / A

theorem integrand3_expand (A B th : ℝ) (hth : th ≠ 0) :
    (A + B / th) ^ 3 / th
      = A ^ 3 / th + 3 * A ^ 2 * B / th ^ 2 + 3 * A * B ^ 2 / th ^ 3
        + B ^ 3 / th ^ 4 := by
  field_simp
  ring

theorem integrand4_expand (A B th : ℝ) (hth : th ≠ 0) :
    (A + B / th) ^ 4 / th
      = A ^ 4 / th + 4 * A ^ 3 * B / th ^ 2 + 6 * A ^ 2 * B ^ 2 / th ^ 3
        + 4 * A * B ^ 3 / th ^ 4 + B ^ 4 / th ^ 5 := by
  field_simp
  ring

theorem integrandInv_eq (A B th : ℝ) (hth : th ≠ 0) (hM : A + B / th ≠ 0) :
    1 / (th * (A + B / th)) = 1 / (A * th + B) := by
  field_simp

theorem hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) (th : ℝ)
    (hth : th ≠ 0) :
    HasDerivAt (fun x => c / x ^ n)
      (c * (-((n : ℝ) * th ^ (n - 1)) / (th ^ n) ^ 2)) th := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ n)
      ((n : ℝ) * th ^ (n - 1)) th := by
    exact hasDerivAt_pow n th
  have hmul := (hpow.inv (pow_ne_zero n hth)).const_mul c
  convert hmul using 1
  funext x
  simp [div_eq_mul_inv, Pi.inv_apply]

theorem deriv_anti3 (A B th : ℝ) (hth : th ≠ 0) :
    deriv (anti3 A B) th = (A + B / th) ^ 3 / th := by
  have hlog : HasDerivAt (fun x => A ^ 3 * log x) (A ^ 3 * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := ((hlog.sub (hasDerivAt_const_div_pow (3 * A ^ 2 * B) 1 th hth)).sub
    (hasDerivAt_const_div_pow (3 * A * B ^ 2 / 2) 2 th hth)).sub
    (hasDerivAt_const_div_pow (B ^ 3 / 3) 3 th hth)
  rw [integrand3_expand A B th hth]
  convert h.deriv using 1
  · congr 1
  · field_simp
    ring

theorem deriv_anti4 (A B th : ℝ) (hth : th ≠ 0) :
    deriv (anti4 A B) th = (A + B / th) ^ 4 / th := by
  have hlog : HasDerivAt (fun x => A ^ 4 * log x) (A ^ 4 * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := (((hlog.sub (hasDerivAt_const_div_pow (4 * A ^ 3 * B) 1 th hth)).sub
    (hasDerivAt_const_div_pow (3 * A ^ 2 * B ^ 2) 2 th hth)).sub
    (hasDerivAt_const_div_pow (4 * A * B ^ 3 / 3) 3 th hth)).sub
    (hasDerivAt_const_div_pow (B ^ 4 / 4) 4 th hth)
  rw [integrand4_expand A B th hth]
  convert h.deriv using 1
  · congr 1
  · field_simp
    ring

theorem deriv_antiInv (A B th : ℝ) (hA : A ≠ 0) (hpos : 0 < A * th + B) :
    deriv (antiInv A B) th = 1 / (A * th + B) := by
  have hlin : HasDerivAt (fun x => A * x + B) A th := by
    simpa using ((hasDerivAt_id th).const_mul A).add_const B
  have h := (hlin.log (ne_of_gt hpos)).div_const A
  convert h.deriv using 1
  · congr 1
  · field_simp [ne_of_gt hpos]

/-- Exact log-prime coefficients of E[M^3] before division by
`log (3/2)`, as `(prime, coefficient)` pairs (thinking-e script). -/
def logCoef3 : List (ℕ × ℚ) :=
  [(2, -1039 / 4096), (3, 371 / 1024), (5, -27 / 1024),
   (13, -127 / 4096), (19, -19 / 512), (29, 19 / 4096)]

/-- Exact log-prime coefficients of E[M^4] before division by
`log (3/2)`. -/
def logCoef4 : List (ℕ × ℚ) :=
  [(2, -8081 / 65536), (3, 373 / 2048), (5, -65 / 4096),
   (13, -1105 / 65536), (19, -65 / 4096), (29, 65 / 65536)]

theorem logCoef3_sum : (logCoef3.map Prod.snd).sum = 77 / 4096 := by
  norm_num [logCoef3]

theorem logCoef4_sum : (logCoef4.map Prod.snd).sum = 735 / 65536 := by
  norm_num [logCoef4]

theorem logCoef3_length : logCoef3.length = 6 := rfl

theorem logCoef4_length : logCoef4.length = 6 := rfl

/-- Rational parts of the unnormalized third/fourth moment integrals
(before division by `log (3/2)`), exact from thinking-e script. -/
def ratPart3 : ℚ := -2774904958328499829 / 804150624129387724800

def ratPart4 : ℚ :=
  -11018039614398220997687660717 / 6046755035249791173354061824000

theorem ratPart3_neg : ratPart3 < 0 := by norm_num [ratPart3]

theorem ratPart4_neg : ratPart4 < 0 := by norm_num [ratPart4]

/-- M is continuous at the five interior joins and wraps at the ends:
exact rational endpoint values from both adjacent pieces agree. -/
theorem piece_join_values :
    (1 : ℚ) / 8 + (1328 / 19683) / (256 / 243) = 245 / 1296
      ∧ (1 : ℚ) / 4 + (-1264 / 19683) / (256 / 243) = 245 / 1296
      ∧ (1 : ℚ) / 4 + (-1264 / 19683) / (2432 / 2187) = 263 / 1368
      ∧ (3 : ℚ) / 8 + (-4000 / 19683) / (2432 / 2187) = 263 / 1368
      ∧ (3 : ℚ) / 8 + (-4000 / 19683) / (66560 / 59049) = 81 / 416
      ∧ (7 : ℚ) / 16 + (-16160 / 59049) / (66560 / 59049) = 81 / 416
      ∧ (7 : ℚ) / 16 + (-16160 / 59049) / (32 / 27) = 7229 / 34992
      ∧ (3 : ℚ) / 16 + (1336 / 59049) / (32 / 27) = 7229 / 34992
      ∧ (3 : ℚ) / 16 + (1336 / 59049) / (74240 / 59049) = 1907 / 9280
      ∧ (1 : ℚ) / 8 + (664 / 6561) / (74240 / 59049) = 1907 / 9280
      ∧ (1 : ℚ) / 8 + 1328 / 19683 = 30307 / 157464
      ∧ (1 : ℚ) / 8 + (664 / 6561) / (3 / 2) = 30307 / 157464 := by
  norm_num

/-- Harmonic mean is the reciprocal of the inverse moment. -/
theorem harmonic_eq (einv : ℝ) (h : einv ≠ 0) :
    1 / einv * einv = 1 := by field_simp

/-- Six piece joins chain from 1 to 3/2 (exact rationals). -/
theorem piece_joins_chain :
    (1 : ℚ) < 256 / 243 ∧ (256 : ℚ) / 243 < 2432 / 2187
      ∧ (2432 : ℚ) / 2187 < 66560 / 59049
      ∧ (66560 : ℚ) / 59049 < 32 / 27
      ∧ (32 : ℚ) / 27 < 74240 / 59049
      ∧ (74240 : ℚ) / 59049 < 3 / 2 := by
  norm_num

end CollatzConjecture.QBHigherMomentsStage1
