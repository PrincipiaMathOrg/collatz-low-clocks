import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CollatzConjecture.JacobiCofactorReadings

open Finset
open scoped BigOperators

noncomputable section

private theorem tail_bound (n : ℕ) :
    ∑ i ∈ range n, (1:ℝ) / ((i:ℝ)+3)^2 ≤ 1/2-1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have step : (1:ℝ)/((n:ℝ)+3)^2 ≤ 1/((n:ℝ)+2)-1/((n:ℝ)+3) := by
      field_simp
      nlinarith [show (0:ℝ) ≤ n by positivity]
    rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring]
    linarith

/-- Terms indexed by the complementary divisor. -/
def leftTerm (χ : ℕ →* ℂ) (u d : ℕ) : ℂ :=
  if d ∣ u then χ d / (d:ℂ)^2 else 0

def rightTerm (χ : ℕ →* ℂ) (u d : ℕ) : ℂ :=
  if d ∣ u then (χ (u/d))⁻¹ / (d:ℂ)^2 else 0

def cofactorSum (f : ℕ → ℂ) (u : ℕ) : ℂ :=
  f 1 + (f 2 + ∑ i ∈ range u, f (i+3))

private theorem left_norm (χ : ℕ →* ℂ) {u : ℕ}
    (units : ∀ d, d ∣ u → ‖χ d‖=1) (d : ℕ) :
    ‖leftTerm χ u d‖ ≤ 1/(d:ℝ)^2 := by
  unfold leftTerm
  split_ifs with hd
  · have castNorm : ‖(d:ℂ)‖ = (d:ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp [Complex.norm_div, Complex.norm_pow, units d hd, castNorm]
  · simp only [norm_zero]
    positivity

private theorem compare_term (χ : ℕ →* ℂ) {u : ℕ}
    (units : ∀ d, d ∣ u → ‖χ d‖=1) (d : ℕ) :
    leftTerm χ u d = χ u * rightTerm χ u d := by
  unfold leftTerm rightTerm
  split_ifs with hd
  · have eqd := Nat.div_mul_cancel hd
    have hu : χ u = χ (u/d)*χ d := by
      calc
        χ u = χ (u/d*d) := congrArg χ eqd.symm
        _ = _ := map_mul χ _ _
    have dvd : u/d ∣ u := ⟨d,eqd.symm⟩
    have nz : χ (u/d) ≠ 0 := by
      intro z
      have := units (u/d) dvd
      simp [z] at this
    rw [hu]
    field_simp
  · simp

theorem normalized_lower (χ : ℕ →* ℂ) {u : ℕ}
    (units : ∀ d, d ∣ u → ‖χ d‖=1) :
    (1:ℝ)/4 ≤ ‖cofactorSum (leftTerm χ u) u‖ := by
  have htail : ‖∑ i ∈ range u, leftTerm χ u (i+3)‖ ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ i ∈ range u, ‖leftTerm χ u (i+3)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range u, (1:ℝ)/((i:ℝ)+3)^2 := by
        apply sum_le_sum
        intro i _
        simpa using left_norm χ units (i+3)
      _ ≤ _ := le_trans (tail_bound u) (sub_le_self _ (by positivity))
  have h2 : ‖leftTerm χ u 2‖ ≤ (1:ℝ)/4 := by
    convert left_norm χ units 2 using 1
    norm_num
  have h1 : leftTerm χ u 1 = 1 := by simp [leftTerm]
  have hrem := norm_add_le (leftTerm χ u 2) (∑ i ∈ range u, leftTerm χ u (i+3))
  unfold cofactorSum
  rw [h1]
  have hh := norm_sub_le (1+(leftTerm χ u 2+∑ i ∈ range u, leftTerm χ u (i+3))) (leftTerm χ u 2+∑ i ∈ range u, leftTerm χ u (i+3))
  have none : ‖(1:ℂ)‖ = 1 := by simpa only [map_one] using units 1 (one_dvd u)
  rw [add_sub_cancel_right, none] at hh
  linarith

theorem cofactor_phase (χ : ℕ →* ℂ) {u : ℕ}
    (units : ∀ d, d ∣ u → ‖χ d‖=1) :
    cofactorSum (leftTerm χ u) u = χ u * cofactorSum (rightTerm χ u) u := by
  unfold cofactorSum
  simp only [compare_term χ units, mul_add, mul_sum]

/-- Ordinary divisor sums written in the complementary divisor d.
All indices from 1 through u are included. The two extra indices have value zero when u > 0. -/
def divisorTerm (f : ℕ → ℂ) (u d : ℕ) : ℂ :=
  if d ∣ u then f d * ((u/d:ℕ):ℂ)^2 else 0

def firstReading (χ : ℕ →* ℂ) (m u : ℕ) : ℂ :=
  (9:ℂ)^m * cofactorSum (divisorTerm χ u) u

def secondReading (χ : ℕ →* ℂ) (u : ℕ) : ℂ :=
  cofactorSum (divisorTerm (fun d => (χ (u/d))⁻¹) u) u

private theorem scaleTerm (f : ℕ → ℂ) {u : ℕ} (pos : 0 < u) (d : ℕ) :
    divisorTerm f u d = (u:ℂ)^2 * (if d ∣ u then f d / (d:ℂ)^2 else 0) := by
  unfold divisorTerm
  split_ifs with ok
  · have dpos : d ≠ 0 := by intro z; subst d; simp at ok; omega
    have nz : (d:ℂ) ≠ 0 := by exact_mod_cast dpos
    have eqn : ((u/d:ℕ):ℂ) * d = (u:ℂ) := by exact_mod_cast Nat.div_mul_cancel ok
    field_simp
    rw [←eqn]
    ring
  · simp

private theorem cofactorSum_mul (a : ℂ) (f : ℕ → ℂ) (u : ℕ) :
    cofactorSum (fun d => a*f d) u = a*cofactorSum f u := by
  simp [cofactorSum, mul_add, mul_sum]

private theorem left_scale (χ : ℕ →* ℂ) {u : ℕ} (pos : 0 < u) :
    cofactorSum (divisorTerm χ u) u = (u:ℂ)^2 * cofactorSum (leftTerm χ u) u := by
  rw [← cofactorSum_mul]
  exact congrArg (fun f => cofactorSum f u) (funext (scaleTerm χ pos))

private theorem right_scale (χ : ℕ →* ℂ) {u : ℕ} (pos : 0 < u) :
    secondReading χ u = (u:ℂ)^2 * cofactorSum (rightTerm χ u) u := by
  unfold secondReading
  rw [← cofactorSum_mul]
  exact congrArg (fun f => cofactorSum f u) (funext (scaleTerm _ pos))

theorem denominator_lower (χ : ℕ →* ℂ) {u : ℕ} (pos : 0 < u)
    (units : ∀ d, d ∣ u → ‖χ d‖=1) :
    (u:ℝ)^2/4 ≤ ‖secondReading χ u‖ := by
  have h := normalized_lower χ units
  rw [cofactor_phase χ units, Complex.norm_mul, units u (dvd_refl u), one_mul] at h
  have castNorm : ‖(u:ℂ)‖ = (u:ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [right_scale χ pos, Complex.norm_mul, Complex.norm_pow, castNorm]
  convert mul_le_mul_of_nonneg_left h (sq_nonneg (u:ℝ)) using 1
  ring

theorem recover_character (χ : ℕ →* ℂ) {u : ℕ} (pos : 0 < u) (m : ℕ)
    (units : ∀ d, d ∣ u → ‖χ d‖=1) :
    firstReading χ m u / secondReading χ u = (9:ℂ)^m * χ u := by
  have nz : secondReading χ u ≠ 0 := by
    intro hz
    have h := denominator_lower χ pos units
    rw [hz, norm_zero] at h
    have hu : (0:ℝ)<u := by exact_mod_cast pos
    nlinarith [mul_pos hu hu]
  apply (div_eq_iff nz).mpr
  rw [firstReading, left_scale χ pos, cofactor_phase χ units, right_scale χ pos]
  ring

/-- Two possible coefficient pairs fitting the same absolute measurements. -/
theorem scale_separation {r r' B B' : ℂ} {ε : ℝ} (den : (1:ℝ)/4 ≤ ‖B‖)
    (num_close : ‖r*B-r'*B'‖ ≤ 2*ε) (den_close : ‖B-B'‖ ≤ 2*ε) :
    ‖r-r'‖ ≤ 8*ε*(1+‖r'‖) := by
  have eqn : (r-r')*B = (r*B-r'*B') - r'*(B-B') := by ring
  have h := norm_sub_le (r*B-r'*B') (r'*(B-B'))
  rw [← eqn, Complex.norm_mul, Complex.norm_mul] at h
  have h1 := mul_le_mul_of_nonneg_left den (norm_nonneg (r-r'))
  have h2 := mul_le_mul_of_nonneg_left den_close (norm_nonneg r')
  linarith

end
end CollatzConjecture.JacobiCofactorReadings
