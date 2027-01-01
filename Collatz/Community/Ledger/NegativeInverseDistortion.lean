import Mathlib

/-!
# Exact distortion identity for negative inverse paths (n-44e78e9066)

For `F(v) = v/2` (even), `(3v-1)/2` (odd) on positive magnitudes (`T(-v) = -F(v)`), inverse
steps are `D : v ↦ 2v` and `I : v ↦ (2v+1)/3`. Along a word `w` (`true = I`) the terminal value
equals the linear prediction `v · 2^#D · (2/3)^#I` times `P = ∏_{I inputs u} (1 + 1/(2u))`.
-/

namespace CollatzConjecture.NegativeInverseDistortion

/-- One inverse step: `true = I : v ↦ (2v+1)/3`, `false = D : v ↦ 2v`. -/
def step : Bool → ℚ → ℚ
  | true, v => (2 * v + 1) / 3
  | false, v => 2 * v

/-- Endpoint of the inverse word. -/
def run : List Bool → ℚ → ℚ
  | [], v => v
  | b :: w, v => run w (step b v)

/-- Distortion `P = ∏ (1 + 1/(2u))` over the `I` inputs `u` along the path. -/
def distortion : List Bool → ℚ → ℚ
  | [], _ => 1
  | true :: w, v => (1 + 1 / (2 * v)) * distortion w (step true v)
  | false :: w, v => distortion w (step false v)

/-- Sum `∑ 1/(2u)` over the `I` inputs. -/
def logBound : List Bool → ℚ → ℚ
  | [], _ => 0
  | true :: w, v => 1 / (2 * v) + logBound w (step true v)
  | false :: w, v => logBound w (step false v)

theorem step_pos {b : Bool} {v : ℚ} (hv : 0 < v) : 0 < step b v := by
  cases b <;> simp only [step] <;> positivity

/-- No inverse step shrinks by more than the factor `2/3`. -/
theorem step_ge {b : Bool} {v : ℚ} (hv : 0 < v) : 2 / 3 * v ≤ step b v := by
  cases b <;> simp only [step] <;> linarith

/-- The I step is the linear prediction times `1 + 1/(2u)`. -/
theorem step_true_eq {v : ℚ} (hv : v ≠ 0) : step true v = 2 / 3 * v * (1 + 1 / (2 * v)) := by
  simp only [step]; field_simp

/-- Exact identity: endpoint = `v · 2^#D · (2/3)^#I · P`. -/
theorem run_eq : ∀ (w : List Bool) (v : ℚ), 0 < v →
    run w v = v * 2 ^ w.count false * (2 / 3) ^ w.count true * distortion w v
  | [], v, _ => by simp [run, distortion]
  | true :: w, v, hv => by
    have ih := run_eq w (step true v) (step_pos hv)
    have e : run (true :: w) v = run w (step true v) := rfl
    have c1 : (true :: w).count true = w.count true + 1 := by simp
    have c2 : (true :: w).count false = w.count false := by simp
    rw [e, ih, c1, c2]
    simp only [distortion]
    generalize distortion w (step true v) = d
    rw [step_true_eq hv.ne', pow_succ]
    ring
  | false :: w, v, hv => by
    have ih := run_eq w (step false v) (step_pos hv)
    have e : run (false :: w) v = run w (step false v) := rfl
    have c1 : (false :: w).count true = w.count true := by simp
    have c2 : (false :: w).count false = w.count false + 1 := by simp
    rw [e, ih, c1, c2]
    simp only [distortion]
    generalize distortion w (step false v) = d
    simp only [step, pow_succ]
    ring

theorem distortion_pos : ∀ (w : List Bool) (v : ℚ), 0 < v → 0 < distortion w v
  | [], _, _ => by simp [distortion]
  | true :: w, v, hv => by
    simp only [distortion]
    exact mul_pos (by positivity) (distortion_pos w _ (step_pos hv))
  | false :: w, v, hv => distortion_pos w _ (step_pos hv)

theorem one_le_distortion : ∀ (w : List Bool) (v : ℚ), 0 < v → 1 ≤ distortion w v
  | [], _, _ => by simp [distortion]
  | true :: w, v, hv => by
    simp only [distortion]
    have h0 : (0 : ℚ) < 1 / (2 * v) := by positivity
    have h1 : (1 : ℚ) ≤ 1 + 1 / (2 * v) := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_distortion w _ (step_pos hv))
  | false :: w, v, hv => one_le_distortion w _ (step_pos hv)

/-- `ln P ≤ ∑ 1/(2u)`: the distortion is at most `exp` of the reciprocal sum. -/
theorem distortion_le_exp : ∀ (w : List Bool) (v : ℚ), 0 < v →
    (distortion w v : ℝ) ≤ Real.exp (logBound w v)
  | [], _, _ => by simp [distortion, logBound]
  | true :: w, v, hv => by
    simp only [distortion, logBound]
    push_cast
    rw [Real.exp_add]
    have h1 : (1 : ℝ) + 1 / (2 * v) ≤ Real.exp (1 / (2 * v)) := by
      have := Real.add_one_le_exp (1 / (2 * (v : ℝ))); linarith
    have h2 := distortion_le_exp w (step true v) (step_pos hv)
    have h0 : (0 : ℝ) ≤ distortion w (step true v) := by
      exact_mod_cast (distortion_pos w _ (step_pos hv)).le
    have hp : (0 : ℝ) ≤ 1 + 1 / (2 * v) := by
      have : (0 : ℝ) < v := by exact_mod_cast hv
      positivity
    exact mul_le_mul h1 h2 h0 (Real.exp_pos _).le
  | false :: w, v, hv => distortion_le_exp w _ (step_pos hv)

/-- An integral `I` step needs the input `u ≡ 1 (mod 3)`, i.e. `u = 3k+1`. -/
theorem I_integral_iff (u : ℕ) : 3 ∣ 2 * u + 1 ↔ u % 3 = 1 := by omega

end CollatzConjecture.NegativeInverseDistortion
