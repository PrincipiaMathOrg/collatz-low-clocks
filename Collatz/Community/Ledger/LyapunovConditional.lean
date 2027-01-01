import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxRecDepth 8192

/-!
# Lyapunov (W)/(DIAG) bounds conditional on the (R'') p1 envelope

Conditional arithmetic core: from the per-step ratio bound
`c (d+1) ≤ (0.545/r) * c d` (the `sup Sf/f ≤ 0.545` supersolution
input, kept as an explicit hypothesis since `S`, `f`, `g` are not
pinned in the source notes) and `c 0 ≤ 0.532/r`, induction gives
`c d ≤ (0.532/r) * (0.545/r)^d`.  Also `alpha = log2 3 - 1 ∈
(0.58, 0.59)` exactly, p1-envelope consequences, and the `D_L` form.
-/

namespace CollatzConjecture.LyapunovConditional

theorem cd_bound {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc0 : c 0 ≤ 0.532 / r)
    (hstep : ∀ d, c (d + 1) ≤ (0.545 / r) * c d)
    (hcnn : ∀ d, 0 ≤ c d) (d : ℕ) :
    c d ≤ (0.532 / r) * (0.545 / r) ^ d := by
  induction d with
  | zero => simpa using hc0
  | succ d ih =>
    have hratio : (0 : ℝ) ≤ 0.545 / r := by positivity
    calc c (d + 1) ≤ (0.545 / r) * c d := hstep d
      _ ≤ (0.545 / r) * ((0.532 / r) * (0.545 / r) ^ d) :=
          mul_le_mul_of_nonneg_left ih hratio
      _ = (0.532 / r) * (0.545 / r) ^ (d + 1) := by
          rw [pow_succ]
          ring

/-- `alpha = log₂ 3 - 1 ∈ (0.58, 0.59)`, from `2^158 < 3^100 < 2^159`. -/
theorem alpha_bounds :
    (0.58 : ℝ) < Real.log 3 / Real.log 2 - 1 ∧
    Real.log 3 / Real.log 2 - 1 < 0.59 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (158 : ℝ) * Real.log 2 < 100 * Real.log 3 := by
    have h : (2 : ℝ) ^ 158 < 3 ^ 100 := by
      have hN : (2 : ℕ) ^ 158 < 3 ^ 100 := by decide +kernel
      exact_mod_cast hN
    have hlog := Real.log_lt_log (by positivity : (0:ℝ) < 2 ^ 158) h
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have h2 : (100 : ℝ) * Real.log 3 < 159 * Real.log 2 := by
    have h : (3 : ℝ) ^ 100 < 2 ^ 159 := by
      have hN : (3 : ℕ) ^ 100 < 2 ^ 159 := by decide +kernel
      exact_mod_cast hN
    have hlog := Real.log_lt_log (by positivity : (0:ℝ) < 3 ^ 100) h
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog2]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog2]
    linarith

/-- p1 envelope consequence: `p1 h ≤ 0.631 + 0.52/(1+h)`, and at
`h ≥ 1` this is `≤ 0.891`; the sharper `p1 1 = 0.842` is separate. -/
theorem p1_envelope {p1 : ℝ → ℝ} {h : ℝ} (hh : 1 ≤ h)
    (henv : p1 h - 0.631 ≤ 0.52 / (1 + h)) :
    p1 h ≤ 0.631 + 0.52 / (1 + h) ∧ p1 h ≤ 0.891 := by
  refine ⟨by linarith, ?_⟩
  have h1 : (0 : ℝ) < 1 + h := by linarith
  have h2 : 0.52 / (1 + h) ≤ 0.52 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-- `D_L` form: polynomial factor times geometric decay, monotone in
the polynomial bound. -/
theorem DL_form {DL h P : ℝ} {L : ℕ} (hh : 0 ≤ h)
    (hDL : DL ≤ 1.14 * ((1 + h + 0.59 * L) / (1 + h)) ^ 2 *
      (0.545 : ℝ) ^ L)
    (hP : ((1 + h + 0.59 * L) / (1 + h)) ^ 2 ≤ P) (hP0 : 0 ≤ P) :
    DL ≤ 1.14 * P * (0.545 : ℝ) ^ L := by
  apply le_trans hDL
  have hpow : (0 : ℝ) ≤ (0.545 : ℝ) ^ L := by positivity
  have hsq : (0 : ℝ) ≤ ((1 + h + 0.59 * L) / (1 + h)) ^ 2 := by
    positivity
  calc 1.14 * ((1 + h + 0.59 * L) / (1 + h)) ^ 2 * (0.545 : ℝ) ^ L
      ≤ 1.14 * P * (0.545 : ℝ) ^ L := by
        apply mul_le_mul_of_nonneg_right _ hpow
        linarith

#print axioms cd_bound
#print axioms alpha_bounds
#print axioms p1_envelope
#print axioms DL_form

end CollatzConjecture.LyapunovConditional
