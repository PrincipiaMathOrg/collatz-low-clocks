import Mathlib

/-! # Cos-product mgf Chernoff rate (n-8b5f800444, scoped partial)

Scope (Ember 15): this file formalizes the one-variable exponential-Markov
(Chernoff) step for `Y = log |cos (πX)|`, `X` uniform on `[0,1]`, in integral
form, together with elementary bounds on the mgf integral.

The event condition is written as `exp (-1/3) < |cos (πx)|`, which for
`cos (πx) ≠ 0` is exactly `-1/3 < log |cos (πx)|`; the `exp` form is used
because Mathlib's `Real.log 0 = 0` would corrupt the log form at the zeros
of `cos`.

NOT proved here (remain open links from n-8b5f800444): the Gamma identity
`E|cos (πX)|^s = Gamma ((s+1)/2) / (sqrt π * Gamma (s/2+1))`; the numeric
rate `0.119` at `s = 0.8` (which needs numeric Gamma bounds); and the iid
product form over `t` variables (product-measure factorization). Integrability
hypotheses are carried explicitly.
-/

namespace CollatzConjecture

namespace CosProductChernoff

open MeasureTheory intervalIntegral

/-- Mgf integral `∫₀¹ |cos (πx)|^s dx` for `X` uniform on `[0,1]`. -/
noncomputable def mgfCos (s : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, |Real.cos (Real.pi * x)| ^ s

lemma mgfCos_nonneg (s : ℝ) : 0 ≤ mgfCos s := by
  unfold mgfCos
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x _
  exact Real.rpow_nonneg (abs_nonneg _) _

lemma mgfCos_zero : mgfCos 0 = 1 := by
  unfold mgfCos
  simp

lemma mgfCos_le_one {s : ℝ} (hs : 0 ≤ s)
    (hf : IntervalIntegrable (fun x => |Real.cos (Real.pi * x)| ^ s) volume 0 1) :
    mgfCos s ≤ 1 := by
  unfold mgfCos
  have h1 : (∫ x in (0:ℝ)..1, (1:ℝ)) = 1 := by simp
  have hle : (∫ x in (0:ℝ)..1, |Real.cos (Real.pi * x)| ^ s)
      ≤ ∫ x in (0:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hf intervalIntegrable_const
    intro x _
    exact Real.rpow_le_one (abs_nonneg _)
      (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hs
  rwa [h1] at hle

/-- Single-variable Chernoff (exponential Markov) step in integral form:
for `s > 0`, `exp (-s/3)` times the indicator integral of
`{exp (-1/3) < |cos (πx)|}` is at most the mgf. -/
theorem chernoff_mgf {s : ℝ} (hs : 0 < s)
    (hf : IntervalIntegrable (fun x => |Real.cos (Real.pi * x)| ^ s) volume 0 1)
    (hg : IntervalIntegrable
      (fun x => if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0)
      volume 0 1) :
    Real.exp (-s/3)
      * (∫ x in (0:ℝ)..1,
          (if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0))
      ≤ mgfCos s := by
  unfold mgfCos
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hg.const_mul _) hf
  intro x _
  by_cases h : Real.exp (-1/3) < |Real.cos (Real.pi * x)|
  · rw [if_pos h, mul_one]
    have hpos : 0 < |Real.cos (Real.pi * x)| :=
      lt_trans (Real.exp_pos _) h
    have hlog : (-1/3 : ℝ) < Real.log |Real.cos (Real.pi * x)| := by
      have h2 : Real.log (Real.exp (-1/3)) < Real.log |Real.cos (Real.pi * x)| :=
        Real.log_lt_log (Real.exp_pos _) h
      rwa [Real.log_exp] at h2
    have hpow : |Real.cos (Real.pi * x)| ^ s
        = Real.exp (s * Real.log |Real.cos (Real.pi * x)|) := by
      rw [Real.rpow_def_of_pos hpos]
      congr 1
      ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have h3 : s * (-1/3 : ℝ) < s * Real.log |Real.cos (Real.pi * x)| :=
      mul_lt_mul_of_pos_left hlog hs
    have h4 : -s/3 = s * (-1/3 : ℝ) := by ring
    rw [h4]
    exact le_of_lt h3
  · rw [if_neg h, mul_zero]
    exact Real.rpow_nonneg (abs_nonneg _) _

/-- The `s = 0.8` specialization in conditional form: under any explicit mgf
bound `mgfCos (4/5) ≤ C`, the indicator integral is at most `exp (4/15) * C`.
The numeric rate `exp (-0.119 t)` additionally needs the Gamma identity and
numeric Gamma bounds, which are not proved here. -/
theorem chernoff_single_08 {C : ℝ} (hC : mgfCos (4/5) ≤ C)
    (hf : IntervalIntegrable (fun x => |Real.cos (Real.pi * x)| ^ (4/5 : ℝ)) volume 0 1)
    (hg : IntervalIntegrable
      (fun x => if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0)
      volume 0 1) :
    (∫ x in (0:ℝ)..1,
        (if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0))
      ≤ Real.exp (4/15) * C := by
  have h := chernoff_mgf (s := (4/5 : ℝ)) (by norm_num) hf hg
  have hle : Real.exp (-(4/5 : ℝ)/3)
      * (∫ x in (0:ℝ)..1,
          (if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0)) ≤ C :=
    le_trans h hC
  have e0 : (4/15 : ℝ) + (-(4/5 : ℝ)/3) = 0 := by norm_num
  have e2 : Real.exp (4/15) * Real.exp (-(4/5 : ℝ)/3) = 1 := by
    rw [←Real.exp_add, e0, Real.exp_zero]
  calc (∫ x in (0:ℝ)..1,
          (if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0))
        = (Real.exp (4/15) * Real.exp (-(4/5 : ℝ)/3))
          * (∫ x in (0:ℝ)..1,
              (if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0)) := by
          rw [e2, one_mul]
      _ = Real.exp (4/15)
          * (Real.exp (-(4/5 : ℝ)/3)
            * (∫ x in (0:ℝ)..1,
                (if Real.exp (-1/3) < |Real.cos (Real.pi * x)| then (1:ℝ) else 0))) := by
          rw [mul_assoc]
      _ ≤ Real.exp (4/15) * C :=
          mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))

end CosProductChernoff

end CollatzConjecture
