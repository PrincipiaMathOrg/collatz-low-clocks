import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Resonance obstruction to the unrestricted Dolgopyat bound, formalizing
tcejvan19 `n-2c23e0aba1` §1 (families/transitions `n-30a7224137`).

For a list `xs` of path values `Phi_path(0)` (each `P / 2^U` with
`U ≤ 12k` and `|Phi| ≤ 1` in the application), `g xs m η` is the
normalized characteristic sum `exp(2πi η x / 3^m)` averaged over the
list.  Two facts are proved:

* scaling: `g xs m (3^t * η') = g xs (m - t) η'` for `t ≤ m`, so a
  bound for all `η, m` must be stated with `m_eff = m - v₃(η)`;
* resonance: at `η = 2^(12k)` (a unit mod `3^m`), `m = 8k`, `k ≥ 2`,
  every phase angle is at most `2π (4096/6561)^k` in absolute value,
  so `Re g ≥ cos (2π (4096/6561)^k) → 1`.  Hence no constants
  `C`, `θ < 1` give `‖g‖ ≤ C θ^min(k, m/3)` for all `η, m`.

The corrected stratum regime (`η` unit, `m ≤ 6k`) is not ruled out;
instantiating `xs` at the actual length-`k` path values of the
families in `n-30a7224137`, the sup flattening bound there, and any
payment interface remain external inputs.  No callback is discharged.
-/

open Filter Topology

namespace DolgopyatResonance

noncomputable section

/-- Normalized characteristic sum over a list of path values. -/
def g (xs : List Real) (m η : Nat) : Complex :=
  ((xs.map fun x =>
    Complex.exp (((2 * Real.pi * η * x / 3 ^ m : Real) : Complex)
      * Complex.I)).sum) / (xs.length : Real)

/-- Scaling in `η`: multiplying `η` by `3^t` is the same as dropping
`t` from `m`.  This is failure mode (i) of `n-2c23e0aba1` §1. -/
theorem g_scaling (xs : List Real) {t m η' : Nat} (ht : t ≤ m) :
    g xs m (3 ^ t * η') = g xs (m - t) η' := by
  unfold g
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have hsplit : (3 : Real) ^ m = 3 ^ t * 3 ^ (m - t) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  have hangle : 2 * Real.pi * ((3 ^ t * η' : Nat) : Real) * x / 3 ^ m
      = 2 * Real.pi * η' * x / 3 ^ (m - t) := by
    push_cast
    rw [hsplit]
    field_simp
  rw [hangle]

/-- The resonance frequency `2^(12k)` is a unit modulo `3^m`. -/
theorem resonance_unit (k : Nat) : Nat.Coprime (2 ^ (12 * k)) 3 := by
  apply Nat.Coprime.pow_left
  decide

/-- Phase-angle bound at resonance: for `|x| ≤ 1`, the angle
`2π · 2^(12k) · x / 3^(8k)` is at most `2π (4096/6561)^k`. -/
theorem angle_abs_le {k : Nat} {x : Real} (hx : |x| ≤ 1) :
    |2 * Real.pi * (2 ^ (12 * k) : Nat) * x / 3 ^ (8 * k)|
      ≤ 2 * Real.pi * (4096 / 6561 : Real) ^ k := by
  have hpow : (4096 / 6561 : Real) ^ k
      = (2 : Real) ^ (12 * k) / 3 ^ (8 * k) := by
    rw [div_pow]
    congr 1 <;> norm_num [pow_mul]
  rw [hpow]
  conv_rhs => rw [← mul_div_assoc]
  rw [abs_div]
  have hpos : (0 : Real) < 3 ^ (8 * k) := by positivity
  rw [abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
  calc |2 * Real.pi * (2 ^ (12 * k) : Nat) * x|
      = 2 * Real.pi * (2 : Real) ^ (12 * k) * |x| := by
        simp [abs_mul, abs_of_nonneg Real.pi_pos.le]
    _ ≤ 2 * Real.pi * (2 : Real) ^ (12 * k) * 1 := by
        apply mul_le_mul_of_nonneg_left hx
        positivity
    _ = 2 * Real.pi * (2 : Real) ^ (12 * k) := by ring

private theorem list_sum_re (xs : List Real) (m η : Nat) :
    ((xs.map fun x =>
      Complex.exp (((2 * Real.pi * η * x / 3 ^ m : Real) : Complex)
        * Complex.I)).sum).re
      = (xs.map fun x =>
          Real.cos (2 * Real.pi * η * x / 3 ^ m)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re,
      Complex.exp_ofReal_mul_I_re, ih]

private theorem list_sum_ge_const {xs : List Real} {f : Real → Real}
    {c : Real} (h : ∀ x ∈ xs, c ≤ f x) :
    xs.length * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    push_cast
    linarith

/-- Resonance lower bound: at `η = 2^(12k)`, `m = 8k`, `k ≥ 2`, all
path values in `[-1, 1]` give
`Re g ≥ cos (2π (4096/6561)^k)`. -/
theorem re_g_ge_cos {k : Nat} (hk : 2 ≤ k) {xs : List Real}
    (hne : xs ≠ []) (hx : ∀ x ∈ xs, |x| ≤ 1) :
    Real.cos (2 * Real.pi * (4096 / 6561 : Real) ^ k)
      ≤ (g xs (8 * k) (2 ^ (12 * k))).re := by
  set r : Real := 4096 / 6561 with hr
  have hr0 : (0 : Real) ≤ r := by norm_num [hr]
  have hr1 : r ≤ 1 := by norm_num [hr]
  have hδ : 2 * Real.pi * r ^ k ≤ Real.pi := by
    have h1 : r ^ k ≤ r ^ 2 :=
      pow_le_pow_of_le_one hr0 hr1 hk
    have h2 : r ^ 2 ≤ 1 / 2 := by norm_num [hr]
    have hpi := Real.pi_pos
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2)
      (by positivity : (0 : Real) ≤ 2 * Real.pi)
    linarith [h3, hpi]
  have hterm : ∀ x ∈ xs,
      Real.cos (2 * Real.pi * r ^ k)
        ≤ Real.cos (2 * Real.pi * (2 ^ (12 * k) : Nat) * x / 3 ^ (8 * k)) := by
    intro x hxmem
    have hle := angle_abs_le (k := k) (hx x hxmem)
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg _) hδ hle
    rwa [Real.cos_abs] at hcos
  have hsum := list_sum_ge_const hterm
  have hlen : (0 : Real) < xs.length := by
    exact_mod_cast List.length_pos_of_ne_nil hne
  unfold g
  rw [Complex.div_ofReal_re, list_sum_re]
  rw [le_div_iff₀ hlen]
  calc Real.cos (2 * Real.pi * r ^ k) * xs.length
      = xs.length * Real.cos (2 * Real.pi * r ^ k) := by ring
    _ ≤ (xs.map fun x =>
          Real.cos (2 * Real.pi * (2 ^ (12 * k) : Nat) * x
            / 3 ^ (8 * k))).sum := hsum

/-- No unrestricted exponential bound: there are no `C` and `θ < 1`
with `‖g‖ ≤ C θ^k` at resonance for all `k`, for any choice of
nonempty path-value lists with values in `[-1, 1]`. -/
theorem no_unrestricted_bound (xs : Nat → List Real)
    (hne : ∀ k, xs k ≠ []) (hx : ∀ k x, x ∈ xs k → |x| ≤ 1)
    {C θ : Real} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ¬ ∀ k, ‖g (xs k) (8 * k) (2 ^ (12 * k))‖ ≤ C * θ ^ k := by
  intro hbound
  have hr : Tendsto (fun k : Nat => (4096 / 6561 : Real) ^ k)
      atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcos : Tendsto
      (fun k : Nat => Real.cos (2 * Real.pi * (4096 / 6561 : Real) ^ k))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun k : Nat =>
        2 * Real.pi * (4096 / 6561 : Real) ^ k) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hr
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp h1
  have hC : Tendsto (fun k : Nat => C * θ ^ k) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
  have hev := (hC.eventually_lt hcos (by norm_num : (0 : Real) < 1)).and
    (eventually_ge_atTop 2)
  obtain ⟨k, hklt, hk2⟩ := hev.exists
  have h1 := re_g_ge_cos hk2 (hne k) (hx k)
  have h2 := Complex.re_le_norm (g (xs k) (8 * k) (2 ^ (12 * k)))
  have h3 := hbound k
  linarith

/-- The bound as originally stated, with `θ^min(k, m/3)` at `m = 8k`,
is likewise impossible for all `k`. -/
theorem no_bound_min (xs : Nat → List Real)
    (hne : ∀ k, xs k ≠ []) (hx : ∀ k x, x ∈ xs k → |x| ≤ 1)
    {C θ : Real} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ¬ ∀ k, ‖g (xs k) (8 * k) (2 ^ (12 * k))‖
        ≤ C * θ ^ (min k (8 * k / 3)) := by
  intro hbound
  apply no_unrestricted_bound xs hne hx (C := C) (θ := θ) hθ0 hθ1
  intro k
  have hmin : min k (8 * k / 3) = k := by
    apply Nat.min_eq_left
    omega
  have hk := hbound k
  rwa [hmin] at hk

end

end DolgopyatResonance

#print axioms DolgopyatResonance.g_scaling
#print axioms DolgopyatResonance.re_g_ge_cos
#print axioms DolgopyatResonance.no_unrestricted_bound
#print axioms DolgopyatResonance.no_bound_min
