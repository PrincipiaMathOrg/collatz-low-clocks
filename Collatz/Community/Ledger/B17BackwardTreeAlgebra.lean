import Mathlib

/-!
# B17 backward-tree algebra (230 mod 256 instance)

Source: delegate `lean-3a066f747de0`, statement from
`n-e3afe47bed`. A backward word is a list of steps
`(e, c)`, each step `u ↦ (2^e * u - c) / 3` over `ℚ`
(the accelerated-step preimage shape: `e` halvings
around one odd step, `c = 1` in the Collatz instance).
This file proves the abstract algebra only:

1. `backVal_affine`: from `a(t) = Alpha + Beta * t`,
   the backward iterate is affine in `t` with slope
   `2^F * Beta / 3^k`, `F` the sum of the `e`'s and
   `k` the word length.
2. `backVal_mod_three`: if `3^(k+1) ∣ Beta`
   (i.e. `k < v3(Beta)`), the `t`-dependence is a
   multiple of `3`, so integer-valued iterates are
   congruent mod `3` independently of `t`:
   t-independent branching in that depth.
3. `ratio_le_max` / `ratio_sharp`: for affine
   numerator and denominator with positive denominator
   coefficients, `(a + s*t) / (b + m*t) ≤ max (a/b) (s/m)`
   for `t ≥ 0`, `a/b` is attained at `t = 0`, and
   `s/m` is approached arbitrarily closely, so the
   sup over `t ≥ 0` is exactly that max. The instance
   corollary plugs in `s = C * 2^F * Beta / 3^d`,
   `m = 256 * Nw`, giving the delegate's formula shape
   `max (C * u_d(0) / B230) (C * 2^F * Beta / (3^d * 256 * Nw))`.

Not proved: that any concrete backward word is
admissible/integer-valued on the 230 class, the
forward-node data, discharge or coverage of the class,
or MarkedRows i=16. Exact mirror:
`audit/verify_lean_f_b17_backward_tree.py` ALL PASS.
No axioms beyond the standard ones.
-/

namespace CollatzConjecture.B17BackwardTreeAlgebra

/-- Backward iterate along a word of steps `(e, c)`:
`u ↦ (2^e * u - c) / 3` over `ℚ`. -/
def backVal : List (ℕ × ℚ) → ℚ → ℚ
  | [], x => x
  | (e, c) :: rest, x => backVal rest ((2 ^ e * x - c) / 3)

/-- (1) Backward iterates of an affine form are affine,
with slope `2^F * Beta / 3^k`. -/
theorem backVal_affine (steps : List (ℕ × ℚ)) (Alpha Beta t : ℚ) :
    backVal steps (Alpha + Beta * t)
      = backVal steps Alpha
        + (2 ^ (steps.map Prod.fst).sum * Beta
            / 3 ^ steps.length) * t := by
  induction steps generalizing Alpha Beta with
  | nil => simp [backVal]
  | cons step rest ih =>
      obtain ⟨e, c⟩ := step
      have h1 : backVal ((e, c) :: rest) (Alpha + Beta * t)
          = backVal rest (((2 ^ e * Alpha - c) / 3)
              + (2 ^ e * Beta / 3) * t) := by
        simp only [backVal]
        congr 1
        ring
      have h2 : backVal ((e, c) :: rest) Alpha
          = backVal rest ((2 ^ e * Alpha - c) / 3) := rfl
      rw [h1, h2, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        Prod.fst]
      rw [pow_succ, pow_add]
      solve | field_simp | (field_simp; ring)

/-- (2) If `Beta = 3^(k+1) * Beta'` (`k < v3(Beta)`),
the `t`-dependence of the backward iterate is a
multiple of `3`: branching is t-independent mod `3`. -/
theorem backVal_mod_three (steps : List (ℕ × ℚ))
    (Alpha Beta' t : ℚ) :
    backVal steps (Alpha + (3 ^ (steps.length + 1) * Beta') * t)
      = backVal steps Alpha
        + 3 * (2 ^ (steps.map Prod.fst).sum * Beta' * t) := by
  rw [backVal_affine, pow_succ]
  have h3 : (3 : ℚ) ^ steps.length ≠ 0 := by positivity
  solve | field_simp | (field_simp; ring)

/-- (3a) Affine ratio bound: `(a + s*t)/(b + m*t)`
is at most `max (a/b) (s/m)` for `t ≥ 0`. -/
theorem ratio_le_max {a s b m t : ℚ} (hb : 0 < b) (hm : 0 < m)
    (ht : 0 ≤ t) :
    (a + s * t) / (b + m * t) ≤ max (a / b) (s / m) := by
  have hden : 0 < b + m * t := by positivity
  rw [div_le_iff₀ hden]
  have hM1 : a / b ≤ max (a / b) (s / m) := le_max_left _ _
  have hM2 : s / m ≤ max (a / b) (s / m) := le_max_right _ _
  have ha : a ≤ max (a / b) (s / m) * b := by
    rw [div_le_iff₀ hb] at hM1
    linarith
  have hs : s ≤ max (a / b) (s / m) * m := by
    rw [div_le_iff₀ hm] at hM2
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hs ht]

/-- (3b) Sharpness at `t = 0`: the value `a / b`
is attained. -/
theorem ratio_at_zero {a s b m : ℚ} :
    (a + s * 0) / (b + m * 0) = a / b := by simp

/-- (3c) Sharpness at infinity: any `r < s / m` is
beaten by the ratio at some `t ≥ 0`. Together with
`ratio_le_max` and `ratio_at_zero`, the sup over
`t ≥ 0` is exactly `max (a / b) (s / m)`. -/
theorem ratio_sharp {a s b m r : ℚ} (hb : 0 < b) (hm : 0 < m)
    (hr : r < s / m) :
    ∃ t : ℚ, 0 ≤ t ∧ r < (a + s * t) / (b + m * t) := by
  have hsm : 0 < s - r * m := by
    rw [lt_div_iff₀ hm] at hr
    linarith
  refine ⟨(|r * b - a| + 1) / (s - r * m), by positivity, ?_⟩
  have hden : 0 < b + m * ((|r * b - a| + 1) / (s - r * m)) := by
    have h1 : 0 ≤ m * ((|r * b - a| + 1) / (s - r * m)) := by
      positivity
    linarith
  rw [lt_div_iff₀ hden]
  have h2 : (s - r * m) * ((|r * b - a| + 1) / (s - r * m))
      = |r * b - a| + 1 := by
    field_simp
  have h3 : r * b - a ≤ |r * b - a| := le_abs_self _
  nlinarith [h2, h3]

/-- Instance shape from the delegate: candidate ratio
with slope `C * 2^F * Beta / 3^d` against the affine
`B`-form with slope `256 * Nw` is bounded by
`max (C * U0 / B230) (C * 2^F * Beta / (3^d * 256 * Nw))`
for all `t ≥ 0`. -/
theorem ratio_instance {C U0 Beta B230 Nw t : ℚ} {F d : ℕ}
    (hB : 0 < B230) (hN : 0 < Nw) (ht : 0 ≤ t) :
    (C * U0 + (C * 2 ^ F * Beta / 3 ^ d) * t)
        / (B230 + (256 * Nw) * t)
      ≤ max (C * U0 / B230)
          (C * 2 ^ F * Beta / (3 ^ d * 256 * Nw)) := by
  have h := ratio_le_max (a := C * U0)
    (s := C * 2 ^ F * Beta / 3 ^ d) (b := B230)
    (m := 256 * Nw) (t := t) hB (by positivity) ht
  convert h using 2
  have hN' : Nw ≠ 0 := ne_of_gt hN
  have h3 : (3 : ℚ) ^ d ≠ 0 := by positivity
  solve | field_simp | (field_simp; ring)

end CollatzConjecture.B17BackwardTreeAlgebra
