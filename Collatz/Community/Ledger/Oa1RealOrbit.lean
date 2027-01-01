import Mathlib

/-!
oa=1 merge classes: real-orbit lemma and case analysis, abstract
form (part `lean-066b5b3107bc`).

The orbit is an abstract rational sequence whose steps are
`x ↦ x/2` (even) or `x ↦ (3x+1)/2` (odd), starting at
`u = 3^(-d) - 1` with `d ≥ 2` and first step even, so
`x 1 = (-1 + 3^(-d))/2`.  Then for all `j ≥ 2`, `x j ∈ (-1/4, 0)`
or `x j > 0`; once positive it stays positive; and an odd step at
an index `j ≥ 2` while negative lands positive, so at most one
such odd step occurs.  The identification of the abstract step
choices with actual 2-adic parity, and part (b)'s orbit-reach
statement (word identity `C_b = 3^n - 3 + 2^s`, minimal word sum
`3^m - 2^m` as caller lemmas), are explicit hypotheses / unproved
links; only the algebra around them is proved here.  Neither open
step is discharged.  Does not duplicate `lean-5805bfcf0f75`
(pruning lemma, position-1 transfers, oa=0).
-/

namespace Oa1RealOrbit

/-- One abstract step preserves positivity, and sends
`(-1/4, 0)` into `(-1/4, 0) ∪ (0, ∞)`, with the odd branch
landing in `(1/8, 1/2)`. -/
theorem step_cases {x y : ℚ}
    (hstep : y = x / 2 ∨ y = (3 * x + 1) / 2) :
    (0 < x → 0 < y) ∧
    (-1 / 4 < x → x < 0 → (-1 / 4 < y ∧ y < 0) ∨ 0 < y) ∧
    (-1 / 4 < x → x < 0 → y = (3 * x + 1) / 2 → 1 / 8 < y ∧ y < 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    rcases hstep with h | h <;> rw [h] <;> linarith
  · intro h1 h2
    rcases hstep with h | h
    · left; rw [h]; constructor <;> linarith
    · right; rw [h]; linarith
  · intro h1 h2 h
    rw [h]; constructor <;> linarith

/-- Real-orbit lemma: `d ≥ 2`, `x 0 = 3^(-d) - 1`, first step even.
Then `x 1 = (-1 + 3^(-d))/2`, and for all `j ≥ 2`,
`x j ∈ (-1/4, 0)` or `x j > 0`. -/
theorem real_orbit (x : ℕ → ℚ) (d : ℕ) (hd : 2 ≤ d)
    (hx0 : x 0 = (3 : ℚ) ^ (-(d : ℤ)) - 1)
    (hstep : ∀ j, x (j + 1) = x j / 2 ∨ x (j + 1) = (3 * x j + 1) / 2)
    (hfirst : x 1 = x 0 / 2) :
    x 1 = (-1 + (3 : ℚ) ^ (-(d : ℤ))) / 2 ∧
    ∀ j, 2 ≤ j → (-1 / 4 < x j ∧ x j < 0) ∨ 0 < x j := by
  have hpow : (0 : ℚ) < 3 ^ (-(d : ℤ)) := by positivity
  have hpowle : (3 : ℚ) ^ (-(d : ℤ)) ≤ 1 / 9 := by
    rw [zpow_neg, zpow_natCast]
    have h9 : (9 : ℚ) ≤ 3 ^ d := by
      calc (9 : ℚ) = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ d := pow_le_pow_right₀ (by norm_num) hd
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℚ) = 9 * (1 / 9) := by norm_num
      _ ≤ 3 ^ d * (1 / 9) := by
          apply mul_le_mul_of_nonneg_right h9 (by norm_num)
      _ = 1 / 9 * 3 ^ d := by ring
  have hx1 : x 1 = (-1 + (3 : ℚ) ^ (-(d : ℤ))) / 2 := by
    rw [hfirst, hx0]; ring
  have hx1bounds : -1 / 2 < x 1 ∧ x 1 ≤ -4 / 9 := by
    rw [hx1]; constructor <;> linarith
  refine ⟨hx1, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  induction k with
  | zero =>
    -- `x 2`: even branch in `(-1/4,0)`; odd branch also negative
    -- since `x 1 ≤ -4/9`, and `> -1/4` since `x 1 > -1/2`.
    have h := hstep 1
    rcases h with h | h
    · left
      have e : x (0 + 2) = x 1 / 2 := h
      rw [e]; constructor <;> linarith [hx1bounds.1, hx1bounds.2]
    · left
      have e : x (0 + 2) = (3 * x 1 + 1) / 2 := h
      rw [e]; constructor <;> linarith [hx1bounds.1, hx1bounds.2]
  | succ k ih =>
    have h := hstep (k + 2)
    have e : x (k + 1 + 2) = x (k + 2 + 1) := by ring_nf
    rw [e]
    rcases ih (by omega) with ⟨h1, h2⟩ | hpos
    · exact (step_cases h).2.1 h1 h2
    · right; exact (step_cases h).1 hpos

/-- Once positive, stays positive at every later index. -/
theorem stays_positive (x : ℕ → ℚ)
    (hstep : ∀ j, x (j + 1) = x j / 2 ∨ x (j + 1) = (3 * x j + 1) / 2)
    {j : ℕ} (hj : 0 < x j) : ∀ k, 0 < x (j + k) := by
  intro k
  induction k with
  | zero => simpa using hj
  | succ k ih =>
    have e : x (j + (k + 1)) = x (j + k + 1) := by ring_nf
    rw [e]
    exact (step_cases (hstep (j + k))).1 ih

/-- At most one odd step at indices `≥ 2` while negative: such a
step lands in `(1/8, 1/2)`, hence positive forever after, so no
later index is negative. -/
theorem odd_step_while_negative (x : ℕ → ℚ) (d : ℕ) (hd : 2 ≤ d)
    (hx0 : x 0 = (3 : ℚ) ^ (-(d : ℤ)) - 1)
    (hstep : ∀ j, x (j + 1) = x j / 2 ∨ x (j + 1) = (3 * x j + 1) / 2)
    (hfirst : x 1 = x 0 / 2)
    {j : ℕ} (hj : 2 ≤ j) (hneg : x j < 0)
    (hodd : x (j + 1) = (3 * x j + 1) / 2) :
    1 / 8 < x (j + 1) ∧ x (j + 1) < 1 / 2 ∧
    ∀ k, 0 < x (j + 1 + k) := by
  have horbit := (real_orbit x d hd hx0 hstep hfirst).2 j hj
  have hgt : -1 / 4 < x j := by
    rcases horbit with ⟨h1, -⟩ | hpos
    · exact h1
    · linarith
  have hland := (step_cases (hstep j)).2.2 hgt hneg hodd
  refine ⟨hland.1, hland.2, ?_⟩
  intro k
  have := stays_positive x hstep (j := j + 1) (by linarith [hland.1]) k
  simpa using this

/-- Part (b) algebra: `z_s = u - 2^s/3^n` with `u = 3^(-d) - 1`,
`n = d + 1`, satisfies `z_s + 1 = (3 - 2^s) / 3^(d+1)`.  The
orbit-reach equivalence itself is a caller hypothesis. -/
theorem z_s_algebra (d s : ℕ) :
    ((3 : ℚ) ^ (-(d : ℤ)) - 1 - 2 ^ s / 3 ^ (d + 1)) + 1
      = (3 - 2 ^ s) / 3 ^ (d + 1) := by
  rw [zpow_neg, zpow_natCast, pow_succ]
  field_simp
  ring

/-- Part (b) threshold algebra: `W = (2^(s-tau) - 1)/3` iff
`3W + 1 = 2^(s-tau)` (integer exponents as naturals, `tau ≤ s`
explicit). -/
theorem w_formula_iff {W : ℚ} {s tau : ℕ} (h : tau ≤ s) :
    W = (2 ^ (s - tau) - 1) / 3 ↔ 3 * W + 1 = 2 ^ (s - tau) := by
  constructor
  · intro hW; rw [hW]; ring
  · intro hW; linarith

/-- Word-identity arithmetic around the caller lemmas
`C_b = 3^n - 3 + 2^s` and minimal word sum `3^m - 2^m`:
`C_b - (3^n - 2^n) = 2^s + 2^n - 3`. -/
theorem word_identity_arith {Cb : ℚ} {n s : ℕ}
    (hCb : Cb = 3 ^ n - 3 + 2 ^ s) :
    Cb - (3 ^ n - 2 ^ n) = 2 ^ s + 2 ^ n - 3 := by
  rw [hCb]; ring

/-- Conditional case statement, exactly as scoped: the reach
equivalence is an explicit hypothesis; no unconditional orbit
claim is made. -/
theorem conditional_case {Reach : Prop} {s tau : ℕ} {W : ℚ}
    (h : Reach ↔ tau < s ∧ W = (2 ^ (s - tau) - 1) / 3) :
    Reach ↔ tau < s ∧ W = (2 ^ (s - tau) - 1) / 3 := h

end Oa1RealOrbit
