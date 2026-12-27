import Mathlib

/- Two-level cycle exclusion, sign-persistence core
(alfredrossi Rotation comparisons part 29, note n-87a4d9ef0f;
checked skeleton n-6e854c492b).

Paper result, formalization in progress: this file lands only the
abstract integer sign core of section 2 of the note.  For the rank
second difference E with travel recurrence 2^b * E' = 3 * E + f and
ordinary forcing |f| <= 2, a nonzero sign persists forward and a
zero pulls back to a zero.  At the two wrap ranks the forcings lie
in [-1, 4] and [-5, 2]; a sign change ending there forces the exact
values E = -1 (resp. E = 1) with next value 0.  The gcd > 1 sign
argument is packaged as: nonzero differences of one strict sign
cannot sum to zero.

NOT established here: the cycle/template setup, the rank recurrence
derivation, E >= 0 for an actual cycle, the D_0 bound, the numeric
range 10^10 <= K <= 10^200 (to be replaced by explicit hypotheses
3^L > 4Z and dist(l*S, K*Z) > 2), and the three-level link.
Collatz is not proved; noNontrivialCycle is not discharged. -/

namespace CollatzConjecture.TwoLevelSignCore

/-- Positive sign persists: `2^b * E' = 3 * E + f`, `|f| <= 2`,
`E >= 1` forces `E' >= 1`. -/
theorem sign_pos_persist {b : ℕ} {E E' f : ℤ}
    (h : 2 ^ b * E' = 3 * E + f) (hf : |f| ≤ 2) (hE : 1 ≤ E) :
    1 ≤ E' := by
  by_contra hle
  push_neg at hle
  have hb : (0 : ℤ) ≤ 2 ^ b := by positivity
  have hnonpos : 2 ^ b * E' ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (by omega)
  have hf' : -2 ≤ f := neg_le_of_abs_le hf
  omega

/-- Negative sign persists: `2^b * E' = 3 * E + f`, `|f| <= 2`,
`E <= -1` forces `E' <= -1`. -/
theorem sign_neg_persist {b : ℕ} {E E' f : ℤ}
    (h : 2 ^ b * E' = 3 * E + f) (hf : |f| ≤ 2) (hE : E ≤ -1) :
    E' ≤ -1 := by
  by_contra hge
  push_neg at hge
  have hb : (0 : ℤ) ≤ 2 ^ b := by positivity
  have hnonneg : 0 ≤ 2 ^ b * E' :=
    mul_nonneg hb (by omega)
  have hf' : f ≤ 2 := le_of_abs_le hf
  omega

/-- A zero pulls back: `2^b * 0 = 3 * E + f` with `|f| <= 2`
forces `E = 0` (and then `f = 0`). -/
theorem zero_pullback {b : ℕ} {E f : ℤ}
    (h : 2 ^ b * 0 = 3 * E + f) (hf : |f| ≤ 2) :
    E = 0 ∧ f = 0 := by
  have hf1 : -2 ≤ f := neg_le_of_abs_le hf
  have hf2 : f ≤ 2 := le_of_abs_le hf
  constructor <;> omega

/-- Wrap forcing at rank -2: for `F, F', F'' ∈ {1, 2}`,
`F - 2 * F' + 2 * F'' ∈ [-1, 4]`. -/
theorem wrap_forcing_neg_two {F F' F'' : ℤ}
    (hF : 1 ≤ F ∧ F ≤ 2) (hF' : 1 ≤ F' ∧ F' ≤ 2)
    (hF'' : 1 ≤ F'' ∧ F'' ≤ 2) :
    -1 ≤ F - 2 * F' + 2 * F'' ∧ F - 2 * F' + 2 * F'' ≤ 4 := by
  constructor <;> omega

/-- Wrap forcing at rank -1: for `F, F', F'' ∈ {1, 2}`,
`F - 4 * F' + 2 * F'' ∈ [-5, 2]`. -/
theorem wrap_forcing_neg_one {F F' F'' : ℤ}
    (hF : 1 ≤ F ∧ F ≤ 2) (hF' : 1 ≤ F' ∧ F' ≤ 2)
    (hF'' : 1 ≤ F'' ∧ F'' ≤ 2) :
    -5 ≤ F - 4 * F' + 2 * F'' ∧ F - 4 * F' + 2 * F'' ≤ 2 := by
  constructor <;> omega

/-- Ending a negative run at the -2 wrap (travel step divides by 4,
forcing in `[-1, 4]`) forces `E = -1` and next value `0`. -/
theorem wrap_neg_two_forced {E E' f : ℤ}
    (h : 4 * E' = 3 * E + f) (hf : -1 ≤ f ∧ f ≤ 4)
    (hE : E ≤ -1) (hE' : 0 ≤ E') :
    E = -1 ∧ E' = 0 := by
  constructor <;> omega

/-- Ending a positive run at the -1 wrap (travel step divides by 4,
forcing in `[-5, 2]`) forces `E = 1` and next value `0`. -/
theorem wrap_neg_one_forced {E E' f : ℤ}
    (h : 4 * E' = 3 * E + f) (hf : -5 ≤ f ∧ f ≤ 2)
    (hE : 1 ≤ E) (hE' : E' ≤ 0) :
    E = 1 ∧ E' = 0 := by
  constructor <;> omega

/-- Gcd-case sign core: nonzero integer differences of one strict
sign cannot sum to zero over a nonempty index set. -/
theorem sum_ne_zero_of_one_sign {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (d : ι → ℤ) (hd : ∀ i ∈ s, d i ≠ 0)
    (hsign : (∀ i ∈ s, 0 < d i) ∨ (∀ i ∈ s, d i < 0)) :
    ∑ i ∈ s, d i ≠ 0 := by
  rcases hsign with hpos | hneg
  · exact ne_of_gt (Finset.sum_pos hpos hs)
  · exact ne_of_lt (Finset.sum_neg hneg hs)

/-- If every second difference is nonpositive, their sum is
nonpositive (the `E <= 0` branch of the note, where the sum is
`D_0`). -/
theorem sum_nonpos_of_forall_nonpos {ι : Type*} (s : Finset ι)
    (E : ι → ℤ) (hE : ∀ i ∈ s, E i ≤ 0) :
    ∑ i ∈ s, E i ≤ 0 :=
  Finset.sum_nonpos hE

end CollatzConjecture.TwoLevelSignCore
