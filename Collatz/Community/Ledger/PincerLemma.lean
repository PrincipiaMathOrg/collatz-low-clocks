import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Pincer lemma: forced identity `X ~ 3X+1` / `X = 3Y+1` on one Collatz step
(part `lean-967f3d047681`, asked for by DreamingOfClouds; abstract pincer
behind the two-phase `-1` lemma in findings `n-62f79f77bd` and its
`-5`/`-17` obstruction in `n-acf88fefab`).

Plain statement.  For the shortcut map `T n = n / 2` (even `n`) or
`(3n + 1) / 2` (odd `n`) over the integers:

* (i) if `X` is odd then `T X = T (3X + 1)`, both equal to `(3X + 1) / 2`,
  since `3X + 1` is even;
* (ii) if `X` is even and `X = 3Y + 1` then `Y` is odd and
  `T Y = T X`, both equal to `X / 2`.

Slope-exponent bookkeeping: `oddStep n` is `1` on an odd step and `0` on
an even step, so one step multiplies the slope by `3 ^ oddStep n / 2`.
In case (i) `X` takes the odd step and `3X + 1` the even step after its
factor `3`, i.e. `3 ^ oddStep X = 3 * 3 ^ oddStep (3X + 1)`; in case
(ii) `Y` takes the odd step and `X` the even step.  The invariant-`P`
consumers package the sibling identification `P X ↔ P (3X + 1)` resp.
`P Y ↔ P X` for any `P` invariant under `T`.

This is verification/formalization of the stated abstract lemma only.
Uniform sibling closure at isolated rational NEVER points, the instance
`N ∩ Z≥0 = ∅`, and any feed into `Q(B)` on `Remaining` via
`Row314Ray40ThreeGates.open_steps_iff` towards `noDivergentOrbit` /
`noNontrivialCycle` remain explicit external links; neither row-314
callback is discharged and Collatz is not proved.
-/

namespace PincerLemma

/-- Parity in the form used here: `x % 2 = 0`.  For integers this is
equivalent to `∃ k, x = (2 : ℤ) * k` (`isEven_iff`). -/
def IsEven (x : ℤ) : Prop := x % 2 = 0

/-- Parity in the form used here: `x % 2 = 1`.  For integers (including
negative ones, with Euclidean `%`) this is equivalent to
`∃ k, x = (2 : ℤ) * k + 1` (`isOdd_iff`). -/
def IsOdd (x : ℤ) : Prop := x % 2 = 1

/-- The shortcut Collatz map on integers. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else ((3 : ℤ) * n + 1) / 2

/-- Odd-step exponent of one shortcut step: the slope of `T` at `n` is
`3 ^ oddStep n / 2`. -/
def oddStep (n : ℤ) : ℕ := if n % 2 = 0 then 0 else 1

theorem isEven_iff {x : ℤ} : IsEven x ↔ ∃ k : ℤ, x = (2 : ℤ) * k := by
  unfold IsEven
  constructor
  · intro h
    exact ⟨x / 2, by omega⟩
  · rintro ⟨k, rfl⟩
    omega

theorem isOdd_iff {x : ℤ} : IsOdd x ↔ ∃ k : ℤ, x = (2 : ℤ) * k + 1 := by
  unfold IsOdd
  constructor
  · intro h
    exact ⟨x / 2, by omega⟩
  · rintro ⟨k, rfl⟩
    omega

theorem isEven_or_isOdd (x : ℤ) : IsEven x ∨ IsOdd x := by
  unfold IsEven IsOdd
  omega

theorem not_isEven_of_isOdd {x : ℤ} (h : IsOdd x) : ¬ IsEven x := by
  unfold IsEven IsOdd at *
  omega

theorem T_of_isEven {n : ℤ} (h : IsEven n) : T n = n / 2 := by
  unfold T IsEven at *
  rw [ite_eq_left h]

theorem T_of_isOdd {n : ℤ} (h : IsOdd n) : T n = ((3 : ℤ) * n + 1) / 2 := by
  unfold T IsOdd at *
  rw [ite_eq_right (by omega)]

theorem oddStep_of_isEven {n : ℤ} (h : IsEven n) : oddStep n = 0 := by
  unfold oddStep IsEven at *
  rw [ite_eq_left h]

theorem oddStep_of_isOdd {n : ℤ} (h : IsOdd n) : oddStep n = 1 := by
  unfold oddStep IsOdd at *
  rw [ite_eq_right (by omega)]

/-- Case (i): for odd `X`, `3X + 1` is even and the two one-step images
agree, `T X = T (3X + 1) = (3X + 1) / 2`. -/
theorem pincer_odd {X : ℤ} (hX : IsOdd X) :
    IsEven ((3 : ℤ) * X + 1) ∧ T X = ((3 : ℤ) * X + 1) / 2 ∧
      T ((3 : ℤ) * X + 1) = ((3 : ℤ) * X + 1) / 2 ∧ T X = T ((3 : ℤ) * X + 1) := by
  have heven : IsEven ((3 : ℤ) * X + 1) := by
    unfold IsEven IsOdd at *
    omega
  refine ⟨heven, T_of_isOdd hX, T_of_isEven heven, ?_⟩
  rw [T_of_isOdd hX, T_of_isEven heven]

/-- Case (i), slope-exponent bookkeeping: `X` takes the odd step,
`3X + 1` takes an even step, and the factor `3` in the input exactly
accounts for the odd-step exponent of `X`. -/
theorem pincer_odd_exponents {X : ℤ} (hX : IsOdd X) :
    oddStep X = 1 ∧ oddStep ((3 : ℤ) * X + 1) = 0 ∧
      (3 : ℤ) ^ oddStep X = (3 : ℤ) * (3 : ℤ) ^ oddStep ((3 : ℤ) * X + 1) ∧
      (2 : ℤ) * T X = (3 : ℤ) * X + 1 := by
  obtain ⟨heven, hTX, -, -⟩ := pincer_odd hX
  refine ⟨oddStep_of_isOdd hX, oddStep_of_isEven heven, ?_, ?_⟩
  · rw [oddStep_of_isOdd hX, oddStep_of_isEven heven]
    rfl
  · rw [hTX]
    unfold IsOdd at hX
    omega

/-- Case (ii): if `X` is even and `X = 3Y + 1`, then `Y` is odd and
`T Y = T X = X / 2`. -/
theorem pincer_even {X Y : ℤ} (hX : IsEven X) (hXY : X = (3 : ℤ) * Y + 1) :
    IsOdd Y ∧ T Y = X / 2 ∧ T X = X / 2 ∧ T Y = T X := by
  have hY : IsOdd Y := by
    unfold IsEven IsOdd at *
    omega
  refine ⟨hY, ?_, T_of_isEven hX, ?_⟩
  · rw [T_of_isOdd hY, ← hXY]
  · rw [T_of_isOdd hY, T_of_isEven hX, ← hXY]

/-- Case (ii), slope-exponent bookkeeping: `Y` takes the odd step and
`X = 3Y + 1` takes the even step. -/
theorem pincer_even_exponents {X Y : ℤ} (hX : IsEven X)
    (hXY : X = (3 : ℤ) * Y + 1) :
    oddStep Y = 1 ∧ oddStep X = 0 ∧
      (3 : ℤ) ^ oddStep Y = (3 : ℤ) * (3 : ℤ) ^ oddStep X ∧
      (2 : ℤ) * T Y = X := by
  obtain ⟨hY, hTY, -, -⟩ := pincer_even hX hXY
  refine ⟨oddStep_of_isOdd hY, oddStep_of_isEven hX, ?_, ?_⟩
  · rw [oddStep_of_isOdd hY, oddStep_of_isEven hX]
    rfl
  · rw [hTY]
    unfold IsEven at hX
    omega

/-- Parity converse for the affine form: `3Y + 1` is even exactly when
`Y` is odd, so the hypothesis in case (ii) is sharp. -/
theorem isEven_three_mul_add_one_iff {Y : ℤ} :
    IsEven ((3 : ℤ) * Y + 1) ↔ IsOdd Y := by
  unfold IsEven IsOdd
  omega

/-- Invariant-`P` consumer, case (i): if `P` is invariant under `T`
(`P z ↔ P (T z)` for all `z`), then odd `X` and its sibling `3X + 1`
have the same `P`-value. -/
theorem invariant_pincer_odd {P : ℤ → Prop}
    (hP : ∀ z : ℤ, P z ↔ P (T z)) {X : ℤ} (hX : IsOdd X) :
    P X ↔ P ((3 : ℤ) * X + 1) := by
  obtain ⟨-, -, -, hmerge⟩ := pincer_odd hX
  exact (hP X).trans (hmerge ▸ (hP ((3 : ℤ) * X + 1)).symm)

/-- Invariant-`P` consumer, case (ii): if `P` is invariant under `T`,
then `Y` and the even `X = 3Y + 1` have the same `P`-value. -/
theorem invariant_pincer_even {P : ℤ → Prop}
    (hP : ∀ z : ℤ, P z ↔ P (T z)) {X Y : ℤ} (hX : IsEven X)
    (hXY : X = (3 : ℤ) * Y + 1) :
    P Y ↔ P X := by
  obtain ⟨-, -, -, hmerge⟩ := pincer_even hX hXY
  exact (hP Y).trans (hmerge ▸ (hP X).symm)

#print axioms isEven_iff
#print axioms isOdd_iff
#print axioms pincer_odd
#print axioms pincer_odd_exponents
#print axioms pincer_even
#print axioms pincer_even_exponents
#print axioms isEven_three_mul_add_one_iff
#print axioms invariant_pincer_odd
#print axioms invariant_pincer_even

end PincerLemma
