import Mathlib

/-!
# Pincer lemma: forced identities on one Collatz shortcut step (over ℤ)

`T n = n / 2` for even `n`, `T n = (3 n + 1) / 2` for odd `n`.

* (i)  `X` odd → `T X = T (3X+1) = (3X+1)/2`.
* (ii) `X` even and `X = 3Y+1` → `Y` odd and `T Y = T X = X/2`.
* Exponent bookkeeping through `oddStep` and the affine form
  `2 * T n = 3 ^ oddStep n * n + oddStep n`.
-/

namespace PincerOneStep

/-- Shortcut Collatz map on the integers. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- 1 if the step at `n` is an odd (3n+1)/2 step, 0 otherwise. -/
def oddStep (n : ℤ) : ℕ := if n % 2 = 0 then 0 else 1

theorem T_of_even {n : ℤ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_of_odd {n : ℤ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have : ¬ n % 2 = 0 := by omega
  simp [T, this]

theorem oddStep_of_even {n : ℤ} (h : n % 2 = 0) : oddStep n = 0 := by
  simp [oddStep, h]

theorem oddStep_of_odd {n : ℤ} (h : n % 2 = 1) : oddStep n = 1 := by
  have : ¬ n % 2 = 0 := by omega
  simp [oddStep, this]

/-- Affine form of one shortcut step. -/
theorem two_mul_T (n : ℤ) : 2 * T n = 3 ^ oddStep n * n + (oddStep n : ℤ) := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · rw [T_of_even h, oddStep_of_even h]; push_cast; omega
  · rw [T_of_odd h, oddStep_of_odd h]; push_cast; omega

/-- `3Y+1` is even iff `Y` is odd. -/
theorem three_mul_add_one_even_iff (Y : ℤ) : (3 * Y + 1) % 2 = 0 ↔ Y % 2 = 1 := by
  omega

/-- Pincer (i): an odd `X` and `3X+1` have the same image. -/
theorem pincer_odd {X : ℤ} (h : X % 2 = 1) :
    T X = T (3 * X + 1) ∧ 2 * T X = 3 * X + 1 := by
  have h3 : (3 * X + 1) % 2 = 0 := by omega
  rw [T_of_odd h, T_of_even h3]
  constructor <;> omega

/-- Pincer (ii): an even `X = 3Y+1` and `Y` have the same image. -/
theorem pincer_even {X Y : ℤ} (hX : X = 3 * Y + 1) (h : X % 2 = 0) :
    Y % 2 = 1 ∧ T Y = T X ∧ 2 * T Y = X := by
  have hY : Y % 2 = 1 := by omega
  refine ⟨hY, ?_, ?_⟩
  · rw [T_of_odd hY, T_of_even h, hX]
  · rw [T_of_odd hY]; omega

/-- Exponent bookkeeping in case (i): `X` takes one odd step, `3X+1` one even step,
so the factor 3 in front of `X` plus the step exponents agree. -/
theorem pincer_odd_exponents {X : ℤ} (h : X % 2 = 1) :
    oddStep X = 1 ∧ oddStep (3 * X + 1) = 0 ∧
      (3 : ℤ) ^ oddStep X = 3 * 3 ^ oddStep (3 * X + 1) := by
  have h3 : (3 * X + 1) % 2 = 0 := by omega
  rw [oddStep_of_odd h, oddStep_of_even h3]
  norm_num

/-- Exponent bookkeeping in case (ii): `Y` takes an odd step, `X = 3Y+1` an even one. -/
theorem pincer_even_exponents {X Y : ℤ} (hX : X = 3 * Y + 1) (h : X % 2 = 0) :
    oddStep Y = 1 ∧ oddStep X = 0 ∧ (3 : ℤ) ^ oddStep Y = 3 * 3 ^ oddStep X := by
  have hY : Y % 2 = 1 := by omega
  rw [oddStep_of_odd hY, oddStep_of_even h]
  norm_num

/-- `Odd`/`Even` phrasing of (i). -/
theorem pincer_odd' {X : ℤ} (h : Odd X) : T X = T (3 * X + 1) :=
  (pincer_odd (Int.odd_iff.mp h)).1

/-- `Odd`/`Even` phrasing of (ii). -/
theorem pincer_even' {X Y : ℤ} (hX : X = 3 * Y + 1) (h : Even X) : Odd Y ∧ T Y = T X := by
  obtain ⟨h1, h2, -⟩ := pincer_even hX (Int.even_iff.mp h)
  exact ⟨Int.odd_iff.mpr h1, h2⟩

/-- Sibling transfer (i): a predicate closed under taking a `T`-preimage holds at both
`X` and `3X+1` once it holds at `T X`. -/
theorem invariant_pincer_odd (P : ℤ → Prop) (hP : ∀ z, P (T z) → P z)
    {X : ℤ} (h : X % 2 = 1) (hT : P (T X)) : P X ∧ P (3 * X + 1) := by
  refine ⟨hP X hT, hP _ ?_⟩
  rw [← (pincer_odd h).1]; exact hT

/-- Sibling transfer (ii). -/
theorem invariant_pincer_even (P : ℤ → Prop) (hP : ∀ z, P (T z) → P z)
    {X Y : ℤ} (hX : X = 3 * Y + 1) (h : X % 2 = 0) (hT : P (T X)) : P X ∧ P Y := by
  refine ⟨hP X hT, hP Y ?_⟩
  rw [(pincer_even hX h).2.1]; exact hT

end PincerOneStep
