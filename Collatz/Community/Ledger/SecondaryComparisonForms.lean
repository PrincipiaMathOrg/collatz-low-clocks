import Mathlib
import Collatz.Community.Ledger.TowerForkConstantCase

/-! # Exact reformulations of the secondary comparison `Q(g) : P g ↔ P (9g − 1)`

For the hard `(2;1,4)` secondary debt (desenyon, lean-46141fc14a79).  For every shortcut-invariant
`P`:

* `Q_of_five_mod_eight`: if `y % 8 = 5` and `g = (3y+1)/8` then `Q(g) ↔ (P y ↔ P (9y))`, from
  `T^[3] y = g` and `T^[3] (9y) = 9g − 1` (both `O H H`).
* `Q_of_dyadic`: if `m` is odd and `g = 2^n m` then `Q(g) ↔ (P m ↔ P (3^(n+2) m − 1))`, from
  `T^[n] (2^n m) = m` and `T^[n] (2^n (9m) − 1) = 3^n (9m) − 1`. -/

namespace CollatzConjecture.SecondaryComparisonForms

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have e : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, e]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have e : ¬Even n := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h
  simp [shortcutStep, e]

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

/-- `T^[3] y = (3y+1)/8` for `y ≡ 5 (mod 8)`. -/
theorem three_steps_low (y : ℕ) (hy : y % 8 = 5) : shortcutStep^[3] y = (3 * y + 1) / 8 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [step_odd (n := y) (by omega), step_even (n := (3 * y + 1) / 2) (by omega),
    step_even (n := (3 * y + 1) / 2 / 2) (by omega)]
  omega

/-- `T^[3] (9y) = 9 (3y+1)/8 − 1` for `y ≡ 5 (mod 8)`. -/
theorem three_steps_high (y : ℕ) (hy : y % 8 = 5) :
    shortcutStep^[3] (9 * y) = 9 * ((3 * y + 1) / 8) - 1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [step_odd (n := 9 * y) (by omega), step_even (n := (3 * (9 * y) + 1) / 2) (by omega),
    step_even (n := (3 * (9 * y) + 1) / 2 / 2) (by omega)]
  omega

theorem Q_of_five_mod_eight {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {y g : ℕ}
    (hy : y % 8 = 5) (hg : g = (3 * y + 1) / 8) :
    (P g ↔ P (9 * g - 1)) ↔ (P y ↔ P (9 * y)) := by
  have l := iter_label hp 3 y
  have h := iter_label hp 3 (9 * y)
  rw [three_steps_low y hy, ← hg] at l
  rw [three_steps_high y hy, ← hg] at h
  rw [l, h]

/-- `n` halvings. -/
theorem halvings (n m : ℕ) : shortcutStep^[n] (2 ^ n * m) = m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have e : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by ring
    rw [e, step_even (by omega), show 2 * (2 ^ n * m) / 2 = 2 ^ n * m by omega]
    exact ih m

theorem Q_of_dyadic {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {m n g : ℕ}
    (hm : m % 2 = 1) (hg : g = 2 ^ n * m) :
    (P g ↔ P (9 * g - 1)) ↔ (P m ↔ P (3 ^ (n + 2) * m - 1)) := by
  have l := iter_label hp n (2 ^ n * m)
  rw [halvings n m] at l
  have h := iter_label hp n (2 ^ n * (9 * m) - 1)
  rw [TowerForkConstantCase.odd_shift n (9 * m) (by omega)] at h
  rw [show 2 ^ n * (9 * m) = 9 * (2 ^ n * m) by ring,
    show 3 ^ n * (9 * m) = 3 ^ (n + 2) * m by ring] at h
  rw [hg, l, h]

#print axioms three_steps_low
#print axioms three_steps_high
#print axioms Q_of_five_mod_eight
#print axioms halvings
#print axioms Q_of_dyadic

end CollatzConjecture.SecondaryComparisonForms
