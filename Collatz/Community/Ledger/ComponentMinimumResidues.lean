import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Residues of orbit minima and component minima of the shortcut map

`T = shortcutStep`: `T (2x) = x`, `T (2x+1) = 3x+2`.

* `ForwardMin m`: no forward iterate of `m` is below `m`.
* `WeakComponentMin m`: every `y` whose forward orbit meets the forward orbit of `m`
  satisfies `m ≤ y` (the weak component of `m`: two numbers are joined when their forward
  orbits meet).

Results.
* `forwardMin_mod_four`: `1 < m`, `ForwardMin m` ⇒ `m % 4 = 3` (else `T m < m` or `T² m < m`).
* `componentMin_mod_three` (Lemma M0): `m % 3 ≠ 2`, since `y = (2m-1)/3 < m` has `T y = m`.
* `componentMin_mod_nine`: `m % 9 ≠ 4`, since `y = (8m-5)/9 < m` has `T³ y = m`
  (`y → (4m-1)/3 → 2m → m`).
* `componentMin_mod_twelve`: `1 < m` ⇒ `m % 12 = 3 ∨ m % 12 = 7`.
* `componentMin_mod_thirtysix`: `1 < m` ⇒ `m % 36 ∈ {3, 7, 15, 19, 27}`.
-/

namespace CollatzConjecture.Ceiling.ComponentMinimumResidues

open CollatzConjecture

/-- No forward iterate of `m` is below `m`. -/
def ForwardMin (m : ℕ) : Prop :=
  ∀ i, m ≤ shortcutStep^[i] m

/-- `m` is the least element of its weak component: any `y` whose forward orbit meets
the forward orbit of `m` is at least `m`. -/
def WeakComponentMin (m : ℕ) : Prop :=
  ∀ y, (∃ i j, shortcutStep^[i] y = shortcutStep^[j] m) → m ≤ y

lemma step_eq (n : ℕ) : shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  have e : shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl
  rw [e]
  simp only [Nat.even_iff]

lemma step_of_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [step_eq, ite_eq_left h]

lemma step_of_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [step_eq, ite_eq_right (by omega)]

lemma iterate_two (n : ℕ) : shortcutStep^[2] n = shortcutStep (shortcutStep n) := rfl

lemma iterate_three (n : ℕ) :
    shortcutStep^[3] n = shortcutStep (shortcutStep (shortcutStep n)) := rfl

/-- A weak component minimum is a forward orbit minimum. -/
theorem forwardMin_of_componentMin {m : ℕ} (h : WeakComponentMin m) : ForwardMin m :=
  fun i => h _ ⟨0, i, rfl⟩

/-- **(A)** A forward orbit minimum `m > 1` is `≡ 3 (mod 4)`. -/
theorem forwardMin_mod_four {m : ℕ} (hm : 1 < m) (h : ForwardMin m) : m % 4 = 3 := by
  by_contra hne
  rcases Nat.even_or_odd m with he | ho
  · have h1 := h 1
    have e : shortcutStep^[1] m = m / 2 := step_of_even (Nat.even_iff.mp he)
    rw [e] at h1
    omega
  · have h1 : m % 4 = 1 := by have := Nat.odd_iff.mp ho; omega
    have h2 := h 2
    have ea : shortcutStep m = (3 * m + 1) / 2 := step_of_odd (by omega)
    have eb : shortcutStep ((3 * m + 1) / 2) = (3 * m + 1) / 2 / 2 := step_of_even (by omega)
    rw [iterate_two, ea, eb] at h2
    omega

/-- **Lemma M0.** A weak component minimum is not `≡ 2 (mod 3)`. -/
theorem componentMin_mod_three {m : ℕ} (h : WeakComponentMin m) : m % 3 ≠ 2 := by
  intro h3
  obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
  have e : shortcutStep (2 * k + 1) = 3 * k + 2 := by
    rw [step_of_odd (by omega)]; omega
  have := h (2 * k + 1) ⟨1, 0, by simpa using e⟩
  omega

/-- **(B)** A weak component minimum is not `≡ 4 (mod 9)`: `y = (8m-5)/9 < m` has `T³ y = m`. -/
theorem componentMin_mod_nine {m : ℕ} (h : WeakComponentMin m) : m % 9 ≠ 4 := by
  intro h9
  obtain ⟨k, rfl⟩ : ∃ k, m = 9 * k + 4 := ⟨m / 9, by omega⟩
  have e1 : shortcutStep (8 * k + 3) = 12 * k + 5 := by
    rw [step_of_odd (by omega)]; omega
  have e2 : shortcutStep (12 * k + 5) = 18 * k + 8 := by
    rw [step_of_odd (by omega)]; omega
  have e3 : shortcutStep (18 * k + 8) = 9 * k + 4 := by
    rw [step_of_even (by omega)]; omega
  have e : shortcutStep^[3] (8 * k + 3) = shortcutStep^[0] (9 * k + 4) := by
    rw [iterate_three, e1, e2, e3]; rfl
  have := h (8 * k + 3) ⟨3, 0, e⟩
  omega

/-- The witness of `componentMin_mod_nine`, stated directly. -/
theorem iterate_three_eight_nine (m : ℕ) (h9 : m % 9 = 4) :
    (8 * m - 5) / 9 < m ∧ shortcutStep^[3] ((8 * m - 5) / 9) = m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 9 * k + 4 := ⟨m / 9, by omega⟩
  have hy : (8 * (9 * k + 4) - 5) / 9 = 8 * k + 3 := by omega
  rw [hy]
  refine ⟨by omega, ?_⟩
  have e1 : shortcutStep (8 * k + 3) = 12 * k + 5 := by
    rw [step_of_odd (by omega)]; omega
  have e2 : shortcutStep (12 * k + 5) = 18 * k + 8 := by
    rw [step_of_odd (by omega)]; omega
  have e3 : shortcutStep (18 * k + 8) = 9 * k + 4 := by
    rw [step_of_even (by omega)]; omega
  rw [iterate_three, e1, e2, e3]

/-- **(C)** A weak component minimum `m > 1` is `≡ 3` or `7 (mod 12)`. -/
theorem componentMin_mod_twelve {m : ℕ} (hm : 1 < m) (h : WeakComponentMin m) :
    m % 12 = 3 ∨ m % 12 = 7 := by
  have h4 := forwardMin_mod_four hm (forwardMin_of_componentMin h)
  have h3 := componentMin_mod_three h
  omega

/-- All three conditions together: a weak component minimum `m > 1` is
`≡ 3, 7, 15, 19` or `27 (mod 36)`. -/
theorem componentMin_mod_thirtysix {m : ℕ} (hm : 1 < m) (h : WeakComponentMin m) :
    m % 36 = 3 ∨ m % 36 = 7 ∨ m % 36 = 15 ∨ m % 36 = 19 ∨ m % 36 = 27 := by
  have h4 := forwardMin_mod_four hm (forwardMin_of_componentMin h)
  have h3 := componentMin_mod_three h
  have h9 := componentMin_mod_nine h
  have a4 : m % 36 % 4 = m % 4 := Nat.mod_mod_of_dvd m (by norm_num)
  have a3 : m % 36 % 3 = m % 3 := Nat.mod_mod_of_dvd m (by norm_num)
  have a9 : m % 36 % 9 = m % 9 := Nat.mod_mod_of_dvd m (by norm_num)
  have hr : m % 36 < 36 := Nat.mod_lt _ (by norm_num)
  generalize m % 36 = r at a4 a3 a9 hr ⊢
  rw [← a4] at h4
  rw [← a3] at h3
  rw [← a9] at h9
  interval_cases r <;> simp_all

end CollatzConjecture.Ceiling.ComponentMinimumResidues
