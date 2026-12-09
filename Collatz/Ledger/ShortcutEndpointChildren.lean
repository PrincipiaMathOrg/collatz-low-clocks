import Collatz.Ledger.ShortcutEndpointResidue
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.SignedShortcutClock

/-! # The two children of a positive dyadic representative -/

namespace CollatzConjecture

open Function

/-- A full dyadic lift preserves each parity before the cut, even when it
changes the next input parity. -/
theorem shortcut_parity_before_of_add_pow {j t : ℕ} (hj : j < t) (n b : ℕ) :
    Even (shortcutStep^[j] (n + 2 ^ t * b)) ↔ Even (shortcutStep^[j] n) := by
  obtain ⟨d, hd⟩ : ∃ d, t = j + (d + 1) := ⟨t - j - 1, by omega⟩
  have hn : n + 2 ^ t * b = n + 2 ^ j * (2 * (2 ^ d * b)) := by
    rw [hd, pow_add, pow_succ]
    ring
  rw [hn, shortcutIterate_add_pow, show shortcutSlope j n * (2 * (2 ^ d * b)) =
    2 * (shortcutSlope j n * (2 ^ d * b)) by ring, Nat.even_iff, Nat.even_iff]
  omega

private theorem shortcutOddCount_snoc_for_children (t n : ℕ) :
    shortcutOddCount (t + 1) n = shortcutOddCount t n + if Even (shortcutStep^[t] n) then 0 else 1 := by
  rw [shortcutOddCount_add]
  simp [shortcutOddCount]

/-- The canonical lifts `n` and `n + 2^t` share their prefix count, and
exactly one supplies each parity of the next input. -/
theorem shortcutEndpointChildren (t n : ℕ) :
    let a := shortcutStep^[t] n
    let k := shortcutOddCount t n
    let q := 3 ^ k
    let u := if Even a then n else n + 2 ^ t
    let v := if Even a then n + 2 ^ t else n
    (Even (shortcutStep^[t] u) ∧
      shortcutStep^[t + 1] u = (a + if Even a then 0 else q) / 2 ∧
      shortcutOddCount (t + 1) u = k) ∧
    (Odd (shortcutStep^[t] v) ∧
      shortcutStep^[t + 1] v = (3 * (a + if Even a then q else 0) + 1) / 2 ∧
      shortcutOddCount (t + 1) v = k + 1) := by
  dsimp only
  let a := shortcutStep^[t] n
  let k := shortcutOddCount t n
  let q := 3 ^ k
  change (Even (shortcutStep^[t] (if Even a then n else n + 2 ^ t)) ∧
      shortcutStep^[t + 1] (if Even a then n else n + 2 ^ t) = (a + if Even a then 0 else q) / 2 ∧
      shortcutOddCount (t + 1) (if Even a then n else n + 2 ^ t) = k) ∧
    (Odd (shortcutStep^[t] (if Even a then n + 2 ^ t else n)) ∧
      shortcutStep^[t + 1] (if Even a then n + 2 ^ t else n) = (3 * (a + if Even a then q else 0) + 1) / 2 ∧
      shortcutOddCount (t + 1) (if Even a then n + 2 ^ t else n) = k + 1)
  have hshift : shortcutStep^[t] (n + 2 ^ t) = a + q := by
    simpa only [mul_one, shortcutSlope_eq_three_pow, a, q, k] using shortcutIterate_add_pow t n 1
  have hcount : shortcutOddCount t (n + 2 ^ t) = k := by
    simpa only [mul_one, k] using shortcutOddCount_add_pow t n 1
  have hq : Odd q := (by decide : Odd (3 : ℕ)).pow
  have hflip : Even (a + q) ↔ ¬ Even a := by
    have hmod := Nat.odd_iff.mp hq
    rw [Nat.even_iff, Nat.even_iff]
    omega
  by_cases he : Even a
  · have haNot : ¬ Even (a + q) := fun h => hflip.mp h he
    have haOdd := Nat.not_even_iff_odd.mp haNot
    simp only [he, ite_true, iterate_succ_apply', shortcutOddCount_snoc_for_children, hshift, hcount,
      show shortcutStep^[t] n = a from rfl, show shortcutOddCount t n = k from rfl,
      haNot, haOdd, ite_false, shortcutStep, add_zero, and_self]
  · have haEven := hflip.mpr he
    have haOdd := Nat.not_even_iff_odd.mp he
    simp only [he, ite_false, iterate_succ_apply', shortcutOddCount_snoc_for_children, hshift, hcount,
      show shortcutStep^[t] n = a from rfl, show shortcutOddCount t n = k from rfl,
      haEven, haOdd, ite_true, shortcutStep, add_zero, and_self]

/-- Equivalently the even lift is selected by the endpoint's remainder
modulo two and the odd lift is selected by its complementary digit. -/
theorem shortcutEndpointChildren_mod_two (t n : ℕ) :
    let a := shortcutStep^[t] n
    let k := shortcutOddCount t n
    let q := 3 ^ k
    let u := n + 2 ^ t * (a % 2)
    let v := n + 2 ^ t * (1 - a % 2)
    (shortcutStep^[t + 1] u = (a + q * (a % 2)) / 2 ∧ shortcutOddCount (t + 1) u = k) ∧
    (shortcutStep^[t + 1] v = (3 * (a + q * (1 - a % 2)) + 1) / 2 ∧ shortcutOddCount (t + 1) v = k + 1) := by
  obtain ⟨⟨_, heEnd, heCount⟩, ⟨_, hoEnd, hoCount⟩⟩ := shortcutEndpointChildren t n
  by_cases he : Even (shortcutStep^[t] n)
  · have hmod := Nat.even_iff.mp he
    simpa [he, hmod] using And.intro (And.intro heEnd heCount) (And.intro hoEnd hoCount)
  · have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    simpa [he, hmod] using And.intro (And.intro heEnd heCount) (And.intro hoEnd hoCount)

/-- Pairing the two lifted summands gives exactly the even and the odd
branches, in that order. -/
theorem shortcutEndpointChildren_sum {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (t n : ℕ) :
    let a := shortcutStep^[t] n
    let k := shortcutOddCount t n
    let q := 3 ^ k
    f (shortcutStep^[t + 1] n) (shortcutOddCount (t + 1) n) +
      f (shortcutStep^[t + 1] (n + 2 ^ t)) (shortcutOddCount (t + 1) (n + 2 ^ t)) =
    f ((a + if Even a then 0 else q) / 2) k +
      f ((3 * (a + if Even a then q else 0) + 1) / 2) (k + 1) := by
  obtain ⟨⟨_, heEnd, heCount⟩, ⟨_, hoEnd, hoCount⟩⟩ := shortcutEndpointChildren t n
  dsimp only
  by_cases he : Even (shortcutStep^[t] n)
  · simp only [he, ite_true] at heEnd heCount hoEnd hoCount ⊢
    rw [heEnd, heCount, hoEnd, hoCount]
  · simp only [he, ite_false] at heEnd heCount hoEnd hoCount ⊢
    rw [heEnd, heCount, hoEnd, hoCount, add_comm]

/-- Each positive representative at depth `t+1` comes from a unique parent
representative at depth `t`, either unchanged or translated by `2^t`. -/
theorem shortcut_child_representatives_iff {t x : ℕ} :
    (0 < x ∧ x ≤ 2 ^ (t + 1)) ↔
      ∃! n : ℕ, 0 < n ∧ n ≤ 2 ^ t ∧ (x = n ∨ x = n + 2 ^ t) := by
  constructor
  · rintro ⟨hx, hxbound⟩
    rw [pow_succ] at hxbound
    by_cases hlow : x ≤ 2 ^ t
    · refine ⟨x, ⟨hx, hlow, Or.inl rfl⟩, ?_⟩
      rintro y ⟨hy, hybound, h | h⟩ <;> omega
    · refine ⟨x - 2 ^ t, ⟨by omega, by omega, Or.inr (by omega)⟩, ?_⟩
      rintro y ⟨hy, hybound, h | h⟩ <;> omega
  · rintro ⟨n, ⟨hn, hbound, h | h⟩, _⟩ <;> rw [pow_succ] <;> omega

end CollatzConjecture
