import Mathlib
import Collatz.Community.Ledger.CycleSandwich

/-!
# Exact carry and the cycle equation

`carry ℓ x` is defined by `carry 0 x = 0`,
`carry (ℓ+1) x = 2 carry ℓ (T x) + [x odd] 3^(oddCount ℓ (T x))`.
`carry_eq`: `2^ℓ T^ℓ x = 3^J x + carry ℓ x` (`J = oddCount ℓ x`) — exact affine form.
`cycle_eq`: a periodic point `T^p x = x` satisfies `x (2^p - 3^K) = carry p x` (in `ℤ`), the
Böhm–Sontacchi cycle equation; with `carry p x > 0` when `K ≥ 1` (`carry_pos`), which is the
sign-sensitive fact (for `3x - 1` the carry is negative).
-/

namespace CollatzConjecture.CycleEquation


open CollatzConjecture.SignedPrefixGate

def carry : ℕ → ℕ → ℕ
  | 0, _ => 0
  | ℓ + 1, x => 2 * carry ℓ (shortcutStep x) +
      (if Even x then 0 else 3 ^ oddCount ℓ (shortcutStep x))

theorem carry_eq : ∀ ℓ x : ℕ,
    2 ^ ℓ * shortcutStep^[ℓ] x = 3 ^ oddCount ℓ x * x + carry ℓ x
  | 0, x => by simp [oddCount, carry]
  | ℓ + 1, x => by
    have ih := carry_eq ℓ (shortcutStep x)
    rw [Function.iterate_succ_apply, oddCount, carry, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one x with hz | hz
    · have he : Even x := Nat.even_iff.mpr hz
      simp only [if_pos he]
      rw [zero_add, add_zero]
      rw [TenHalvingMerger.step_of_even hz] at ih ⊢
      have h2 : x = 2 * (x / 2) := by omega
      generalize oddCount ℓ (x / 2) = J at ih ⊢
      generalize shortcutStep^[ℓ] (x / 2) = X at ih ⊢
      generalize carry ℓ (x / 2) = C at ih ⊢
      generalize x / 2 = q at ih h2
      subst h2
      generalize 3 ^ J = P at ih ⊢
      nlinarith [ih]
    · have hne : ¬ Even x := by rw [Nat.even_iff]; omega
      simp only [if_neg hne]
      rw [add_comm 1 (oddCount _ _), pow_succ]
      rw [TenHalvingMerger.step_of_odd hz] at ih ⊢
      have h2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      generalize oddCount ℓ ((3 * x + 1) / 2) = J at ih ⊢
      generalize shortcutStep^[ℓ] ((3 * x + 1) / 2) = X at ih ⊢
      generalize carry ℓ ((3 * x + 1) / 2) = C at ih ⊢
      generalize (3 * x + 1) / 2 = Y at ih h2
      generalize 3 ^ J = P at ih ⊢
      have e : P * (2 * Y) = P * (3 * x + 1) := by rw [h2]
      nlinarith [ih, e]

theorem carry_pos : ∀ ℓ x : ℕ, 1 ≤ oddCount ℓ x → 0 < carry ℓ x
  | 0, x, h => by simp [oddCount] at h
  | ℓ + 1, x, h => by
    rw [carry]
    rw [oddCount] at h
    by_cases he : Even x
    · rw [if_pos he] at h ⊢
      have := carry_pos ℓ (shortcutStep x) (by omega)
      omega
    · rw [if_neg he]
      have : 0 < 3 ^ oddCount ℓ (shortcutStep x) := by positivity
      omega

theorem cycle_eq {p x : ℕ} (hx : shortcutStep^[p] x = x) :
    (x : ℤ) * (2 ^ p - 3 ^ oddCount p x) = carry p x := by
  have h := carry_eq p x
  rw [hx] at h
  have h' : ((2 ^ p * x : ℕ) : ℤ) = ((3 ^ oddCount p x * x + carry p x : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linarith

end CollatzConjecture.CycleEquation
