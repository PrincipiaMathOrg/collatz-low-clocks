import Mathlib
import Collatz.Community.Ledger.WindowTurn
import Collatz.Community.Ledger.CarryBound
import Collatz.Community.Ledger.CarryLower

/-!
# Uniform tile families from the carry window

The carry `2^ℓ T^ℓ x - 3^J x` of any `x` with `J` odd steps among `ℓ` lies in
`[0, 3^J 2^(ℓ-J) - 2^ℓ]` (`CarryLower.lower`, `CarryBound.carry_bound`). When
`3^J 2^(ℓ-J) < 3^J + 2^(ℓ+1)` this window is narrower than `3^J + 2^ℓ`, so by
`WindowTurn.no_cycle_window` no primitive cycle has an `s`-invariant structure of such
`(J, ℓ)` tiles and common-string fillers (`no_cycle_carry`). The condition holds for every `ℓ`
when `J = 1` (`hw_one`) and when `J = ℓ` (`hw_all`).
-/

namespace CollatzConjecture.CarryWindow


open CollatzConjecture.SignedPrefixGate

theorem res_carry (ℓ J : ℕ) : ∀ r < 2 ^ ℓ, oddCount ℓ r = J →
    3 ^ J * r + 0 ≤ 2 ^ ℓ * shortcutStep^[ℓ] r ∧
      2 ^ ℓ * shortcutStep^[ℓ] r ≤ 3 ^ J * r + (3 ^ J * 2 ^ (ℓ - J) - 2 ^ ℓ) := by
  intro r _ hr
  have hl := CarryLower.lower ℓ r
  have hu := CarryBound.carry_bound ℓ r
  rw [hr] at hl hu
  rw [mul_add, mul_add, mul_one] at hu
  generalize 2 ^ ℓ * shortcutStep^[ℓ] r = A at hl hu ⊢
  generalize 3 ^ J * r = B at hl hu ⊢
  generalize 3 ^ J * 2 ^ (ℓ - J) = C at hu ⊢
  omega

theorem no_cycle_carry {ℓ J : ℕ} (hw : 3 ^ J * 2 ^ (ℓ - J) < 3 ^ J + 2 ^ (ℓ + 1))
    (m s : ℕ) (hm : 0 < m) (X len : ℕ → ℕ) (tile : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k)) (hp : ∀ k, X (k + m) = X k)
    (hlen : ∀ k, len (k + s) = len k) (htl : ∀ k, tile (k + s) ↔ tile k)
    (htile : ∀ k, tile k → len k = ℓ ∧ oddCount ℓ (X k) = J)
    (hfill : ∀ k, ¬ tile k → X k % 2 ^ len k = X (k + s) % 2 ^ len k)
    (hne : ∀ k, X k ≠ X (k + s)) : False := by
  refine WindowTurn.no_cycle_window (res_carry ℓ J) ?_ m s hm X len tile hX hp hlen htl htile
    hfill hne
  rw [pow_succ] at hw
  have h3 : 0 < 3 ^ J := by positivity
  generalize 3 ^ J * 2 ^ (ℓ - J) = C at hw ⊢
  omega

theorem hw_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 3 ^ 1 * 2 ^ (ℓ - 1) < 3 ^ 1 + 2 ^ (ℓ + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by ring, pow_add]
  have : 0 < 2 ^ n := by positivity
  nlinarith

theorem hw_all (ℓ : ℕ) : 3 ^ ℓ * 2 ^ (ℓ - ℓ) < 3 ^ ℓ + 2 ^ (ℓ + 1) := by
  rw [Nat.sub_self, pow_zero, mul_one]
  have : 0 < 2 ^ (ℓ + 1) := by positivity
  omega

end CollatzConjecture.CarryWindow
