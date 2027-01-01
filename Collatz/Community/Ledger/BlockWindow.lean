import Mathlib
import Collatz.Community.Ledger.WindowSquare
import Collatz.Community.Ledger.TerrasRounds

/-!
# Every block has mean square 64 on complete windows of starts

`block_window ℓ b x y` (`y` odd): over the `2^(ℓ+b)` starts `x + y t`, `t < 2^ℓ 2^b`,
the block of length `b` beginning at time `ℓ` has
`∑_t (2 J_b(T^ℓ(x + y t)) - b)² = 2^ℓ · b 2^b`.
So for `b = 64` and `ℓ = 64 j`: on complete windows mod `2^(64(j+1))`, the `j`-th block statistic
`W_j` of n-a9bd8a5d1a has mean square exactly `64`, for every `j`. Proof: split `t` by its residue
mod `2^ℓ`; on each class `T^ℓ` is affine with odd slope `3^J y` (`TerrasRounds.shift`), so
`WindowSquare.window_sq` applies.
-/

namespace CollatzConjecture.BlockWindow


open Finset CollatzConjecture.SignedPrefixGate

theorem sum_resid (B : ℕ) (f : ℕ → ℤ) : ∀ N,
    ∑ t ∈ range (B * N), f t = ∑ s ∈ range B, ∑ m ∈ range N, f (s + B * m)
  | 0 => by simp
  | N + 1 => by
    rw [show B * (N + 1) = B * N + B by ring, sum_range_add, sum_resid B f N, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_range_succ, add_comm s]

theorem block_window (ℓ b x y : ℕ) (hy : y % 2 = 1) :
    ∑ t ∈ range (2 ^ ℓ * 2 ^ b),
      ((2 : ℤ) * oddCount b (shortcutStep^[ℓ] (x + y * t)) - b) ^ 2 = 2 ^ ℓ * (b * 2 ^ b) := by
  rw [sum_resid]
  calc _ = ∑ _s ∈ range (2 ^ ℓ), ((b : ℤ) * 2 ^ b) := sum_congr rfl fun s _ => ?_
    _ = 2 ^ ℓ * (b * 2 ^ b) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have e : ∀ m, shortcutStep^[ℓ] (x + y * (s + 2 ^ ℓ * m)) =
      shortcutStep^[ℓ] (x + y * s) + 3 ^ oddCount ℓ (x + y * s) * y * m := fun m => by
    rw [show x + y * (s + 2 ^ ℓ * m) = (x + y * s) + 2 ^ ℓ * (y * m) by ring,
      TerrasRounds.shift]
    ring
  simp only [e]
  have hY : (3 ^ oddCount ℓ (x + y * s) * y) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; simp [hy]
  have := WindowSquare.window_sq b (shortcutStep^[ℓ] (x + y * s))
    (3 ^ oddCount ℓ (x + y * s) * y) 0 hY
  rw [zero_add, ← range_eq_Ico] at this
  exact this

end CollatzConjecture.BlockWindow
