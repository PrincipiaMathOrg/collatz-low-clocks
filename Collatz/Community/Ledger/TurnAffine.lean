import Mathlib
import Collatz.Community.Ledger.TurnCensus
import Collatz.Community.Ledger.BlockOrthogonal

/-!
# The eight-step affine law behind `TurnCensus`

`pword x = ∑_{i<8, T^i x odd} 2^i` is the chronological parity word of `x` over eight steps
(`T = shortcutStep`); it depends only on `x mod 256`.

* `affine_res`: for every `r < 256` with five odd steps, `256 T^8 r = 243 r + c(pword r)`.
* `affine`: for every `x` with five odd steps in its first eight, `256 T^8 x = 243 x +
  c(pword (x mod 256))`. So the offsets `TurnCensus.cw` are exactly the constants `c(w)` of the
  relation `Q x' = P x + c(w)` used in the cycle test, with `(P, Q) = (243, 256)`.
* `word_mem`: the word of such an `x` lies in `TurnCensus.W5`.
-/

namespace CollatzConjecture.TurnAffine


open CollatzConjecture.SignedPrefixGate CollatzConjecture.TurnCensus

/-- Chronological parity word over eight steps. -/
def pword (x : ℕ) : ℕ :=
  ((List.range 8).map fun i => if shortcutStep^[i] x % 2 = 1 then 2 ^ i else 0).sum

theorem affine_res : ∀ r < 256, oddCount 8 r = 5 →
    256 * shortcutStep^[8] r = 243 * r + cw (pword r) ∧ pword r ∈ W5 := by
  decide +kernel

theorem affine {x : ℕ} (h : oddCount 8 x = 5) :
    256 * shortcutStep^[8] x = 243 * x + cw (pword (x % 256)) := by
  have hx : x = x % 256 + 2 ^ 8 * (x / 256) := by
    rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; omega
  have hJ : oddCount 8 x = oddCount 8 (x % 256) := by
    have := BlockOrthogonal.oddCount_mod 8 (x % 256) (x / 256)
    rw [← hx] at this
    exact this
  have hb := affine_res (x % 256) (Nat.mod_lt _ (by norm_num)) (hJ ▸ h)
  have hs : shortcutStep^[8] x = shortcutStep^[8] (x % 256) + 3 ^ 5 * (x / 256) := by
    conv_lhs => rw [hx]
    rw [TerrasRounds.shift, ← hJ, h]
  rw [hs]
  have hx' : x = x % 256 + 256 * (x / 256) := by omega
  generalize x % 256 = r at hb hx' ⊢
  generalize x / 256 = s at hx' ⊢
  subst hx'
  nlinarith [hb.1]

theorem word_mem {x : ℕ} (h : oddCount 8 x = 5) : pword (x % 256) ∈ W5 := by
  have hx : x = x % 256 + 2 ^ 8 * (x / 256) := by
    rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; omega
  have hJ : oddCount 8 x = oddCount 8 (x % 256) := by
    have := BlockOrthogonal.oddCount_mod 8 (x % 256) (x / 256)
    rw [← hx] at this
    exact this
  exact (affine_res (x % 256) (Nat.mod_lt _ (by norm_num)) (hJ ▸ h)).2

end CollatzConjecture.TurnAffine
