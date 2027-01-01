import Mathlib
import Collatz.Community.Ledger.TurnClass

/-!
# The two gap lemmas of the sign-change cycle test

The only turn (`TurnClass.turn_dist`) needs an incoming difference exactly `1`. The two kinds of
gap that can precede a column cannot produce it.

* `no_unit_after_tile`: if `x, y` both have five odd steps among the first eight, then
  `T^8 x ≠ T^8 y + 1` (an empty gap: the difference `1` would need two offsets differing by
  `256 ≡ 13 (mod 243)`, excluded by `TurnCensus.no_thirteen`).
* `filler_ne_one`: a common string of length `ℓ` with at least one odd step maps a difference
  `2^ℓ w` to `3^J w`, never to `1`: `T^ℓ (y + 2^ℓ w) ≠ T^ℓ y + 1` whenever `oddCount ℓ y ≥ 1`.
-/

namespace CollatzConjecture.TurnGap


open CollatzConjecture.SignedPrefixGate CollatzConjecture.TurnCensus CollatzConjecture.TurnAffine

theorem no_unit_after_tile {x y : ℕ} (hx : oddCount 8 x = 5) (hy : oddCount 8 y = 5) :
    shortcutStep^[8] x ≠ shortcutStep^[8] y + 1 := by
  intro h
  have ex := affine hx
  have ey := affine hy
  have n13 := no_thirteen _ (word_mem hy) _ (word_mem hx)
  have c1 := cw_le _ (word_mem hx)
  have c2 := cw_le _ (word_mem hy)
  rw [h] at ex
  omega

theorem filler_ne_one {ℓ y w : ℕ} (hJ : 1 ≤ oddCount ℓ y) :
    shortcutStep^[ℓ] (y + 2 ^ ℓ * w) ≠ shortcutStep^[ℓ] y + 1 := by
  rw [TerrasRounds.shift]
  obtain ⟨J, hJ'⟩ : ∃ J, oddCount ℓ y = J + 1 := ⟨oddCount ℓ y - 1, by omega⟩
  rw [hJ', pow_succ, show 3 ^ J * 3 * w = 3 * (3 ^ J * w) by ring]
  omega

end CollatzConjecture.TurnGap
