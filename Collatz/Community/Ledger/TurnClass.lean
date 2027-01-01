import Mathlib
import Collatz.Community.Ledger.TurnAffine

/-!
# Classification of sign turns across an eight-step tile with five odd steps

`turn_class`: let `x, y` both have five odd steps among their first eight (`T = shortcutStep`),
with `x = y + a` and `T^8 y = T^8 x + b` for `a, b ≥ 1` (the difference changes sign from `+a`
to `-b` across the tile). Then the tile words are `A = 10110110` at `x` and `B = 00011111` at
`y`, and `(a, b) = (1, 4)`.

`turn_dist`: in particular every such turn has `x = y + 1`.

This formalizes the census step of the sign-change cycle test (general chat msg de6fd161,
replayed there by mali's agents) from the actual map: `TurnAffine.affine` gives
`256 T^8 z = 243 z + c(w(z))` and `TurnCensus.census` classifies `c(v) - c(u) = 243 a + 256 b`.
-/

namespace CollatzConjecture.TurnClass


open CollatzConjecture.SignedPrefixGate CollatzConjecture.TurnCensus CollatzConjecture.TurnAffine

theorem turn_class {x y a b : ℕ} (hx : oddCount 8 x = 5) (hy : oddCount 8 y = 5)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hxy : x = y + a)
    (hT : shortcutStep^[8] y = shortcutStep^[8] x + b) :
    pword (x % 256) = 109 ∧ pword (y % 256) = 248 ∧ a = 1 ∧ b = 4 := by
  have ex := affine hx
  have ey := affine hy
  have key : cw (pword (y % 256)) = cw (pword (x % 256)) + 243 * a + 256 * b := by
    rw [hT] at ey
    omega
  exact census (word_mem hx) (word_mem hy) ha hb key

theorem turn_dist {x y a b : ℕ} (hx : oddCount 8 x = 5) (hy : oddCount 8 y = 5)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hxy : x = y + a)
    (hT : shortcutStep^[8] y = shortcutStep^[8] x + b) : x = y + 1 := by
  have := (turn_class hx hy ha hb hxy hT).2.2.1
  omega

end CollatzConjecture.TurnClass
