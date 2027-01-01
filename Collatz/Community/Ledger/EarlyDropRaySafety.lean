import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # Early-drop safety certificate for affine sources

Source n-c8f3342068. For an affine source `x(u) = X0 + 2^l q u` (so `l ≤ v2(X1)`):

* `word_constant`: the first `l` parity steps do not depend on `u`;
* `early_drop`: if the common word has slope `3^o < 2^l` and the endpoint intercept
  `T^l X0 < X0`, then `T^l (x u) < x u` for every `u`.

Instance (`buyer_ray0_drop`): the buyer-ray-0 source `161524052391 + 208971104256 w` has word
`OOOEOOEOEE` (`l = 10`, `o = 6`, slope `729 < 1024`) and drops below its start after 10 steps
for every `w`. Catalogue/ray hypotheses of the source are not part of this file. -/

namespace CollatzConjecture.EarlyDropRaySafety

/-- The first `l` parities are word-constant along `X0 + 2^l q u`. -/
theorem word_constant (X0 q u l i : ℕ) (hi : i < l) :
    shortcutStep^[i] (X0 + 2 ^ l * (q * u)) % 2 = shortcutStep^[i] X0 % 2 := by
  have hl : (2 : ℕ) ^ l = 2 ^ i * (2 * 2 ^ (l - i - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hl, show 2 ^ i * (2 * 2 ^ (l - i - 1)) * (q * u) = 2 ^ i * (2 * (2 ^ (l - i - 1) * (q * u)))
    by ring, shortcutIterate_add_pow,
    show ∀ s m : ℕ, s * (2 * m) = 2 * (s * m) from fun s m => by ring,
    Nat.add_mul_mod_self_left]

/-- Early drop: slope below `2^l` and a dropping intercept give a drop at every lift. -/
theorem early_drop (X0 q l : ℕ) (hX : shortcutStep^[l] X0 < X0) (hs : shortcutSlope l X0 < 2 ^ l)
    (u : ℕ) : shortcutStep^[l] (X0 + 2 ^ l * (q * u)) < X0 + 2 ^ l * (q * u) := by
  rw [shortcutIterate_add_pow]
  exact Nat.add_lt_add_of_lt_of_le hX (Nat.mul_le_mul_right (q * u) hs.le)

/-- The certificate word `OOOEOOEOEE` of the buyer-ray-0 source. -/
theorem buyer_ray0_word :
    (List.range 10).map (fun i => shortcutStep^[i] 161524052391 % 2) = [1, 1, 1, 0, 1, 1, 0, 1, 0, 0] ∧
    shortcutSlope 10 161524052391 = 3 ^ 6 := by
  decide

theorem buyer_ray0_drop (w : ℕ) :
    shortcutStep^[10] (161524052391 + 208971104256 * w) < 161524052391 + 208971104256 * w := by
  rw [show 161524052391 + 208971104256 * w = 161524052391 + 2 ^ 10 * (204073344 * w) by ring]
  exact early_drop _ _ _ (by decide) (by decide) w

#print axioms buyer_ray0_drop
#print axioms word_constant

end CollatzConjecture.EarlyDropRaySafety
