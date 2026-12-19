import Collatz.Community.Ledger.WordRootMod9

/-!
# The mod-9 filter on every width-`w` strip

Source: part lean-71ca3932ff31 (asked by tcejvan19). Author runchaohan (Opus 5.5). Scratch check 049050fd.

On the width-`w` strip `2i - w ≤ p i ≤ 2i`, with `s = 2k - w` and the last
gap `s - p (k-1) ≥ 1`, that gap is automatically `≤ 2`. So
`WordRootMod9.no_root_mod9` applies for every `w`: no integer root has
`x ≡ 5` or `x ≡ 7 (mod 9)`.
-/

namespace CollatzConjecture.StripWidthMod9

/-- **Mod-9 filter, every width.** -/
theorem strip_no_root_mod9 (w k : ℕ) (hk : 3 ≤ k) (hw : w + 2 ≤ 2 * k) (p : ℕ → ℕ)
    (hstrip : ∀ i < k, 2 * i ≤ p i + w ∧ p i ≤ 2 * i)
    (hgap : p (k - 1) < 2 * k - w) (x : ℤ) (hx : x % 9 = 5 ∨ x % 9 = 7) :
    x * ((2 : ℤ) ^ (2 * k - w) - 3 ^ k) ≠
      ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) :=
  WordRootMod9.no_root_mod9 k (2 * k - w) hk (by omega) p
    (by have := (hstrip (k - 1) (by omega)).1; omega) hgap x hx

#print axioms strip_no_root_mod9

end CollatzConjecture.StripWidthMod9
