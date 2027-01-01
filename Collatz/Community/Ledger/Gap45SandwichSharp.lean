import Mathlib
import Collatz.Community.Ledger.Gap45DecodeLink
import Collatz.Community.Ledger.Gap45PairUpperBound
import Collatz.Community.Ledger.Gap45ComplementLowerSharp

/-! Sharp two-sided Gap45 S-window assembly.
Combines Gap45ComplementLowerSharp.omSum_ge_sharp_of_pair with
Gap45PairUpperBound.omSum_le_of_pair: explicit sharp lower edge
and c 0-dependent upper edge in one statement for the gap45
exclusion consumer.  K-identification and B_t scan identification
NOT proved.  Nothing here proves S-cover Below or Collatz. -/

namespace CollatzConjecture.Gap45SandwichSharp

open CollatzConjecture.Gap45DecodeLink
open CollatzConjecture.Gap45PairUpperBound
open CollatzConjecture.Gap45ComplementLowerSharp
open Collatz.Community.Ledger.WordValueDecode

theorem omSum_pair_sandwich_sharp (l : ℕ) (hl : 45 ≤ l)
    (p q c d : ℕ → ℕ)
    (hp : StrictMono p) (hq : StrictMono q)
    (hc : StrictMono c) (hd : StrictMono d)
    (hplt : ∀ j : ℕ, j < l - 43 → p j < l)
    (hqlt : ∀ j : ℕ, j < l - 45 → q j < l)
    (hclt : ∀ j : ℕ, j < 43 → c j < l)
    (hdlt : ∀ j : ℕ, j < 45 → d j < l)
    (hpdisj : ∀ i : ℕ, i < l - 43 → ∀ j : ℕ, j < 43 → p i ≠ c j)
    (hqdisj : ∀ i : ℕ, i < l - 45 → ∀ j : ℕ, j < 45 → q i ≠ d j)
    (hpcover : ∀ t : ℕ, t < l →
      (∃ i : ℕ, i < l - 43 ∧ p i = t) ∨
      (∃ j : ℕ, j < 43 ∧ c j = t))
    (hqcover : ∀ t : ℕ, t < l →
      (∃ i : ℕ, i < l - 45 ∧ q i = t) ∨
      (∃ j : ℕ, j < 45 ∧ d j = t))
    (hdiff : (wordValue (l - 45) q : ℚ)
      - (wordValue (l - 43) p : ℚ) = 1) :
    8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45)
      ≤ omSum (omOf d)
    ∧ omSum (omOf d)
      ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) :=
  ⟨omSum_ge_sharp_of_pair l hl p q c d hp hq hc hd
      hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff,
   omSum_le_of_pair l hl p q c d hp hq hc hd
      hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff⟩

end CollatzConjecture.Gap45SandwichSharp
