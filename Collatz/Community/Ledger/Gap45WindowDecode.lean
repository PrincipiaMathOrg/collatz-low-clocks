import Mathlib
import Collatz.Community.Ledger.Gap45WindowCeil

/-! Gap45 one-stop decoder assembly at c 0 >= 81.
Combines the landed Gap45WindowRound and Gap45WindowCeil
results: round S = a, floor S is a or a - 1, ceil S is a or
a + 1, S is no midpoint tie, and |S - a| < 4/9.
Consumer: gap45/gap46 exclusion late-complement decoder,
single assembly hypothesis set.  K-identification and B_t
scan identification NOT proved; no S-cover Below,
persistence, or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowDecode

open CollatzConjecture.Gap45WindowRound
open CollatzConjecture.Gap45WindowCeil
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem sandwich_decode_81 (l : ℕ) (hl : 45 ≤ l)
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
      - (wordValue (l - 43) p : ℚ) = 1)
    (hc81 : 81 ≤ c 0) (a : ℤ)
    (ha1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ a)
    (ha2 : (a : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
    : round (omSum (omOf d)) = a
      ∧ (⌊omSum (omOf d)⌋ = a ∨ ⌊omSum (omOf d)⌋ = a - 1)
      ∧ (⌈omSum (omOf d)⌉ = a ∨ ⌈omSum (omOf d)⌉ = a + 1)
      ∧ omSum (omOf d) ≠ (a : ℚ) - 1 / 2
      ∧ omSum (omOf d) ≠ (a : ℚ) + 1 / 2
      ∧ |omSum (omOf d) - (a : ℚ)| < 4 / 9 := by
  have hround := sandwich_round_81 l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    hc81 a ha1 ha2
  have hfloor := sandwich_floor_79 l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a ha1 ha2
  have hceil := sandwich_ceil_79 l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a ha1 ha2
  have hmid := sandwich_ne_midpoint_81 l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    hc81 a ha1 ha2
  exact ⟨hround.1, hfloor, hceil, hmid.1, hmid.2, hround.2⟩

end CollatzConjecture.Gap45WindowDecode
