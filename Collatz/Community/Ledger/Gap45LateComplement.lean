import Mathlib
import Collatz.Community.Ledger.Gap45DecodeLink
import Collatz.Community.Ledger.Gap45OmSumBounds
import Collatz.Community.Ledger.Gap45PairUpperBound

/-! Late-starting Gap45 complement forces S close to 8.
If c 0 >= 79 then 9 * (2/3)^(c 0) * (2^43 - 1) < 1, so a
gap45/gap43 pair satisfies S < 9 + 1 / 3^(l-45).
K-identification and B_t scan identification NOT proved.
Nothing here proves S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45LateComplement

open CollatzConjecture.Gap45DecodeLink
open CollatzConjecture.Gap45PairUpperBound
open Collatz.Community.Ledger.WordValueDecode

/-- Numeric threshold: 9 * (2/3)^79 * (2^43 - 1) < 1. -/
theorem nine_mul_threshold_lt_one :
    9 * ((2 / 3 : ℚ) ^ 79 * (2 ^ 43 - 1)) < 1 := by
  norm_num

/-- Pair upper bound when the complement starts late. -/
theorem omSum_lt_of_pair_of_late (l : ℕ) (hl : 45 ≤ l)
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
    (hlate : 79 ≤ c 0) :
    omSum (omOf d) < 9 + 1 / (3 : ℚ) ^ (l - 45) := by
  have hle := omSum_le_of_pair l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
  have hpow : (2 / 3 : ℚ) ^ (c 0) ≤ (2 / 3) ^ 79 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlate
  have hpos : (0 : ℚ) ≤ 2 ^ 43 - 1 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hpow hpos
  have hthr := nine_mul_threshold_lt_one
  linarith [hle, hmul, hthr]

end CollatzConjecture.Gap45LateComplement
