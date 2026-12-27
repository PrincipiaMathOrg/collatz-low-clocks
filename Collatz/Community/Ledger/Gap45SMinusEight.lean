import Mathlib
import Collatz.Community.Ledger.Gap45DecodeLink
import Collatz.Community.Ledger.Gap45OmSumBounds

/-! Gap45 quantitative S - 8 separation (companion assembly).
Combines Gap45DecodeLink.omSum_eq_of_pair with
Gap45OmSumBounds.complement_sum_lower: a gap45/gap43 pair with
word-value difference 1 satisfies
  omSum (omOf d) >= 8 + 9 * (2/3)^(l-1) * ((3^43-1)/2)
                    + 1 / 3^(l-45).
K-identification and B_t scan identification NOT proved.
Nothing here proves S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45SMinusEight

open CollatzConjecture.Gap45DecodeLink
open CollatzConjecture.Gap45OmSumBounds
open Collatz.Community.Ledger.WordValueDecode

theorem omSum_ge_of_pair (l : ℕ) (hl : 45 ≤ l)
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
    8 + 9 * ((2 / 3 : ℚ) ^ (l - 1) * ((3 ^ 43 - 1) / 2))
        + 1 / (3 : ℚ) ^ (l - 45)
      ≤ omSum (omOf d) := by
  obtain ⟨heq, _⟩ := omSum_eq_of_pair l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
  have hC := complement_sum_lower (by omega) c hclt
  rw [heq]
  linarith [hC]

end CollatzConjecture.Gap45SMinusEight
