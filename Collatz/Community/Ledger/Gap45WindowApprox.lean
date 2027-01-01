import Mathlib
import Collatz.Community.Ledger.Gap45WindowPin

/-! Gap45 S approximation by pinned integer.
Under the sharp sandwich hypotheses with c 0 >= 79, S lies
within (2/3)^(c 0 - 79) of any integer in the window.
Consumer: gap45/gap46 exclusion late-complement regime.
K-identification and B_t scan identification NOT proved;
no S-cover Below, persistence, or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowApprox

open CollatzConjecture.Gap45WindowWidth
open CollatzConjecture.Gap45WindowPin
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem sandwich_approx_int (l : ℕ) (hl : 45 ≤ l)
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
    (hc79 : 79 ≤ c 0) (a : ℤ)
    (ha1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ a)
    (ha2 : (a : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
    : |omSum (omOf d) - (a : ℚ)| < (2 / 3 : ℚ) ^ (c 0 - 79) := by
  obtain ⟨-, hlo, hhi⟩ := sandwich_width_lt_one l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff hc79
  have hdecay := width_lt_pow_decay l (c 0) hc79
  rw [abs_lt]
  constructor <;> linarith

end CollatzConjecture.Gap45WindowApprox
