import Mathlib
import Collatz.Community.Ledger.Gap45WindowSeparate

/-! Gap45 explicit numeric separation thresholds.
At c 0 >= 84 the pinned integer approximates S to within
32/243 and every rival integer is at distance > 211/243;
at c 0 >= 90 the bounds are 2048/177147 and 175099/177147.
Consumer: gap45/gap46 exclusion late-complement regime,
numeric form.  K-identification and B_t scan identification
NOT proved; no S-cover Below, persistence, or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowSeparateSharp

open CollatzConjecture.Gap45WindowApprox
open CollatzConjecture.Gap45WindowSeparate
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem pow_decay_le (k m : ℕ) (h : m ≤ k) :
    (2 / 3 : ℚ) ^ k ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem sandwich_numeric_84 (l : ℕ) (hl : 45 ≤ l)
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
    (hc84 : 84 ≤ c 0) (a b : ℤ) (hab : b ≠ a)
    (ha1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ a)
    (ha2 : (a : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
    : |omSum (omOf d) - (a : ℚ)| < 32 / 243
      ∧ 211 / 243 < |omSum (omOf d) - (b : ℚ)| := by
  have happrox := sandwich_approx_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a ha1 ha2
  have hsep := sandwich_separate_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a b hab ha1 ha2
  have hpow : (2 / 3 : ℚ) ^ (c 0 - 79) ≤ 32 / 243 := by
    have h := pow_decay_le (c 0 - 79) 5 (by omega)
    norm_num at h ⊢
    linarith
  constructor <;> linarith

theorem sandwich_numeric_90 (l : ℕ) (hl : 45 ≤ l)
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
    (hc90 : 90 ≤ c 0) (a b : ℤ) (hab : b ≠ a)
    (ha1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ a)
    (ha2 : (a : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
    : |omSum (omOf d) - (a : ℚ)| < 2048 / 177147
      ∧ 175099 / 177147 < |omSum (omOf d) - (b : ℚ)| := by
  have happrox := sandwich_approx_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a ha1 ha2
  have hsep := sandwich_separate_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a b hab ha1 ha2
  have hpow : (2 / 3 : ℚ) ^ (c 0 - 79) ≤ 2048 / 177147 := by
    have h := pow_decay_le (c 0 - 79) 11 (by omega)
    norm_num at h ⊢
    linarith
  constructor <;> linarith

end CollatzConjecture.Gap45WindowSeparateSharp
