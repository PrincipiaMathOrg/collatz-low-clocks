import Mathlib
import Collatz.Community.Ledger.Gap45WindowApprox

/-! Gap45 S separation from non-pinned integers.
Under the sharp sandwich hypotheses with c 0 >= 79, S lies
within (2/3)^(c 0 - 79) of any integer a in the window
(Gap45WindowApprox), hence at distance greater than
1 - (2/3)^(c 0 - 79) from every other integer b.
Consumer: gap45/gap46 exclusion late-complement regime,
where the pinned value must be separated from all rivals.
K-identification and B_t scan identification NOT proved;
no S-cover Below, persistence, or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowSeparate

open CollatzConjecture.Gap45WindowWidth
open CollatzConjecture.Gap45WindowPin
open CollatzConjecture.Gap45WindowApprox
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem int_separation (x e : ℚ) (a b : ℤ) (hab : b ≠ a)
    (h : |x - (a : ℚ)| < e) : 1 - e < |x - (b : ℚ)| := by
  have hge : (1 : ℚ) ≤ |(a : ℚ) - (b : ℚ)| := by
    have h1 : (1 : ℤ) ≤ |a - b| :=
      Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hab))
    have h2 : ((|a - b| : ℤ) : ℚ) = |(a : ℚ) - (b : ℚ)| := by
      push_cast
      ring_nf
    have h3 : (1 : ℚ) ≤ ((|a - b| : ℤ) : ℚ) := by exact_mod_cast h1
    rwa [h2] at h3
  have htri : |(a : ℚ) - (b : ℚ)|
      ≤ |x - (a : ℚ)| + |x - (b : ℚ)| := by
    have heq : (a : ℚ) - (b : ℚ)
        = (x - (b : ℚ)) - (x - (a : ℚ)) := by ring
    rw [heq]
    have h := abs_sub (x - (b : ℚ)) (x - (a : ℚ))
    linarith [abs_nonneg (x - (a : ℚ)), abs_nonneg (x - (b : ℚ))]
  linarith

theorem sandwich_separate_int (l : ℕ) (hl : 45 ≤ l)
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
    (hc79 : 79 ≤ c 0) (a b : ℤ) (hab : b ≠ a)
    (ha1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ a)
    (ha2 : (a : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
    : 1 - (2 / 3 : ℚ) ^ (c 0 - 79)
        < |omSum (omOf d) - (b : ℚ)| := by
  have happrox := sandwich_approx_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff hc79 a
    ha1 ha2
  exact int_separation _ _ a b hab happrox

theorem sandwich_nearest_unique (l : ℕ) (hl : 45 ≤ l)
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
    (hc81 : 81 ≤ c 0) (a b : ℤ) (hab : b ≠ a)
    (ha1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ a)
    (ha2 : (a : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
    : |omSum (omOf d) - (a : ℚ)|
        < |omSum (omOf d) - (b : ℚ)| := by
  have happrox := sandwich_approx_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a ha1 ha2
  have hsep := int_separation _ _ a b hab happrox
  have hpow : (2 / 3 : ℚ) ^ (c 0 - 79) ≤ 4 / 9 := by
    have h := pow_le_pow_of_le_one (show (0 : ℚ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℚ) ≤ 1 by norm_num)
      (show 2 ≤ c 0 - 79 by omega)
    norm_num at h ⊢
    linarith
  linarith

end CollatzConjecture.Gap45WindowSeparate
