import Mathlib
import Collatz.Community.Ledger.Gap45WindowWidth

/-! Gap45 window decay and integer pinning.
For c 0 >= 79 the Gap45 S-window width decays like
(2/3)^(c 0 - 79), and any two integers in a rational window
of width < 1 are equal: late-complement S is pinned to at
most one integer value.  Consumer: gap45/gap46 exclusion.
K-identification and B_t scan identification NOT proved;
no S-cover Below, persistence, or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowPin

open CollatzConjecture.Gap45WindowWidth
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem width_lt_pow_decay (l k : ℕ) (hk79 : 79 ≤ k) :
    9 * ((2 / 3 : ℚ) ^ k * (2 ^ 43 - 1))
      - 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
      < (2 / 3 : ℚ) ^ (k - 79) := by
  have hsub : (0 : ℚ) ≤ 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1)) := by
    positivity
  have hsplit : (2 / 3 : ℚ) ^ k
      = (2 / 3 : ℚ) ^ 79 * (2 / 3 : ℚ) ^ (k - 79) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : (0 : ℚ) < (2 / 3 : ℚ) ^ (k - 79) := by positivity
  have hdom := dominating_lt_one
  have hle : 9 * ((2 / 3 : ℚ) ^ k * (2 ^ 43 - 1))
      = (9 * ((2 / 3 : ℚ) ^ 79 * (2 ^ 43 - 1)))
        * (2 / 3 : ℚ) ^ (k - 79) := by
    rw [hsplit]; ring
  rw [hle]
  have hmul : (9 * ((2 / 3 : ℚ) ^ 79 * (2 ^ 43 - 1)))
        * (2 / 3 : ℚ) ^ (k - 79)
      < 1 * (2 / 3 : ℚ) ^ (k - 79) :=
    mul_lt_mul_of_pos_right hdom hpos
  linarith

theorem int_eq_of_mem_width_lt_one (lo hi : ℚ) (a b : ℤ)
    (ha1 : lo ≤ a) (ha2 : (a : ℚ) ≤ hi)
    (hb1 : lo ≤ b) (hb2 : (b : ℚ) ≤ hi)
    (hw : hi - lo < 1) : a = b := by
  have hab : (a : ℚ) < b + 1 := by
    have : (b : ℚ) + 1 = ((b + 1 : ℤ) : ℚ) := by push_cast; ring
    linarith
  have hba : (b : ℚ) < a + 1 := by
    have : (a : ℚ) + 1 = ((a + 1 : ℤ) : ℚ) := by push_cast; ring
    linarith
  have h1 : a < b + 1 := by
    have h : (a : ℚ) < ((b + 1 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h
  have h2 : b < a + 1 := by
    have h : (b : ℚ) < ((a + 1 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h
  omega

theorem sandwich_int_pin (l : ℕ) (hl : 45 ≤ l)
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
    (hc79 : 79 ≤ c 0) (a b : ℤ)
    (ha1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ a)
    (ha2 : (a : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
    (hb1 : 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ b)
    (hb2 : (b : ℚ) ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45)) : a = b := by
  obtain ⟨hw, -, -⟩ := sandwich_width_lt_one l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff hc79
  exact int_eq_of_mem_width_lt_one _ _ a b ha1 ha2 hb1 hb2 hw

end CollatzConjecture.Gap45WindowPin
