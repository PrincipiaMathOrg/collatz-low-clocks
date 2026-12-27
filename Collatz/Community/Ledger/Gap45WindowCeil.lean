import Mathlib
import Collatz.Community.Ledger.Gap45WindowRound

/-! Gap45 ceiling identification and rounding-tie exclusion.
At c 0 >= 79 the sharp sandwich puts S within 1 of the pinned
integer a, hence ceil S is a or a + 1.  At c 0 >= 81 it puts
S within 4/9 of a, hence S is neither midpoint a - 1/2 nor
a + 1/2: rounding S to a is never a tie.
Consumer: gap45/gap46 exclusion late-complement regime,
decoder tie-breaking.  K-identification and B_t scan
identification NOT proved; no S-cover Below, persistence,
or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowCeil

open CollatzConjecture.Gap45WindowApprox
open CollatzConjecture.Gap45WindowRound
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem ceil_eq_or_of_abs_lt_one (x : ℚ) (a : ℤ)
    (h : |x - (a : ℚ)| < 1) :
    ⌈x⌉ = a ∨ ⌈x⌉ = a + 1 := by
  have h' := abs_lt.mp h
  have hle : ⌈x⌉ ≤ a + 1 := by
    apply Int.ceil_le.mpr
    push_cast
    linarith
  have hgt : a - 1 < ⌈x⌉ := by
    have h1 : x ≤ (⌈x⌉ : ℚ) := Int.le_ceil x
    have h2 : ((a - 1 : ℤ) : ℚ) < ⌈x⌉ := by push_cast; linarith
    exact_mod_cast h2
  omega

theorem ne_midpoint_of_abs_lt_half (x : ℚ) (a : ℤ)
    (h : |x - (a : ℚ)| < 1 / 2) :
    x ≠ (a : ℚ) - 1 / 2 ∧ x ≠ (a : ℚ) + 1 / 2 := by
  have h' := abs_lt.mp h
  constructor <;> intro hx <;> linarith

theorem sandwich_ceil_79 (l : ℕ) (hl : 45 ≤ l)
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
    : ⌈omSum (omOf d)⌉ = a ∨ ⌈omSum (omOf d)⌉ = a + 1 := by
  have happrox := sandwich_approx_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    hc79 a ha1 ha2
  have hpow : (2 / 3 : ℚ) ^ (c 0 - 79) ≤ 1 := by
    have h := pow_decay_le (c 0 - 79) 0 (by omega)
    simpa using h
  exact ceil_eq_or_of_abs_lt_one _ a (by linarith)

theorem sandwich_ne_midpoint_81 (l : ℕ) (hl : 45 ≤ l)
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
    : omSum (omOf d) ≠ (a : ℚ) - 1 / 2
      ∧ omSum (omOf d) ≠ (a : ℚ) + 1 / 2 := by
  have hround := sandwich_round_81 l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    hc81 a ha1 ha2
  exact ne_midpoint_of_abs_lt_half _ a (by linarith [hround.2])

end CollatzConjecture.Gap45WindowCeil
