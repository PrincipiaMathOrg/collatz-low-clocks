import Mathlib
import Collatz.Community.Ledger.Gap45WindowSeparate

/-! Gap45 pinned integer as rounding/floor identification.
At c 0 >= 81 the sharp sandwich puts S within 4/9 < 1/2 of
the pinned integer a, hence round S = a exactly.  At c 0 >= 79
it puts S within 1 of a, hence floor S is a or a - 1.
Consumer: gap45/gap46 exclusion late-complement regime,
where the pinned value must be recovered by rounding/floor.
K-identification and B_t scan identification NOT proved;
no S-cover Below, persistence, or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowRound

open CollatzConjecture.Gap45WindowApprox
open CollatzConjecture.Gap45WindowSeparate
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem round_eq_of_abs_lt_half (x : ℚ) (a : ℤ)
    (h : |x - (a : ℚ)| < 1 / 2) : round x = a := by
  have h' := abs_lt.mp h
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

theorem floor_eq_or_of_abs_lt_one (x : ℚ) (a : ℤ)
    (h : |x - (a : ℚ)| < 1) :
    ⌊x⌋ = a ∨ ⌊x⌋ = a - 1 := by
  have h' := abs_lt.mp h
  have hle : a - 1 ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have hlt : ⌊x⌋ < a + 1 := by
    have h1 : (⌊x⌋ : ℚ) ≤ x := Int.floor_le x
    have h2 : (⌊x⌋ : ℚ) < a + 1 := by push_cast; linarith
    exact_mod_cast h2
  omega

theorem pow_decay_le (k m : ℕ) (h : m ≤ k) :
    (2 / 3 : ℚ) ^ k ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem sandwich_round_81 (l : ℕ) (hl : 45 ≤ l)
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
      ∧ |omSum (omOf d) - (a : ℚ)| < 4 / 9 := by
  have happrox := sandwich_approx_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    (by omega) a ha1 ha2
  have hpow : (2 / 3 : ℚ) ^ (c 0 - 79) ≤ 4 / 9 := by
    have h := pow_decay_le (c 0 - 79) 2 (by omega)
    norm_num at h ⊢
    linarith
  have hlt : |omSum (omOf d) - (a : ℚ)| < 4 / 9 := by linarith
  exact ⟨round_eq_of_abs_lt_half _ a (by linarith), hlt⟩

theorem sandwich_floor_79 (l : ℕ) (hl : 45 ≤ l)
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
    : ⌊omSum (omOf d)⌋ = a ∨ ⌊omSum (omOf d)⌋ = a - 1 := by
  have happrox := sandwich_approx_int l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
    hc79 a ha1 ha2
  have hpow : (2 / 3 : ℚ) ^ (c 0 - 79) ≤ 1 := by
    have h := pow_decay_le (c 0 - 79) 0 (by omega)
    simpa using h
  exact floor_eq_or_of_abs_lt_one _ a (by linarith)

end CollatzConjecture.Gap45WindowRound
