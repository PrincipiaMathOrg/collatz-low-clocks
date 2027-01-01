import Mathlib
import Collatz.Community.Ledger.Gap45SandwichSharp

/-! Gap45 S-window width: sharp late-complement threshold.
Width of the Gap45SandwichSharp window is
9*(2^43-1)*((2/3)^(c 0) - (2/3)^(l-43)) >= 0, and c 0 >= 79
implies width < 1 (dominating term 9*(2^43-1)*(2/3)^79 < 1,
while at 78 it exceeds 1, so 79 is the sharp threshold for
that dominating bound).  Consumer: gap45/gap46 exclusion in
the late-complement regime.  K-identification and B_t scan
identification NOT proved; no S-cover Below or Collatz claim. -/

namespace CollatzConjecture.Gap45WindowWidth

open CollatzConjecture.Gap45SandwichSharp
open CollatzConjecture.Gap45DecodeLink
open Collatz.Community.Ledger.WordValueDecode

theorem strictMono_zero_add_le (c : ℕ → ℕ) (hc : StrictMono c)
    (n : ℕ) : c 0 + n ≤ c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hc (show n < n + 1 by omega)
    omega

theorem c0_le_of_c42_lt (l : ℕ) (c : ℕ → ℕ) (hc : StrictMono c)
    (h : c 42 < l) : c 0 ≤ l - 43 := by
  have h42 := strictMono_zero_add_le c hc 42
  omega

theorem width_nonneg (l k : ℕ) (hk : k ≤ l - 43) :
    0 ≤ 9 * ((2 / 3 : ℚ) ^ k * (2 ^ 43 - 1))
      - 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1)) := by
  have hpow : (2 / 3 : ℚ) ^ (l - 43) ≤ (2 / 3 : ℚ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h43 : (0 : ℚ) ≤ 2 ^ 43 - 1 := by norm_num
  have heq : 9 * ((2 / 3 : ℚ) ^ k * (2 ^ 43 - 1))
        - 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
      = 9 * (2 ^ 43 - 1) * ((2 / 3 : ℚ) ^ k - (2 / 3 : ℚ) ^ (l - 43)) := by
    ring
  rw [heq]
  apply mul_nonneg
  · positivity
  · linarith

theorem dominating_lt_one :
    9 * ((2 / 3 : ℚ) ^ 79 * (2 ^ 43 - 1)) < 1 := by norm_num

theorem dominating_78_gt_one :
    1 < 9 * ((2 / 3 : ℚ) ^ 78 * (2 ^ 43 - 1)) := by norm_num

theorem width_lt_one (l k : ℕ) (hk79 : 79 ≤ k) :
    9 * ((2 / 3 : ℚ) ^ k * (2 ^ 43 - 1))
      - 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1)) < 1 := by
  have hpow : (2 / 3 : ℚ) ^ k ≤ (2 / 3 : ℚ) ^ 79 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk79
  have h43 : (0 : ℚ) ≤ 2 ^ 43 - 1 := by norm_num
  have hsub : (0 : ℚ) ≤ 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1)) := by
    positivity
  have hle : 9 * ((2 / 3 : ℚ) ^ k * (2 ^ 43 - 1))
      ≤ 9 * ((2 / 3 : ℚ) ^ 79 * (2 ^ 43 - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hpow h43
  linarith [dominating_lt_one]

theorem sandwich_width_lt_one (l : ℕ) (hl : 45 ≤ l)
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
    (hc79 : 79 ≤ c 0) :
    (8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45))
      - (8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45)) < 1
    ∧ 8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) ≤ omSum (omOf d)
    ∧ omSum (omOf d)
      ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) := by
  obtain ⟨hlo, hhi⟩ := omSum_pair_sandwich_sharp l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
  have hw := width_lt_one l (c 0) hc79
  refine ⟨?_, hlo, hhi⟩
  linarith

end CollatzConjecture.Gap45WindowWidth
