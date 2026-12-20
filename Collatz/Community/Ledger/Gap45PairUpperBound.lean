import Mathlib
import Collatz.Community.Ledger.Gap45DecodeLink
import Collatz.Community.Ledger.Gap45OmSumBounds
import Collatz.Community.Ledger.Gap45SMinusEight

/-! Gap45 pair upper bound and two-sided sandwich (companion).
For a strictly monotone gap-43 complement c, c i >= c 0 + i, so
the complement sum C <= (2/3)^(c 0) * (2^43 - 1).  Combined
with Gap45DecodeLink.omSum_eq_of_pair and the landed lower
bound Gap45SMinusEight.omSum_ge_of_pair, a gap45/gap43 pair
with word-value difference 1 satisfies an explicit two-sided
sandwich for S = omSum (omOf d), in particular S <= 9 * 2^43.
K-identification and B_t scan identification NOT proved.
Nothing here proves S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45PairUpperBound

open CollatzConjecture.Gap45DecodeLink
open CollatzConjecture.Gap45OmSumBounds
open CollatzConjecture.Gap45SMinusEight
open Collatz.Community.Ledger.WordValueDecode

/-- Strictly monotone naturals grow at least by one per step. -/
theorem strictMono_add_le {c : ℕ → ℕ} (hc : StrictMono c)
    (i : ℕ) : c 0 + i ≤ c i := by
  induction i with
  | zero => simp
  | succ i ih =>
      have h := hc (Nat.lt_succ_self i)
      have heq : c (i + 1) = c i.succ := rfl
      omega

/-- Upper bound for the gap-43 complement sum. -/
theorem complement_sum_upper {c : ℕ → ℕ} (hc : StrictMono c) :
    (∑ i ∈ Finset.range 43,
        (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i))
      ≤ (2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1) := by
  rw [← sum_two_pow 43, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [complement_term i (c i)]
  have hle : (2 / 3 : ℚ) ^ (c i) ≤ (2 / 3) ^ (c 0 + i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (strictMono_add_le hc i)
  calc (3 : ℚ) ^ i * (2 / 3) ^ (c i)
      ≤ 3 ^ i * (2 / 3) ^ (c 0 + i) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 / 3) ^ (c 0) * 2 ^ i := by
        rw [pow_add, div_pow, div_pow]
        field_simp

/-- Pair upper bound for S, hypotheses as in omSum_eq_of_pair. -/
theorem omSum_le_of_pair (l : ℕ) (hl : 45 ≤ l)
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
    omSum (omOf d)
      ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) := by
  obtain ⟨heq, _⟩ := omSum_eq_of_pair l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
  have hC := complement_sum_upper hc
  rw [heq]
  linarith [hC]

/-- Coarse absolute upper bound S <= 9 * 2^43 for such a pair. -/
theorem omSum_le_nine_mul_two_pow43_of_pair (l : ℕ) (hl : 45 ≤ l)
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
    omSum (omOf d) ≤ 9 * (2 : ℚ) ^ 43 := by
  have hle := omSum_le_of_pair l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
  have h1 : (2 / 3 : ℚ) ^ (c 0) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℚ) / (3 : ℚ) ^ (l - 45) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have h3 : (0 : ℚ) ≤ (2 : ℚ) ^ 43 - 1 := by norm_num
  nlinarith [hle, h1, h2, h3,
    mul_le_mul_of_nonneg_right h1 h3]

/-- Two-sided sandwich combining the landed lower bound. -/
theorem omSum_pair_sandwich (l : ℕ) (hl : 45 ≤ l)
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
      ≤ omSum (omOf d)
    ∧ omSum (omOf d)
      ≤ 8 + 9 * ((2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45) :=
  ⟨omSum_ge_of_pair l hl p q c d hp hq hc hd
      hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff,
   omSum_le_of_pair l hl p q c d hp hq hc hd
      hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff⟩

end CollatzConjecture.Gap45PairUpperBound
