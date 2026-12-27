import Mathlib
import Collatz.Community.Ledger.Gap45DecodeLink
import Collatz.Community.Ledger.Gap45OmSumBounds
import Collatz.Community.Ledger.Gap45ComplementSharp

/-! Sharp lower bound for the Gap45 complement sum.
For StrictMono c with c i < l (i < 43), c i <= l - 43 + i, so the
gap-43 complement sum C >= (2/3)^(l-43) * (2^43 - 1), attained by
the top-consecutive complement c i = l - 43 + i.  This sharpens
Gap45OmSumBounds.complement_sum_lower (which ignores StrictMono)
by a factor of about 4/3 and is best possible.  Pair corollary:
S >= 8 + 9 * (2/3)^(l-43) * (2^43 - 1) + 1 / 3^(l-45).
K-identification and B_t scan identification NOT proved.
Nothing here proves S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45ComplementLowerSharp

open CollatzConjecture.Gap45DecodeLink
open CollatzConjecture.Gap45OmSumBounds
open CollatzConjecture.Gap45ComplementSharp
open Collatz.Community.Ledger.WordValueDecode

/-- Strictly monotone naturals grow at least by one per step,
from any starting index. -/
theorem strictMono_add_le_of_le {c : ℕ → ℕ} (hc : StrictMono c)
    (i k : ℕ) : c i + k ≤ c (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h := hc (show i + k < i + (k + 1) by omega)
      omega

/-- Sharp lower bound for the gap-43 complement sum. -/
theorem complement_sum_lower_sharp {l : ℕ} (hl : 43 ≤ l)
    {c : ℕ → ℕ} (hc : StrictMono c)
    (hclt : ∀ i : ℕ, i < 43 → c i < l) :
    (2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1)
      ≤ ∑ i ∈ Finset.range 43,
          (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i) := by
  rw [← sum_two_pow 43, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi43 : i < 43 := Finset.mem_range.mp hi
  have hstep := strictMono_add_le_of_le hc i (42 - i)
  have h42 : i + (42 - i) = 42 := by omega
  rw [h42] at hstep
  have hc42 : c 42 < l := hclt 42 (by norm_num)
  have hci : c i ≤ l - 43 + i := by omega
  have hle : (2 / 3 : ℚ) ^ (l - 43 + i) ≤ (2 / 3) ^ (c i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hci
  calc (2 / 3 : ℚ) ^ (l - 43) * 2 ^ i
      = 3 ^ i * (2 / 3) ^ (l - 43 + i) := by
        rw [pow_add, div_pow, div_pow]
        field_simp
    _ ≤ 3 ^ i * (2 / 3) ^ (c i) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i) := by
        rw [complement_term i (c i)]

/-- The sharp lower bound is attained by the top-consecutive
complement, hence best possible. -/
theorem complement_sum_lower_attained {l : ℕ} (hl : 43 ≤ l) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ (∀ i : ℕ, i < 43 → c i < l) ∧
      (∑ i ∈ Finset.range 43,
          (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i))
        = (2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1) := by
  refine ⟨fun i => l - 43 + i, ?_, ?_, ?_⟩
  · intro a b hab
    simp only
    omega
  · intro i hi
    simp only
    omega
  · exact complement_sum_shift (l - 43)

/-- Pair lower bound for S with the sharp complement bound,
hypotheses as in omSum_eq_of_pair. -/
theorem omSum_ge_sharp_of_pair (l : ℕ) (hl : 45 ≤ l)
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
    8 + 9 * ((2 / 3 : ℚ) ^ (l - 43) * (2 ^ 43 - 1))
        + 1 / (3 : ℚ) ^ (l - 45)
      ≤ omSum (omOf d) := by
  obtain ⟨heq, _⟩ := omSum_eq_of_pair l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover hdiff
  have hC := complement_sum_lower_sharp (by omega) hc hclt
  rw [heq]
  linarith [hC]

end CollatzConjecture.Gap45ComplementLowerSharp
