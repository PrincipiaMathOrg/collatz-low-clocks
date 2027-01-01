import Mathlib
import Collatz.Community.Ledger.BiasedMass

/-!
# Binomial tail bound and the biased-mass saving of brief §5 D

`tail_bound`: for `1/2 ≤ p ≤ 1` and `J ≤ ℓ`,
`(∑_{J ≤ j ≤ ℓ} C(ℓ,j)) · p^J (1-p)^(ℓ-J) ≤ 1`.
With `p = J/ℓ` this is the entropy bound `∑_{j ≥ J} C(ℓ,j) ≤ 2^{H_2(J/ℓ) ℓ}`.

`biased_saving`: if `2^ℓ ∑_{a<2^ℓ} ω a^2 ≤ B` then
`2^ℓ (∑_{a biased} ω a)^2 · p^J (1-p)^(ℓ-J) ≤ B`, where biased means at least `J` odd steps among
the first `ℓ`. For `J/ℓ ≈ 0.6`, `p = 0.6`: biased mass `≤ (B · 2^{(H_2(0.6) - 1) ℓ})^{1/2}`,
`H_2(0.6) ≈ 0.971`, a power saving whenever `B = O(2^{0.02 ℓ})`.
-/

namespace CollatzConjecture.BinomTail


open Finset CollatzConjecture.SignedPrefixGate

theorem tail_bound (ℓ J : ℕ) (hJ : J ≤ ℓ) (p : ℝ) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    (∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ)) * (p ^ J * (1 - p) ^ (ℓ - J)) ≤ 1 := by
  have hq : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hsum : ∑ j ∈ range (ℓ + 1), p ^ j * (1 - p) ^ (ℓ - j) * (ℓ.choose j : ℝ) = 1 := by
    rw [← add_pow]; simp
  rw [sum_mul]
  calc ∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ) * (p ^ J * (1 - p) ^ (ℓ - J))
      ≤ ∑ j ∈ Ico J (ℓ + 1), p ^ j * (1 - p) ^ (ℓ - j) * (ℓ.choose j : ℝ) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Ico] at hj
        have e1 : p ^ j = p ^ J * p ^ (j - J) := by
          rw [← pow_add]; congr 1; omega
        have e2 : (1 - p) ^ (ℓ - J) = (1 - p) ^ (ℓ - j) * (1 - p) ^ (j - J) := by
          rw [← pow_add]; congr 1; omega
        have hle : (1 - p) ^ (j - J) ≤ p ^ (j - J) := pow_le_pow_left₀ hq hqp _
        rw [e1, e2]
        have h1 : 0 ≤ p ^ J := pow_nonneg hp0 _
        have h2 : 0 ≤ (1 - p) ^ (ℓ - j) := pow_nonneg hq _
        have h3 : (0 : ℝ) ≤ ℓ.choose j := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg h1 h2) h3)
        linarith [this]
    _ ≤ ∑ j ∈ range (ℓ + 1), p ^ j * (1 - p) ^ (ℓ - j) * (ℓ.choose j : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ?_
        · intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
        · exact mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq _)) (Nat.cast_nonneg _)
    _ = 1 := hsum

theorem biased_saving (ℓ J : ℕ) (hJ : J ≤ ℓ) (p : ℝ) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    (ω : ℕ → ℝ) (B : ℝ) (hB : (2 : ℝ) ^ ℓ * ∑ a ∈ range (2 ^ ℓ), ω a ^ 2 ≤ B) :
    (2 : ℝ) ^ ℓ * (∑ a ∈ (range (2 ^ ℓ)).filter (fun a => J ≤ oddCount ℓ a), ω a) ^ 2 *
      (p ^ J * (1 - p) ^ (ℓ - J)) ≤ B := by
  have h := BiasedMass.biased_mass_scaled ℓ J ω B hB
  have t := tail_bound ℓ J hJ p hp hp1
  have hw : 0 ≤ p ^ J * (1 - p) ^ (ℓ - J) :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sq_nonneg _)) hB
  calc _ ≤ (∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ)) * B * (p ^ J * (1 - p) ^ (ℓ - J)) :=
        mul_le_mul_of_nonneg_right h hw
    _ = ((∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ)) * (p ^ J * (1 - p) ^ (ℓ - J))) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right t hB0
    _ = B := one_mul B

end CollatzConjecture.BinomTail
