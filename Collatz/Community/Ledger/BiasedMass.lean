import Mathlib
import Collatz.Community.Ledger.AffineOddCount

/-!
# Biased residues: exact count and the Cauchy–Schwarz step of brief §5 D

`card_biased`: the residues `a < 2^ℓ` with at least `J` odd steps among their first `ℓ` number
exactly `∑_{J ≤ j ≤ ℓ} C(ℓ, j)` (parity bijection, `AffineOddCount.exact_count_window`).

`biased_mass`: for any weights `ω` on residues,
`(∑_{biased a} ω a)^2 ≤ (∑_{J ≤ j ≤ ℓ} C(ℓ, j)) · ∑_{a < 2^ℓ} ω a^2`.

`biased_mass_scaled`: if `2^ℓ ∑ ω a^2 ≤ B` then
`2^ℓ (∑_{biased} ω a)^2 ≤ (∑_{J ≤ j ≤ ℓ} C(ℓ,j)) · B`. With `J = ⌈0.6 ℓ⌉` the binomial tail is
`≤ 2^{H_2(0.6) ℓ}`, so the collision hypothesis `2^ℓ ∑ ω^2 = O(2^{0.02 ℓ})` of n-a9bd8a5d1a §5 D
gives biased mass `O(2^{(H_2(0.6) - 1 + 0.02) ℓ / 2})`, a power saving.
-/

namespace CollatzConjecture.BiasedMass


open Finset CollatzConjecture.SignedPrefixGate

theorem card_biased (ℓ J : ℕ) :
    ((range (2 ^ ℓ)).filter (fun a => J ≤ oddCount ℓ a)).card =
      ∑ j ∈ Ico J (ℓ + 1), ℓ.choose j := by
  rw [card_eq_sum_card_fiberwise (f := fun s => oddCount ℓ s) (t := Ico J (ℓ + 1))]
  · refine sum_congr rfl fun j hj => ?_
    have := AffineOddCount.exact_count_window ℓ 0 1 0 j (by norm_num)
    simp only [zero_add, one_mul] at this
    rw [← this, range_eq_Ico, filter_filter]
    refine congrArg card (filter_congr fun t _ => ?_)
    rw [mem_Ico] at hj
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      have h' : oddCount ℓ t = j := h
      show J ≤ oddCount ℓ t
      omega
  · intro t ht
    rw [Finset.mem_coe, mem_filter] at ht
    rw [Finset.mem_coe, mem_Ico]
    exact ⟨ht.2, Nat.lt_succ_of_le (oddCount_le ℓ t)⟩

theorem biased_mass (ℓ J : ℕ) (ω : ℕ → ℝ) :
    (∑ a ∈ (range (2 ^ ℓ)).filter (fun a => J ≤ oddCount ℓ a), ω a) ^ 2 ≤
      (∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ)) * ∑ a ∈ range (2 ^ ℓ), ω a ^ 2 := by
  set s := (range (2 ^ ℓ)).filter (fun a => J ≤ oddCount ℓ a) with hs
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) ω
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have hsub : ∑ a ∈ s, ω a ^ 2 ≤ ∑ a ∈ range (2 ^ ℓ), ω a ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hc : (s.card : ℝ) = ∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ) := by
    rw [hs, card_biased]; push_cast; rfl
  calc _ ≤ (s.card : ℝ) * ∑ a ∈ s, ω a ^ 2 := h
    _ ≤ (s.card : ℝ) * ∑ a ∈ range (2 ^ ℓ), ω a ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    _ = _ := by rw [hc]

theorem biased_mass_scaled (ℓ J : ℕ) (ω : ℕ → ℝ) (B : ℝ)
    (hB : (2 : ℝ) ^ ℓ * ∑ a ∈ range (2 ^ ℓ), ω a ^ 2 ≤ B) :
    (2 : ℝ) ^ ℓ * (∑ a ∈ (range (2 ^ ℓ)).filter (fun a => J ≤ oddCount ℓ a), ω a) ^ 2 ≤
      (∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ)) * B := by
  have h := biased_mass ℓ J ω
  have hN : 0 ≤ ∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ 2 ^ ℓ := by positivity
  calc (2 : ℝ) ^ ℓ * _ ≤ 2 ^ ℓ * ((∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ)) *
        ∑ a ∈ range (2 ^ ℓ), ω a ^ 2) := mul_le_mul_of_nonneg_left h hP
    _ = (∑ j ∈ Ico J (ℓ + 1), (ℓ.choose j : ℝ)) * (2 ^ ℓ * ∑ a ∈ range (2 ^ ℓ), ω a ^ 2) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hN

end CollatzConjecture.BiasedMass
