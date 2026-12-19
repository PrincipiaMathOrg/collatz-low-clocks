import Mathlib

namespace CollatzConjecture.SelectedOwnerNode97Exclusion

open Finset

/-- Census uniqueness core: if the selected-owner set is exactly the
singleton `(97, 0)`, every selected owner is node `97` at gate `0`.
The census itself is an explicit hypothesis. -/
theorem selected_unique (selected : Finset (ℕ × ℕ))
    (hcensus : selected = {(97, 0)})
    {node gate : ℕ} (hmem : (node, gate) ∈ selected) :
    node = 97 ∧ gate = 0 := by
  rw [hcensus] at hmem
  simp at hmem
  exact hmem

/-- No Floor cylinder can be selected if Floor selections are exactly
those with node different from `97` in the census model. The Floor
characterisation is an explicit hypothesis. -/
theorem no_floor_selected (selected : Finset (ℕ × ℕ))
    (hcensus : selected = {(97, 0)})
    (isFloor : ℕ × ℕ → Prop)
    (hfloor : ∀ p, isFloor p → p.1 ≠ 97) :
    ∀ p ∈ selected, ¬ isFloor p := by
  intro p hp hfp
  have h97 : p.1 = 97 := by
    have := selected_unique selected hcensus hp
    exact this.1
  exact hfloor p hfp h97

/-- The ternary and binary cylinder moduli are coprime. -/
theorem moduli_coprime : Nat.Coprime (3 ^ 44) 131072 := by
  norm_num [Nat.coprime_pow_left_iff, Nat.coprime_pow_right_iff]

/-- Combined cylinder modulus for `3^44 ∣ 291 + 1024h` together with
`h ≡ 50274 [MOD 131072]`, using coprimality. -/
theorem combined_modulus :
    3 ^ 44 * 131072 = 129075891691010291516178432 := by
  norm_num

/-- Difference form of the ternary condition: two parameters satisfying
`3^44 ∣ 291 + 1024h` have difference divisible by `3^44`, because
`1024` is coprime to `3^44`. -/
theorem ternary_difference_dvd {h₁ h₂ : ℤ}
    (h₁dvd : (3 : ℤ) ^ 44 ∣ 291 + 1024 * h₁)
    (h₂dvd : (3 : ℤ) ^ 44 ∣ 291 + 1024 * h₂) :
    (3 : ℤ) ^ 44 ∣ h₁ - h₂ := by
  have hdiff : (3 : ℤ) ^ 44 ∣ 1024 * (h₁ - h₂) := by
    have := dvd_sub h₁dvd h₂dvd
    convert this using 1
    ring
  have hcop : IsCoprime ((3 : ℤ) ^ 44) 1024 := by
    norm_num [IsCoprime, Int.gcd]
  exact hcop.dvd_of_dvd_mul_left hdiff

/-- The binary residue class has exact density `1/131072`, and the
combined coprime cylinder is strictly thinner. -/
theorem combined_thinner :
    (1 : ℝ) / (3 ^ 44 * 131072) < 1 / 131072 := by
  apply one_div_lt_one_div_of_lt
  · norm_num
  · norm_num

end CollatzConjecture.SelectedOwnerNode97Exclusion
