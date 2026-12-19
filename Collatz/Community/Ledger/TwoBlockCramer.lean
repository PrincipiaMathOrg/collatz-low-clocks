import Mathlib

/-!
# Two-block closed words: Cramer and deficit forms (n-9915964eea, lean-74a80e750f83)

Block equations `2^(B₀+L₁) U₁ - 3^(k₀) U₀ = F₀` and `2^(B₁+L₀) U₀ - 3^(k₁) U₁ = F₁` give, with
`D = 2^s - 3^k`, `s = B₀+L₁+B₁+L₀`, `k = k₀+k₁`:
`D U₀ = 3^(k₁) F₀ + 2^(B₀+L₁) F₁` and `D U₁ = 3^(k₀) F₁ + 2^(B₁+L₀) F₀`.
With `k₀ = L₀ + t₀` and `F₀ = 2^(B₀) - 3^(t₀) - Def₀` the first equation is the deficit form
`2^(B₀) Q₁ - 3^(t₀) P₀ = -Def₀`, `Q₁ = 2^(L₁) U₁ - 1`, `P₀ = 3^(L₀) U₀ - 1`.
-/

namespace CollatzConjecture.TwoBlockCramer


theorem cramer_U0 {B₀ L₀ B₁ L₁ k₀ k₁ : ℕ} {U₀ U₁ F₀ F₁ : ℤ}
    (h₀ : 2 ^ (B₀ + L₁) * U₁ - 3 ^ k₀ * U₀ = F₀)
    (h₁ : 2 ^ (B₁ + L₀) * U₀ - 3 ^ k₁ * U₁ = F₁) :
    (2 ^ (B₀ + L₁ + B₁ + L₀) - 3 ^ (k₀ + k₁)) * U₀ = 3 ^ k₁ * F₀ + 2 ^ (B₀ + L₁) * F₁ := by
  rw [show B₀ + L₁ + B₁ + L₀ = (B₀ + L₁) + (B₁ + L₀) by ring, pow_add, pow_add]
  linear_combination (3 : ℤ) ^ k₁ * h₀ + (2 : ℤ) ^ (B₀ + L₁) * h₁

theorem cramer_U1 {B₀ L₀ B₁ L₁ k₀ k₁ : ℕ} {U₀ U₁ F₀ F₁ : ℤ}
    (h₀ : 2 ^ (B₀ + L₁) * U₁ - 3 ^ k₀ * U₀ = F₀)
    (h₁ : 2 ^ (B₁ + L₀) * U₀ - 3 ^ k₁ * U₁ = F₁) :
    (2 ^ (B₀ + L₁ + B₁ + L₀) - 3 ^ (k₀ + k₁)) * U₁ = 3 ^ k₀ * F₁ + 2 ^ (B₁ + L₀) * F₀ := by
  rw [show B₀ + L₁ + B₁ + L₀ = (B₀ + L₁) + (B₁ + L₀) by ring, pow_add, pow_add]
  linear_combination (3 : ℤ) ^ k₀ * h₁ + (2 : ℤ) ^ (B₁ + L₀) * h₀

theorem deficit_form {B₀ L₀ L₁ t₀ : ℕ} {U₀ U₁ Def₀ : ℤ}
    (h₀ : 2 ^ (B₀ + L₁) * U₁ - 3 ^ (L₀ + t₀) * U₀ = 2 ^ B₀ - 3 ^ t₀ - Def₀) :
    2 ^ B₀ * (2 ^ L₁ * U₁ - 1) - 3 ^ t₀ * (3 ^ L₀ * U₀ - 1) = -Def₀ := by
  rw [pow_add, pow_add] at h₀
  linear_combination h₀

end CollatzConjecture.TwoBlockCramer
