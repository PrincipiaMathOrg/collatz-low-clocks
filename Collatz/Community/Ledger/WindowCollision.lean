import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# Collision bound for block starts inside one complete window

Block starts at time `t` from the complete window `n = r + 2^t w` (`r < 2^t`, `w < 2^ℓ`) hit every
residue `a mod 2^ℓ` exactly `2^t` times (`fiber_full`; via `TerrasRounds.shift` and the
invertibility of `3^J mod 2^ℓ`). Hence for ANY sub-family `S` of the window, the residue counts
`c_a` satisfy `∑_a c_a^2 ≤ 2^t |S|` (`collision`), i.e. with `ω_a = c_a/|S|`:
`2^ℓ ∑ ω_a^2 ≤ 2^(t+ℓ) / |S|` — the collision sum of brief §5 D is at most the inverse density of
the selected starts in the window. (By the bit-budget obstruction n-803535455d this only applies
while `t + ℓ` fits in the window.)
-/

namespace CollatzConjecture.WindowCollision


open Finset CollatzConjecture.SignedPrefixGate

theorem unit_count (c J ℓ a : ℕ) (ha : a < 2 ^ ℓ) :
    ((range (2 ^ ℓ)).filter (fun w => (c + 3 ^ J * w) % 2 ^ ℓ = a)).card = 1 := by
  set f : ℕ → ℕ := fun w => (c + 3 ^ J * w) % 2 ^ ℓ with hf
  have hcop : Nat.Coprime (2 ^ ℓ) (3 ^ J) := Nat.Coprime.pow _ _ (by norm_num)
  have inj : ∀ w₁ ∈ range (2 ^ ℓ), ∀ w₂ ∈ range (2 ^ ℓ), f w₁ = f w₂ → w₁ = w₂ := by
    intro w₁ h₁ w₂ h₂ h
    rw [mem_range] at h₁ h₂
    have h' : c + 3 ^ J * w₁ ≡ c + 3 ^ J * w₂ [MOD 2 ^ ℓ] := h
    have h'' : 3 ^ J * w₁ ≡ 3 ^ J * w₂ [MOD 2 ^ ℓ] := Nat.ModEq.add_left_cancel' c h'
    have h3 : w₁ ≡ w₂ [MOD 2 ^ ℓ] := Nat.ModEq.cancel_left_of_coprime hcop h''
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h3
  have maps : ∀ w ∈ range (2 ^ ℓ), f w ∈ range (2 ^ ℓ) := fun w _ =>
    mem_range.mpr (Nat.mod_lt _ (by positivity))
  have surj := surj_on_of_inj_on_of_card_le (s := range (2 ^ ℓ)) (t := range (2 ^ ℓ))
    (fun w hw => f w) (fun w hw => maps w hw) (fun w₁ w₂ h₁ h₂ h => inj w₁ h₁ w₂ h₂ h) le_rfl
  obtain ⟨w, hw, hwa⟩ := surj a (mem_range.mpr ha)
  rw [card_eq_one]
  refine ⟨w, ?_⟩
  ext v
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hv, hva⟩
    exact inj v hv w hw (by show f v = f w; rw [← hwa]; exact hva)
  · rintro rfl
    exact ⟨hw, hwa.symm⟩

theorem fiber_pairs (t ℓ a r : ℕ) (ha : a < 2 ^ ℓ) :
    ((range (2 ^ ℓ)).filter
      (fun w => shortcutStep^[t] (r + 2 ^ t * w) % 2 ^ ℓ = a)).card = 1 := by
  have := unit_count (shortcutStep^[t] r) (oddCount t r) ℓ a ha
  refine Eq.trans ?_ this
  congr 1
  exact filter_congr fun w _ => by rw [TerrasRounds.shift]

theorem fiber_full (t ℓ a : ℕ) (ha : a < 2 ^ ℓ) :
    ((range (2 ^ t) ×ˢ range (2 ^ ℓ)).filter
      (fun p => shortcutStep^[t] (p.1 + 2 ^ t * p.2) % 2 ^ ℓ = a)).card = 2 ^ t := by
  rw [card_filter, sum_product]
  dsimp only
  have : ∀ r ∈ range (2 ^ t), (∑ w ∈ range (2 ^ ℓ),
      if shortcutStep^[t] (r + 2 ^ t * w) % 2 ^ ℓ = a then 1 else 0) = 1 := by
    intro r _
    rw [← card_filter]
    exact fiber_pairs t ℓ a r ha
  rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul, mul_one]

theorem collision (t ℓ : ℕ) (S : Finset (ℕ × ℕ)) (hS : S ⊆ range (2 ^ t) ×ˢ range (2 ^ ℓ)) :
    ∑ a ∈ range (2 ^ ℓ), ((S.filter
      (fun p => shortcutStep^[t] (p.1 + 2 ^ t * p.2) % 2 ^ ℓ = a)).card) ^ 2 ≤ 2 ^ t * S.card := by
  set c : ℕ → ℕ := fun a => (S.filter
    (fun p => shortcutStep^[t] (p.1 + 2 ^ t * p.2) % 2 ^ ℓ = a)).card with hc
  have hle : ∀ a ∈ range (2 ^ ℓ), c a ≤ 2 ^ t := by
    intro a ha
    rw [← fiber_full t ℓ a (mem_range.mp ha)]
    exact card_le_card (filter_subset_filter _ hS)
  have htot : ∑ a ∈ range (2 ^ ℓ), c a = S.card := by
    refine (card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ => shortcutStep^[t] (p.1 + 2 ^ t * p.2) % 2 ^ ℓ)
      (t := range (2 ^ ℓ)) ?_).symm
    intro p _
    simp only [Finset.mem_coe, mem_range]
    exact Nat.mod_lt _ (by positivity)
  calc ∑ a ∈ range (2 ^ ℓ), c a ^ 2 ≤ ∑ a ∈ range (2 ^ ℓ), 2 ^ t * c a := by
        refine sum_le_sum fun a ha => ?_
        rw [sq]
        exact Nat.mul_le_mul_right _ (hle a ha)
    _ = 2 ^ t * S.card := by rw [← mul_sum, htot]

end CollatzConjecture.WindowCollision
