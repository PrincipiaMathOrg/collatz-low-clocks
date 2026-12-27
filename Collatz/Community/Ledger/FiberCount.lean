import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# Fibres of `T^ℓ`: at most one point per residue class mod `2^ℓ`

`fiber_card`: for every `ℓ N y`, the starts `z < 2^ℓ N` with `T^ℓ z = y` number at most
`#{s < 2^ℓ : T^ℓ s ≤ y}`. Proof: `z ↦ z mod 2^ℓ` is injective on the fibre, because
`T^ℓ (s + 2^ℓ w) = T^ℓ s + 3^J w` (`TerrasRounds.shift`) is strictly increasing in `w`.

This is a multiplicity bound of the kind the record-charging step of n-a9bd8a5d1a §2 needs
(how many starts can visit a fixed value at a fixed time); see n-ed65624402.
-/

namespace CollatzConjecture.FiberCount


open Finset CollatzConjecture.SignedPrefixGate CollatzConjecture.TerrasRounds

theorem fiber_card (ℓ N y : ℕ) :
    ((range (2 ^ ℓ * N)).filter (fun z => shortcutStep^[ℓ] z = y)).card ≤
      ((range (2 ^ ℓ)).filter (fun s => shortcutStep^[ℓ] s ≤ y)).card := by
  apply Finset.card_le_card_of_injOn (fun z => z % 2 ^ ℓ)
  · intro z hz
    simp only [Finset.mem_coe, mem_filter, mem_range] at hz ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have e := shift ℓ (z % 2 ^ ℓ) (z / 2 ^ ℓ)
    rw [Nat.mod_add_div] at e
    rw [← hz.2, e]
    exact Nat.le_add_right _ _
  · intro z hz z' hz' h
    simp only [Finset.mem_coe, mem_filter, mem_range] at hz hz'
    simp only at h
    have e := shift ℓ (z % 2 ^ ℓ) (z / 2 ^ ℓ)
    have e' := shift ℓ (z' % 2 ^ ℓ) (z' / 2 ^ ℓ)
    rw [Nat.mod_add_div] at e e'
    rw [h] at e
    have hs : shortcutStep^[ℓ] (z' % 2 ^ ℓ) + 3 ^ oddCount ℓ (z' % 2 ^ ℓ) * (z / 2 ^ ℓ) =
        shortcutStep^[ℓ] (z' % 2 ^ ℓ) + 3 ^ oddCount ℓ (z' % 2 ^ ℓ) * (z' / 2 ^ ℓ) := by
      rw [← e, ← e', hz.2, hz'.2]
    have hq := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel hs)
    calc z = z % 2 ^ ℓ + 2 ^ ℓ * (z / 2 ^ ℓ) := (Nat.mod_add_div _ _).symm
      _ = z' % 2 ^ ℓ + 2 ^ ℓ * (z' / 2 ^ ℓ) := by rw [h, hq]
      _ = z' := Nat.mod_add_div _ _

end CollatzConjecture.FiberCount
