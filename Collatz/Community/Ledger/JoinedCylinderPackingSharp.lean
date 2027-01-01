import Mathlib
import Collatz.Community.Ledger.JoinedCylinderPacking

/-! Sharpness companion (lean-g, lean-e8adf1534d9b): sharpness of JoinedCylinderPacking bound.
The arithmetic progression a + i*2^f attains the packing count. -/

namespace CollatzConjecture.JoinedCylinderPackingSharp

theorem card_progression (a f n : ℕ) :
    ((Finset.range n).image (fun i => a + i * 2 ^ f)).card = n := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ h
  have hpos : 0 < 2 ^ f := by positivity
  simp only at h
  have : i * 2 ^ f = j * 2 ^ f := by omega
  exact Nat.mul_right_cancel hpos this

theorem progression_in_cylinder (a f k i : ℕ) :
    2 ^ f ∣ 3 ^ k * ((a + i * 2 ^ f) - a) := by
  rw [Nat.add_sub_cancel_left]
  exact ⟨3 ^ k * i, by ring⟩

end CollatzConjecture.JoinedCylinderPackingSharp
