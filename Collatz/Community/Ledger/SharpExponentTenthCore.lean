import Collatz.Community.Ledger.SharpExponentNinthCore

namespace SharpExponentTenthCore

/-- Tenth staged slice, sharp exponent -2 measures
(lean-f80aa8d3b880): quadratic scaling arithmetic.
For positive `G`, `(2*G)^2 = 4 * G^2`, `G^2 ≥ G`, and
denominator `G^2 * (1 + L)^2 ≥ G^2`. Integer-seed
budget, cylinder nesting, collision bound, Chebyshev
argument and identification unproved; neither open
step discharged, Collatz not proved. -/
theorem quad_scale (G : Nat) : (2 * G) ^ 2 = 4 * G ^ 2 := by
  ring

theorem quad_ge {G : Nat} (h : 0 < G) : G ≤ G ^ 2 := by
  nlinarith

theorem denom_ge (G L : Nat) :
    G ^ 2 ≤ G ^ 2 * (1 + L) ^ 2 := by
  have h : 1 ≤ (1 + L) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  calc G ^ 2 = G ^ 2 * 1 := by ring
    _ ≤ G ^ 2 * (1 + L) ^ 2 :=
        Nat.mul_le_mul_left _ h

theorem package {G : Nat} (h : 0 < G) (L : Nat) :
    (2 * G) ^ 2 = 4 * G ^ 2 ∧ G ^ 2 ≤ G ^ 2 * (1 + L) ^ 2 :=
  ⟨quad_scale G, denom_ge G L⟩

end SharpExponentTenthCore
