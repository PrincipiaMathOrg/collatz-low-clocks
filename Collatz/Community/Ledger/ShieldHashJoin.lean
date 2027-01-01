import Mathlib
import Collatz.Community.Ledger.ShieldLevelLift

/-! # Hash-join congruences for Shield contacts (n-2bcc983c8d, n-dbc0e61a4b section 2)

Part lean-b4a93f2dc622. Builds on `ShieldLevelLift` (`family_lift`, `oddCount`).

For a family `N z = c + 2 ^ e * g * z` at clock `e + L`, the values on the class `a + 2 ^ L * w`
are `Y0 + 3 ^ op * g * w` with `Y0 = T^[e + L] (N a)` and `op` the odd count at `a`. Hence:

* `hit_iff`: a value `X` is taken on the class if and only if `Y0 ≤ X` and
  `3 ^ op * g ∣ X - Y0`.
* `hit_unique`: the parameter `w` is then unique (for `g ≠ 0`).
* `buyer_lower_hit_iff`: for the buyer `82 + 288 * m` with `m = m0 + 2 ^ E * m1` at clock
  `5 + E`, the modulus is `3 ^ (oq + 2)`.
* `buyer_upper_hit_iff`: for the upper arm `737 + 2592 * m`, the modulus is `3 ^ (oq + 4)`.
* `donor_lower_hit_iff`: for the donor `424 + 576 * (2 ^ v * ko) * z` at clock `6 + v + L`.
* `buyer_lower_modEq`, `buyer_upper_modEq`: the congruences in `Nat.ModEq` form.
* `buyer_reparam`, `upper_buyer_reparam`, `upper_root`: every buyer `B0 + 288 s a` with
  `B0 = 82 + 576 j` is `82 + 288 * (2 j + s a)`, and its upper arm is `737 + 2592 * (2 j + s a)`,
  so the criteria hold for all `B0` at once.

Not formalized here: the enumerations (no contact for `t ≤ 4`, three lower hits at `t = 5`)
and any density statement or tail bound. -/

namespace CollatzConjecture.ShieldHashJoin

open CollatzConjecture.ShieldLevelLift

/-- **Hit criterion on a class.** -/
theorem hit_iff (c g e L a X : ℕ) :
    (∃ w, shortcutStep^[e + L] (c + 2 ^ e * g * (a + 2 ^ L * w)) = X) ↔
      shortcutStep^[e + L] (c + 2 ^ e * g * a) ≤ X ∧
        3 ^ oddCount (e + L) (c + 2 ^ e * g * a) * g ∣
          X - shortcutStep^[e + L] (c + 2 ^ e * g * a) := by
  constructor
  · rintro ⟨w, h⟩
    rw [(family_lift c g e L a w).1] at h
    refine ⟨Nat.le.intro h, w, ?_⟩
    rw [← h, Nat.add_sub_cancel_left]
    exact (mul_assoc _ _ _).symm
  · rintro ⟨hle, w, hw⟩
    refine ⟨w, ?_⟩
    have h2 : 3 ^ oddCount (e + L) (c + 2 ^ e * g * a) * (g * w) =
        X - shortcutStep^[e + L] (c + 2 ^ e * g * a) :=
      (mul_assoc _ _ _).symm.trans hw.symm
    rw [(family_lift c g e L a w).1, h2]
    exact Nat.add_sub_of_le hle

/-- The parameter of a hit is unique. -/
theorem hit_unique (c g e L a w w' : ℕ) (hg : g ≠ 0)
    (h : shortcutStep^[e + L] (c + 2 ^ e * g * (a + 2 ^ L * w)) =
      shortcutStep^[e + L] (c + 2 ^ e * g * (a + 2 ^ L * w'))) : w = w' := by
  rw [(family_lift c g e L a w).1, (family_lift c g e L a w').1] at h
  have h1 := Nat.add_left_cancel h
  have h3 : 0 < 3 ^ oddCount (e + L) (c + 2 ^ e * g * a) := by positivity
  have h2 := Nat.eq_of_mul_eq_mul_left h3 h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) h2

/-- **Lower buyer.** `T^[5 + E] (82 + 288 m)` on the class `m = m0 + 2 ^ E * m1`. -/
theorem buyer_lower_hit_iff (m0 E X : ℕ) :
    (∃ m1, shortcutStep^[5 + E] (82 + 288 * (m0 + 2 ^ E * m1)) = X) ↔
      shortcutStep^[5 + E] (82 + 288 * m0) ≤ X ∧
        3 ^ (oddCount (5 + E) (82 + 288 * m0) + 2) ∣
          X - shortcutStep^[5 + E] (82 + 288 * m0) := by
  have e1 : ∀ z : ℕ, 82 + 288 * z = 82 + 2 ^ 5 * 9 * z := by intro z; ring
  have e3 : ∀ o : ℕ, 3 ^ (o + 2) = 3 ^ o * 9 := by intro o; ring
  simp only [e1, e3]
  exact hit_iff 82 9 5 E m0 X

/-- **Upper buyer.** `T^[5 + E] (737 + 2592 m)` on the class `m = m0 + 2 ^ E * m1`. -/
theorem buyer_upper_hit_iff (m0 E X : ℕ) :
    (∃ m1, shortcutStep^[5 + E] (737 + 2592 * (m0 + 2 ^ E * m1)) = X) ↔
      shortcutStep^[5 + E] (737 + 2592 * m0) ≤ X ∧
        3 ^ (oddCount (5 + E) (737 + 2592 * m0) + 4) ∣
          X - shortcutStep^[5 + E] (737 + 2592 * m0) := by
  have e1 : ∀ z : ℕ, 737 + 2592 * z = 737 + 2 ^ 5 * 81 * z := by intro z; ring
  have e3 : ∀ o : ℕ, 3 ^ (o + 4) = 3 ^ o * 81 := by intro o; ring
  simp only [e1, e3]
  exact hit_iff 737 81 5 E m0 X

/-- **Lower donor.** `T^[6 + v + L] (424 + 576 k z)` with `k = 2 ^ v * ko` on the class
`z = a + 2 ^ L * w`. -/
theorem donor_lower_hit_iff (ko v L a X : ℕ) :
    (∃ w, shortcutStep^[6 + v + L] (424 + 576 * (2 ^ v * ko) * (a + 2 ^ L * w)) = X) ↔
      shortcutStep^[6 + v + L] (424 + 576 * (2 ^ v * ko) * a) ≤ X ∧
        3 ^ oddCount (6 + v + L) (424 + 576 * (2 ^ v * ko) * a) * (9 * ko) ∣
          X - shortcutStep^[6 + v + L] (424 + 576 * (2 ^ v * ko) * a) := by
  have e1 : ∀ z : ℕ, 424 + 576 * (2 ^ v * ko) * z = 424 + 2 ^ (6 + v) * (9 * ko) * z := by
    intro z; rw [pow_add]; ring
  simp only [e1]
  exact hit_iff 424 (9 * ko) (6 + v) L a X

/-- The lower buyer value is fixed modulo `3 ^ (oq + 2)` on the class. -/
theorem buyer_lower_modEq (m0 E m1 : ℕ) :
    shortcutStep^[5 + E] (82 + 288 * (m0 + 2 ^ E * m1)) ≡
      shortcutStep^[5 + E] (82 + 288 * m0) [MOD 3 ^ (oddCount (5 + E) (82 + 288 * m0) + 2)] := by
  have h := (buyer_lower_hit_iff m0 E _).mp ⟨m1, rfl⟩
  exact ((Nat.modEq_iff_dvd' h.1).mpr h.2).symm

/-- The upper buyer value is fixed modulo `3 ^ (oq + 4)` on the class. -/
theorem buyer_upper_modEq (m0 E m1 : ℕ) :
    shortcutStep^[5 + E] (737 + 2592 * (m0 + 2 ^ E * m1)) ≡
      shortcutStep^[5 + E] (737 + 2592 * m0)
        [MOD 3 ^ (oddCount (5 + E) (737 + 2592 * m0) + 4)] := by
  have h := (buyer_upper_hit_iff m0 E _).mp ⟨m1, rfl⟩
  exact ((Nat.modEq_iff_dvd' h.1).mpr h.2).symm

/-- Every buyer `B0 + 288 s a` with `B0 = 82 + 576 j` is `82 + 288 m`, `m = 2 j + s a`. -/
theorem buyer_reparam (j s a : ℕ) : 82 + 576 * j + 288 * s * a = 82 + 288 * (2 * j + s * a) := by
  ring

/-- The upper arm of `82 + 288 m` is `737 + 2592 m`. -/
theorem upper_buyer_reparam (m : ℕ) : 9 * (82 + 288 * m) - 1 = 737 + 2592 * m := by omega

/-- The upper arm of the root `82 + 576 j` is `737 + 5184 j`. -/
theorem upper_root (j : ℕ) : 9 * (82 + 576 * j) - 1 = 737 + 5184 * j := by omega

#print axioms hit_iff
#print axioms hit_unique
#print axioms buyer_lower_hit_iff
#print axioms buyer_upper_hit_iff
#print axioms donor_lower_hit_iff
#print axioms buyer_lower_modEq
#print axioms buyer_upper_modEq

end CollatzConjecture.ShieldHashJoin
