import Mathlib

/-! # Upper-alias parent lower bound

With `3^D u = 1 + 2^g v`, `3 v' + 1 = 2^a v` (`a ≥ 1`, `v ≥ 1`) and `27 u' = 1 + 2^G v'`:
`2^(G+a) 3^D u ≤ 81 · 2^(g+2) u'`.

Proof: multiply by 27 and substitute.  `27 · 2^(G+a) 3^D u = 27·2^(G+a) + 27·2^(G+g)(3v'+1)`, and
`27 · 81 · 2^(g+2) u' = 81·2^(g+2) + 324·2^(g+G) v'`.  Since `2^a ≤ 2^a v = 3v'+1` and `v' ≥ 1`
(`3v'+1` is even), the left side is at most `81·2^(G+g) v' + 54·2^(G+g) ≤ 243·2^(G+g) v'`. -/

namespace CollatzConjecture.UpperAliasParent

theorem alias_parent_lower (g D G a u v v' u' : ℕ) (ha : 1 ≤ a) (hv : 1 ≤ v)
    (hx : 3 ^ D * u = 1 + 2 ^ g * v) (hv' : 3 * v' + 1 = 2 ^ a * v)
    (hu' : 27 * u' = 1 + 2 ^ G * v') :
    2 ^ (G + a) * 3 ^ D * u ≤ 81 * 2 ^ (g + 2) * u' := by
  -- v' ≥ 1: 3 v' + 1 = 2^a v is even
  have hev : 2 ∣ 2 ^ a * v := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) v
  have hv'1 : 1 ≤ v' := by omega
  -- 2^a ≤ 3 v' + 1
  have hZ : 2 ^ a ≤ 3 * v' + 1 := by
    rw [hv']; exact Nat.le_mul_of_pos_right _ hv
  have lhs : 2 ^ (G + a) * 3 ^ D * u = 2 ^ G * 2 ^ a * (3 ^ D * u) := by
    rw [pow_add]; ring
  have rhs : 81 * 2 ^ (g + 2) * u' = 12 * 2 ^ g * (27 * u') := by
    rw [pow_add]; ring
  rw [lhs, rhs, hx, hu']
  have e : 2 ^ G * 2 ^ a * (1 + 2 ^ g * v) = 2 ^ G * 2 ^ a + 2 ^ G * 2 ^ g * (3 * v' + 1) := by
    rw [hv']; ring
  rw [e]
  have b1 : 2 ^ G * 2 ^ a ≤ 2 ^ G * (3 * v' + 1) := Nat.mul_le_mul_left _ hZ
  have hY1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have b2 : 2 ^ G * (3 * v' + 1) ≤ 2 ^ G * 2 ^ g * (3 * v' + 1) := by
    calc 2 ^ G * (3 * v' + 1) = 2 ^ G * (3 * v' + 1) * 1 := by ring
      _ ≤ 2 ^ G * (3 * v' + 1) * 2 ^ g := Nat.mul_le_mul_left _ hY1
      _ = 2 ^ G * 2 ^ g * (3 * v' + 1) := by ring
  have b3 := Nat.mul_le_mul_left (2 ^ G * 2 ^ g) hv'1
  nlinarith [b1, b2, b3]

#print axioms alias_parent_lower

end CollatzConjecture.UpperAliasParent
