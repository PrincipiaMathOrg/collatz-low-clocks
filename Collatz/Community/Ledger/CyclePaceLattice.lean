import Mathlib

/-!
# Cycle pace versus denominator (n-1c58c759ae, lattice lemma)

Part lean-e2a94aa9c628. In a commutative group, relations `a ^ L = b ^ S` and
`a ^ (2 m) = b ^ (3 m)` force `(a / b) ^ (m (3 L - 2 S)) = 1`. In `(ZMod q)ˣ` with `a = 3`,
`b = 2` this says: if `q ∣ 9 ^ m - 8 ^ m` and `q ∣ 3 ^ L - 2 ^ S`, then the order of
`3 · 2⁻¹` modulo `q` divides `m (3 L - 2 S)`. So a `T`-cycle `(L, S)` whose denominator `q`
also divides `9 ^ m - 8 ^ m` either keeps exact pace (`3 L = 2 S`) or has
`m |3 L - 2 S| ≥ ord_q (3/2)`.

* `pow_eq_of_relations`, `orderOf_div_dvd`: the group statement.
* `orderOf_three_div_two_dvd`: the `ZMod q` statement.
* `orderOf_three_div_two_le`: when `2 S < 3 L` (the cycle runs ahead), `ord_q (3/2) ≤ m (3 L - 2 S)`.

`ord_q(3/2)` is at most the index `|⟨2, 3⟩|` used in n-1c58c759ae, so this is the same
dichotomy with a smaller (but explicit) constant.
-/

namespace CollatzConjecture.CyclePaceLattice

/-- The group identity behind the lemma. -/
theorem pow_eq_of_relations {G : Type*} [CommGroup G] (a b : G) (m L S : ℕ)
    (e1 : a ^ L = b ^ S) (e2 : a ^ (2 * m) = b ^ (3 * m)) :
    (a / b) ^ (3 * m * L) = (a / b) ^ (2 * m * S) := by
  have hA : a ^ (3 * m * L) = b ^ (3 * m * S) := by
    calc a ^ (3 * m * L) = (a ^ L) ^ (3 * m) := by rw [← pow_mul]; congr 1; ring
      _ = (b ^ S) ^ (3 * m) := by rw [e1]
      _ = b ^ (3 * m * S) := by rw [← pow_mul]; congr 1; ring
  have hB : a ^ (2 * m * S) = b ^ (3 * m * S) := by
    calc a ^ (2 * m * S) = (a ^ (2 * m)) ^ S := by rw [← pow_mul]
      _ = (b ^ (3 * m)) ^ S := by rw [e2]
      _ = b ^ (3 * m * S) := by rw [← pow_mul]
  have hC : b ^ (3 * m * L) = a ^ (2 * m * L) := by
    calc b ^ (3 * m * L) = (b ^ (3 * m)) ^ L := by rw [← pow_mul]
      _ = (a ^ (2 * m)) ^ L := by rw [e2]
      _ = a ^ (2 * m * L) := by rw [← pow_mul]
  have hD : a ^ (2 * m * L) = b ^ (2 * m * S) := by
    calc a ^ (2 * m * L) = (a ^ L) ^ (2 * m) := by rw [← pow_mul]; congr 1; ring
      _ = (b ^ S) ^ (2 * m) := by rw [e1]
      _ = b ^ (2 * m * S) := by rw [← pow_mul]; congr 1; ring
  rw [div_pow, div_pow, div_eq_div_iff_mul_eq_mul, hA, hB, hC, hD]

/-- **Group form**: `orderOf (a / b) ∣ m (3 L - 2 S)`. -/
theorem orderOf_div_dvd {G : Type*} [CommGroup G] (a b : G) (m L S : ℕ)
    (e1 : a ^ L = b ^ S) (e2 : a ^ (2 * m) = b ^ (3 * m)) :
    (orderOf (a / b) : ℤ) ∣ (m : ℤ) * (3 * L - 2 * S) := by
  have h := pow_eq_of_relations a b m L S e1 e2
  rw [orderOf_dvd_iff_zpow_eq_one]
  have e : (m : ℤ) * (3 * L - 2 * S) = ((3 * m * L : ℕ) : ℤ) - ((2 * m * S : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e, zpow_sub, zpow_natCast, zpow_natCast, h, mul_inv_cancel]

theorem coprime_two {q : ℕ} (hq : Nat.Coprime q 6) : Nat.Coprime 2 q :=
  (Nat.Coprime.coprime_dvd_right (by norm_num) hq).symm

theorem coprime_three {q : ℕ} (hq : Nat.Coprime q 6) : Nat.Coprime 3 q :=
  (Nat.Coprime.coprime_dvd_right (by norm_num) hq).symm

/-- The unit `2` of `ZMod q`. -/
def two (q : ℕ) (hq : Nat.Coprime q 6) : (ZMod q)ˣ := ZMod.unitOfCoprime 2 (coprime_two hq)

/-- The unit `3` of `ZMod q`. -/
def three (q : ℕ) (hq : Nat.Coprime q 6) : (ZMod q)ˣ := ZMod.unitOfCoprime 3 (coprime_three hq)

/-- **Lattice lemma, order form**: if `q ∣ 9 ^ m - 8 ^ m` and `q ∣ 3 ^ L - 2 ^ S`, then the
order of `3 · 2⁻¹` modulo `q` divides `m (3 L - 2 S)`. -/
theorem orderOf_three_div_two_dvd (q m L S : ℕ) (hq : Nat.Coprime q 6)
    (h98 : (q : ℤ) ∣ 9 ^ m - 8 ^ m) (h32 : (q : ℤ) ∣ 3 ^ L - 2 ^ S) :
    (orderOf (three q hq / two q hq) : ℤ) ∣ (m : ℤ) * (3 * L - 2 * S) := by
  have hz : (2 : ZMod q) ^ S = (3 : ZMod q) ^ L := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((2 : ℤ) ^ S) ((3 : ℤ) ^ L) q).mpr h32
    push_cast at this
    exact this
  have hz2 : (8 : ZMod q) ^ m = (9 : ZMod q) ^ m := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((8 : ℤ) ^ m) ((9 : ℤ) ^ m) q).mpr h98
    push_cast at this
    exact this
  have e1 : three q hq ^ L = two q hq ^ S := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, three, two,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    push_cast
    exact hz.symm
  have e2 : three q hq ^ (2 * m) = two q hq ^ (3 * m) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, three, two,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    push_cast
    rw [pow_mul, pow_mul, show ((3 : ZMod q)) ^ 2 = 9 by norm_num,
      show ((2 : ZMod q)) ^ 3 = 8 by norm_num]
    exact hz2.symm
  exact orderOf_div_dvd _ _ m L S e1 e2

/-- **Running ahead forces a long cycle**: if moreover `2 S < 3 L` and `m > 0`, then
`ord_q (3/2) ≤ m (3 L - 2 S)`. -/
theorem orderOf_three_div_two_le (q m L S : ℕ) (hq : Nat.Coprime q 6)
    (h98 : (q : ℤ) ∣ 9 ^ m - 8 ^ m) (h32 : (q : ℤ) ∣ 3 ^ L - 2 ^ S)
    (hm : 0 < m) (hahead : 2 * S < 3 * L) :
    orderOf (three q hq / two q hq) ≤ m * (3 * L - 2 * S) := by
  have hd := orderOf_three_div_two_dvd q m L S hq h98 h32
  have hlt : (2 * S : ℤ) < 3 * L := by exact_mod_cast hahead
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hpos : (0 : ℤ) < (m : ℤ) * (3 * L - 2 * S) := mul_pos hmz (by linarith)
  have hle := Int.le_of_dvd hpos hd
  have e : ((m * (3 * L - 2 * S) : ℕ) : ℤ) = (m : ℤ) * (3 * L - 2 * S) := by
    push_cast [Nat.cast_sub hahead.le]
    ring
  exact_mod_cast hle.trans_eq e.symm

#print axioms orderOf_div_dvd
#print axioms orderOf_three_div_two_dvd
#print axioms orderOf_three_div_two_le

end CollatzConjecture.CyclePaceLattice
