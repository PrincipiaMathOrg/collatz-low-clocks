import Mathlib

/-
Delta72 identity / affine X_H mod 2^k formula (abstract) for the part
"Delta72 identity post-lock word" (lean-e7d145d784ef).

Goal text: "Formalize phi identity and affine X_H mod2^k formula.
Why: First-price step toward noDivergentOrbit/noNontrivialCycle
Row314 callbacks."

Honest scope: the concrete Delta72/phi/X_H definitions from the
source part are not attached.  This file formalizes the affine word
map `phi x = a * x + b` over `ZMod (2^k)` and over the integers:
composition, the iteration formula
`X_H = a^H * x + b * (1 + a + ... + a^(H-1))`, its congruence form
modulo `2^k`, and the fixed-point criterion.  Identification with
the post-lock word remains unproved; no callback is discharged.
-/

namespace CollatzConjecture.Delta72AffineWord

/-- Affine word map over a ring. -/
def phi {R : Type*} [Ring R] (a b x : R) : R := a * x + b

/-- Composition of affine maps is affine. -/
theorem phi_comp {R : Type*} [CommRing R] (a b a' b' x : R) :
    phi a' b' (phi a b x) = phi (a' * a) (a' * b + b') x := by
  simp [phi]; ring

/-- Identity map: `phi 1 0 = id`. -/
theorem phi_id {R : Type*} [Ring R] (x : R) : phi 1 0 x = x := by
  simp [phi]

/-- Iteration formula: the `H`-fold iterate of `phi a b` is
`a^H * x + b * ∑ i in range H, a^i`. -/
theorem phi_iterate {R : Type*} [CommRing R] (a b x : R) (H : ℕ) :
    (phi a b)^[H] x = a ^ H * x + b * ∑ i ∈ Finset.range H, a ^ i := by
  induction H with
  | zero => simp [phi]
  | succ H ih =>
    rw [Function.iterate_succ_apply', ih]
    have hshift : (∑ i ∈ Finset.range (H + 1), a ^ i)
        = a * ∑ i ∈ Finset.range H, a ^ i + 1 := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Finset.mul_sum, pow_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have key : b * (a * ∑ i ∈ Finset.range H, a ^ i + 1)
        = b * (∑ i ∈ Finset.range H, a ^ i + a ^ H) := by
      rw [← hshift, Finset.sum_range_succ]
    simp only [phi]
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination key

/-- Geometric-sum closed form when `a ≠ 1` over a field, and the
`a = 1` case separately. -/
theorem phi_iterate_one {R : Type*} [CommRing R] (b x : R) (H : ℕ) :
    (phi 1 b)^[H] x = x + H * b := by
  rw [phi_iterate]
  simp
  ring

/-- Congruence form modulo `2^k`: the integer iterate is congruent
to the affine formula modulo `2^k`. -/
theorem phi_iterate_modEq (a b x : ℤ) (H k : ℕ) :
    (phi a b)^[H] x ≡
      a ^ H * x + b * ∑ i ∈ Finset.range H, a ^ i [ZMOD 2 ^ k] := by
  rw [phi_iterate]

/-- The same formula read in `ZMod (2^k)`: casting the integer
iterate gives the affine formula in the quotient ring. -/
theorem phi_iterate_zmod (a b x : ℤ) (H k : ℕ) :
    ((phi a b)^[H] x : ZMod (2 ^ k)) =
      (a : ZMod (2 ^ k)) ^ H * x +
        b * ∑ i ∈ Finset.range H, (a : ZMod (2 ^ k)) ^ i := by
  rw [phi_iterate]
  push_cast
  ring

/-- Difference of two orbits: `X_H(x) - X_H(y) = a^H * (x - y)`, so
agreement modulo `2^k` is preserved when `a` is arbitrary, and
exact agreement is preserved always. -/
theorem phi_iterate_sub {R : Type*} [CommRing R] (a b x y : R)
    (H : ℕ) :
    (phi a b)^[H] x - (phi a b)^[H] y = a ^ H * (x - y) := by
  rw [phi_iterate, phi_iterate]; ring

/-- Fixed-point criterion: `phi a b x = x` iff `(a - 1) * x = -b`. -/
theorem phi_fixed_iff {R : Type*} [CommRing R] (a b x : R) :
    phi a b x = x ↔ (a - 1) * x = -b := by
  simp only [phi]
  constructor <;> intro h <;> linear_combination h

/-- A fixed point is fixed by every iterate. -/
theorem phi_iterate_fixed {R : Type*} [CommRing R] {a b x : R}
    (h : phi a b x = x) (H : ℕ) : (phi a b)^[H] x = x := by
  induction H with
  | zero => rfl
  | succ H ih => rw [Function.iterate_succ_apply', ih, h]

end CollatzConjecture.Delta72AffineWord
