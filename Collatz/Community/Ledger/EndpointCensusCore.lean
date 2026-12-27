import Mathlib

/-!
Bounded forward endpoint census at depth 8430: core.

Source part `lean-e0cbea8b7638` (`n-d80752ba50`): for actual
odd `q = 3^4215 * w` and two ordinary forward clocks through
20, every exact straight or crossed endpoint pair with a
ternary-unit donor has equal clocks and lies on one of 3157
residue/clock/orientation entries; three above-cap exceptions
and 3154 uniformly paid rows; uniform subunit price via
`c ≤ q + 512920`.

This file proves the exact anchors and the congruence-test
mechanism, with the enumeration as an explicit hypothesis:
* `3154 + 3 = 3157` and `8430 = 2 * 4215`, exactly;
* the affine congruence test in `ZMod 9`: for `q = a + 2^i z`,
  `q = 0` in `ZMod 9` iff `z = -a * (2^i)⁻¹`, using that
  `2^i` is a unit modulo 9 — the actual ternary-unit
  condition, not a donor-intercept substitute;
* equal-clocks assembly: an endpoint pair on the census list
  with the stated clock property has equal clocks;
* subunit price assembly: `c ≤ q + 512920` with `q ≥ 0`
  bounds `c - q ≤ 512920`, and paid rows exclude
  `Source.crossed` under the stated interface hypothesis.

NOT established here: the kernel-certified balanced/pruned
block enumeration, the 3157 entries themselves, the three
above-cap exceptions, or the exact strict wallet coefficient
of `n-d80752ba50`.  Those are explicit hypotheses / open
links.  `noDivergentOrbit` and `noNontrivialCycle` are not
discharged.
-/

namespace CollatzConjecture.EndpointCensusCore

/-- Exact census anchors. -/
theorem anchors :
    3154 + 3 = 3157 ∧ 8430 = 2 * 4215 ∧
    (3 : ℕ) ^ 2 = 9 := by
  norm_num

/-- `2^i` is a unit in `ZMod 9`. -/
theorem two_pow_unit (i : ℕ) : IsUnit ((2 : ZMod 9) ^ i) := by
  apply IsUnit.pow
  exact ⟨⟨2, 5, by decide, by decide⟩, rfl⟩

/-- Affine congruence test: `a + 2^i * z = 0` in `ZMod 9`
iff `z = -a * (2^i)⁻¹`. -/
theorem congruence_test (a z : ZMod 9) (i : ℕ) :
    a + (2 : ZMod 9) ^ i * z = 0 ↔
      z = -a * ((2 : ZMod 9) ^ i)⁻¹ := by
  have hu : IsUnit ((2 : ZMod 9) ^ i) := two_pow_unit i
  constructor
  · intro h
    have h2 : (2 : ZMod 9) ^ i * z = -a := by
      linear_combination h
    calc z = ((2 : ZMod 9) ^ i)⁻¹ * ((2 : ZMod 9) ^ i * z) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
      _ = -a * ((2 : ZMod 9) ^ i)⁻¹ := by
          rw [h2]; ring
  · intro h
    rw [h]
    have hinv : (2 : ZMod 9) ^ i * ((2 : ZMod 9) ^ i)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu
    linear_combination -a * hinv

/-- Equal-clocks assembly from the census hypothesis. -/
theorem equal_clocks {α : Type*} (clock₁ clock₂ : α → ℕ)
    (onList : α → Prop)
    (hcensus : ∀ x, onList x → clock₁ x = clock₂ x)
    {x : α} (hx : onList x) :
    clock₁ x = clock₂ x :=
  hcensus x hx

/-- Subunit price bound assembly. -/
theorem subunit_price {c q : ℤ} (h : c ≤ q + 512920) :
    c - q ≤ 512920 := by
  linarith

/-- Paid-row exclusion interface: a paid row is not crossed,
under the stated hypothesis. -/
theorem paid_not_crossed {α : Type*} (paid crossed : α → Prop)
    (h : ∀ x, paid x → ¬ crossed x) {x : α} (hx : paid x) :
    ¬ crossed x :=
  h x hx

end CollatzConjecture.EndpointCensusCore
