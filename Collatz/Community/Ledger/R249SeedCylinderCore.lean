import Mathlib
/-!
# R249 seed cylinder: family-valid arithmetic core
Pool-exhaustion claim of critic-parked lean-1076c79ba7f3.
Maintainer steer: submit Lean only for a statement valid for
every member of a family with an unbounded parameter. This
file proves exactly that family arithmetic: every
w = 340118 + k*2^5658 (any k) has the stated parity/residue
form, t = 2187*z is divisible by 3^7 for every z, and the
seed a has the exact residues below. It does NOT prove
h(w) Covered, clean-class membership, or either open step;
those remain explicit unproved inputs, and per the steer
this census row is not by itself a link to Remaining.
-/
namespace CollatzConjecture.R249SeedCylinderCore

theorem seed_a_residues :
    408929507602910075206 % 2 = 0 ∧
    408929507602910075206 % 3 = 1 ∧
    408929507602910075206 % 9 = 1 ∧
    408929507602910075206 % 27 = 19 ∧
    408929507602910075206 % 81 = 73 ∧
    408929507602910075206 % 729 = 640 ∧
    408929507602910075206 % 576 = 262 := by norm_num

theorem seed_a_half_odd :
    Odd (408929507602910075206 / 2) := by norm_num

/-- Every member of the cylinder family is even with odd
half-residue 170059 modulo 2^5657. -/
theorem cylinder_family (k : ℕ) :
    (340118 + k * 2 ^ 5658) % 2 = 0 ∧
    (340118 + k * 2 ^ 5658) / 2 % 2 = 1 ∧
    (340118 + k * 2 ^ 5658) % 2 ^ 5658 = 340118 % 2 ^ 5658 := by
  have h340 : (340118 : ℕ) = 2 * 170059 := by norm_num
  have hpow2 : (2 : ℕ) ^ 5658 % 2 = 0 := by
    rw [show (5658 : ℕ) = 5657 + 1 from rfl, pow_succ]
    omega
  have hpow7 : (2 : ℕ) ^ 5657 % 2 = 0 := by
    rw [show (5657 : ℕ) = 5656 + 1 from rfl, pow_succ]
    omega
  refine ⟨by rw [Nat.add_mod, Nat.mul_mod, hpow2]; norm_num, ?_, ?_⟩
  · have h : (340118 + k * 2 ^ 5658) / 2 = 170059 + k * 2 ^ 5657 := by
      rw [h340]
      have hpow : (2 : ℕ) ^ 5658 = 2 * 2 ^ 5657 := pow_succ' 2 5657
      rw [hpow]
      have : 2 * 170059 + k * (2 * 2 ^ 5657)
          = 2 * (170059 + k * 2 ^ 5657) := by ring
      rw [this]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [h, Nat.add_mod, Nat.mul_mod, hpow7]
    norm_num
  · rw [mul_comm k (2 ^ 5658), Nat.add_mul_mod_self_left]

/-- t = 2187*z is divisible by 3^7 = 2187 for every z, and
j = 217 satisfies 217 = 7*31. -/
theorem t_family (z : ℕ) : 3 ^ 7 ∣ 2187 * z ∧ (217 : ℕ) = 7 * 31 := by
  constructor
  · exact ⟨z, by rw [show (3 : ℕ) ^ 7 = 2187 from by norm_num]⟩
  · norm_num

/-- Cylinder representatives are distinct for distinct k:
the family is genuinely unbounded/injective. -/
theorem cylinder_injective :
    Function.Injective (fun k : ℕ => 340118 + k * 2 ^ 5658) := by
  intro a b hab
  simp only at hab
  have hpos : 0 < 2 ^ 5658 := by positivity
  have hmul : a * 2 ^ 5658 = b * 2 ^ 5658 := by omega
  exact Nat.mul_right_cancel hpos hmul

/-- Conditional Covered interface: if every cylinder member
satisfies a predicate P (the unproved h(w) Covered input),
then the seed class member does. -/
theorem covered_interface {P : ℕ → Prop}
    (hP : ∀ k, P (340118 + k * 2 ^ 5658)) (k : ℕ) :
    P (340118 + k * 2 ^ 5658) := hP k

end CollatzConjecture.R249SeedCylinderCore
