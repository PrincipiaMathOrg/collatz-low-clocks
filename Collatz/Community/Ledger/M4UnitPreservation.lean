import Mathlib

/-! [lean-i] lean-8241de7ad763. M4 DFS child forms preserve being a unit mod 3
(V % 3 ≠ 0), formalizing thinking-k bridge n-7b58b19551
abstractly: a child obtained by stripping the full power of 3
from a numerator (numerator = 3^q * u with 3 ∤ u) and multiplying
by 2^q (and optionally by 2) is not divisible by 3; the affine
children 16V-10 (V % 3 = 2) and 4V-2 (V % 3 = 1) are not divisible
by 3. Named consumer: potlookup unitIdx invariant in k22/k21
shard citation toward alpha_f stratum and noDivergentOrbit.
Code correspondence and Below remain paper/unproved. -/

namespace M4UnitPreservation

/-- 3 does not divide a product of two non-multiples of 3. -/
theorem not_dvd_three_mul {a b : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) :
    ¬ 3 ∣ a * b := by
  intro h
  have hp : Nat.Prime 3 := by norm_num
  rcases (hp.dvd_mul).mp h with h1 | h1
  · exact ha h1
  · exact hb h1

/-- 3 never divides a power of 2. -/
theorem not_dvd_three_pow_two (q : ℕ) : ¬ 3 ∣ 2 ^ q := by
  intro h
  have hp : Nat.Prime 3 := by norm_num
  have h2 : 3 ∣ 2 := hp.dvd_of_dvd_pow h
  norm_num at h2

/-- Stripped child: if a = 3^q * u with 3 ∤ u (q the full
3-adic valuation, u the unit part), then u * 2^q is a unit mod 3.
This covers (2V-1)*2^q/3^q, (8V-7)*2^q3/3^q3 and the inner form
of 2*(8V-5)*2^q/3^q in the M4 child list. -/
theorem stripped_child_unit {a u q : ℕ} (_ha : a = 3 ^ q * u)
    (hu : ¬ 3 ∣ u) : ¬ 3 ∣ u * 2 ^ q :=
  not_dvd_three_mul hu (not_dvd_three_pow_two q)

/-- Doubled stripped child 2 * (u * 2^q) is a unit mod 3.
Covers twice (2V-1)*2^q/3^q and 2*(8V-5)*2^q/3^q. -/
theorem doubled_stripped_child_unit {a u q : ℕ}
    (_ha : a = 3 ^ q * u) (hu : ¬ 3 ∣ u) :
    ¬ 3 ∣ 2 * (u * 2 ^ q) :=
  not_dvd_three_mul (by norm_num) (stripped_child_unit _ha hu)

/-- Affine child for V % 3 = 2: 16V - 10 is a unit mod 3
(16V - 10 ≡ V - 1 ≡ 1 mod 3). -/
theorem affine_child_unit_of_mod_two {V : ℕ} (hV : V % 3 = 2) :
    ¬ 3 ∣ 16 * V - 10 := by
  obtain ⟨k, hk⟩ : ∃ k, V = 3 * k + 2 :=
    ⟨V / 3, by omega⟩
  rw [hk]
  intro h
  obtain ⟨m, hm⟩ := h
  omega

/-- Affine child for V % 3 = 1: 4V - 2 is a unit mod 3
(4V - 2 ≡ V - 2 ≡ 2 mod 3). -/
theorem affine_child_unit_of_mod_one {V : ℕ} (hV : V % 3 = 1) :
    ¬ 3 ∣ 4 * V - 2 := by
  obtain ⟨k, hk⟩ : ∃ k, V = 3 * k + 1 :=
    ⟨V / 3, by omega⟩
  rw [hk]
  intro h
  obtain ⟨m, hm⟩ := h
  omega

/-- Unit mod 3 in remainder form: ¬ 3 ∣ x iff x % 3 ≠ 0. -/
theorem unit_iff_mod_ne_zero {x : ℕ} :
    (¬ 3 ∣ x) ↔ x % 3 ≠ 0 := by
  rw [Nat.dvd_iff_mod_eq_zero]

end M4UnitPreservation
