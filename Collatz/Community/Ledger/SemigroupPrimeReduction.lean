import Mathlib
import Collatz.Community.Ledger.WildMultipliers

/-! # The Applegate–Lagarias characterization of the 3x + 1 semigroup, reduced to primes

`S` is the 3x + 1 semigroup of `ThreeXPlusOneSemigroup`, `ThreeFree q` says `q = a / b` with
positive integers `a`, `b` and `3 ∤ b`. Applegate and Lagarias (The 3x + 1 semigroup, J. Number
Theory 117 (2006), Theorem 1.1) proved `S = {q | ThreeFree q}`. This file records how that
statement splits into the *weak 3x + 1 conjecture* (`S` contains every positive integer) and
the *wild numbers conjecture* (`1 / m ∈ S` for every positive `m` with `3 ∤ m`), and how each
of them reduces to primes:

* `mem_iff_threeFree_iff`: `S = {q | ThreeFree q}` holds iff both conjectures hold;
* `mem_of_prime_mem`: if every prime `p ≥ 2^60 - 1` lies in `S`, then every positive integer
  does (the smaller ones are covered by `mem_of_lt_two_pow_60`);
* `inv_mem_of_prime_inv_mem`: if `1 / p ∈ S` for every prime `p ≠ 3`, then `1 / m ∈ S` for
  every positive `m` with `3 ∤ m`; `inv_mem_of_odd_prime_inv_mem`: the prime `2` may be dropped.

None of this bears on the open steps of the 3x + 1 conjecture: membership in `S` allows
products that are not trajectories. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

/-- `a / b ∈ S` for positive integers `a`, `b` with `3 ∤ b`, given both conjectures. -/
theorem mem_of_weak_of_wild (hweak : ∀ n : ℕ, 0 < n → (n : ℚ) ∈ S)
    (hwild : ∀ m : ℕ, 0 < m → ¬ 3 ∣ m → ((m : ℚ))⁻¹ ∈ S) {q : ℚ} (hq : ThreeFree q) :
    q ∈ S := by
  obtain ⟨a, b, ha, hb, h3, rfl⟩ := hq
  rw [div_eq_mul_inv]
  exact mul_mem (hweak a ha) (hwild b hb h3)

/-- Theorem 1.1 of Applegate and Lagarias is equivalent to the conjunction of the weak 3x + 1
conjecture and the wild numbers conjecture. -/
theorem mem_iff_threeFree_iff :
    (∀ q : ℚ, q ∈ S ↔ ThreeFree q) ↔
      (∀ n : ℕ, 0 < n → (n : ℚ) ∈ S) ∧ (∀ m : ℕ, 0 < m → ¬ 3 ∣ m → ((m : ℚ))⁻¹ ∈ S) := by
  constructor
  · intro h
    refine ⟨fun n hn => (h n).2 ⟨n, 1, hn, Nat.one_pos, by norm_num, by simp⟩,
      fun m hm h3 => (h _).2 ⟨1, m, Nat.one_pos, hm, h3, by simp⟩⟩
  · rintro ⟨hweak, hwild⟩ q
    exact ⟨threeFree_of_mem, mem_of_weak_of_wild hweak hwild⟩

/-- The weak 3x + 1 conjecture reduces to the primes `p ≥ 2^60 - 1`. -/
theorem mem_of_prime_mem (h : ∀ p : ℕ, p.Prime → 1152921504606846975 ≤ p → (p : ℚ) ∈ S) :
    ∀ n : ℕ, 0 < n → (n : ℚ) ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · exact mem_of_lt_two_pow_60 hn (by omega)
  · obtain ⟨p, hp, c, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hp2 := hp.two_le
    have hlt : c < p * c := by nlinarith
    rw [Nat.cast_mul]
    refine mul_mem ?_ (ih c hlt hc)
    rcases Nat.lt_or_ge p 1152921504606846975 with hpl | hpl
    · exact mem_of_lt_two_pow_60 hp.pos hpl
    · exact h p hp hpl

/-- The wild numbers conjecture reduces to the primes `p ≠ 3`. -/
theorem inv_mem_of_prime_inv_mem (h : ∀ p : ℕ, p.Prime → p ≠ 3 → ((p : ℚ))⁻¹ ∈ S) :
    ∀ m : ℕ, 0 < m → ¬ 3 ∣ m → ((m : ℚ))⁻¹ ∈ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm h3
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · have h1 : m = 1 := by omega
    rw [h1, Nat.cast_one, inv_one]
    exact one_mem S
  · obtain ⟨p, hp, c, rfl⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 (Dvd.intro c rfl)
    have hc3 : ¬ 3 ∣ c := fun hd => h3 (Dvd.dvd.mul_left hd p)
    have hp2 := hp.two_le
    have hlt : c < p * c := by nlinarith
    rw [Nat.cast_mul, mul_inv]
    exact mul_mem (h p hp hp3) (ih c hlt hc hc3)

/-- The wild numbers conjecture reduces to the odd primes `p ≠ 3`, since `1 / 2 ∈ S`. -/
theorem inv_mem_of_odd_prime_inv_mem
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ((p : ℚ))⁻¹ ∈ S) :
    ∀ m : ℕ, 0 < m → ¬ 3 ∣ m → ((m : ℚ))⁻¹ ∈ S := by
  refine inv_mem_of_prime_inv_mem fun p hp hp3 => ?_
  rcases eq_or_ne p 2 with rfl | hp2
  · have e : ((2 : ℕ) : ℚ)⁻¹ = 1 / 2 := by norm_num
    rw [e]
    exact half_mem
  · exact h p hp hp2 hp3

end CollatzConjecture.ThreeXPlusOneSemigroup
