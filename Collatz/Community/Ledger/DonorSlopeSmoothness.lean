import Mathlib

namespace CollatzConjecture.DonorSlopeSmoothness

/-- Slope-smoothness core: a positive integer whose prime divisors
are only `2` and `3` has the form `2^a * 3^b`. Equivalently, any
`k` with a prime divisor other than `2` or `3` is excluded from
the donor contact shape. -/
theorem eq_two_pow_mul_three_pow {k : ℕ} (hk : 0 < k)
    (h : ∀ p : ℕ, p.Prime → p ∣ k → p = 2 ∨ p = 3) :
    ∃ a b : ℕ, k = 2 ^ a * 3 ^ b := by
  revert hk h
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk h
    by_cases hk1 : k = 1
    · exact ⟨0, 0, by simp [hk1]⟩
    by_cases h2 : 2 ∣ k
    · obtain ⟨m, hm⟩ := h2
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hmlt : m < k := by omega
      obtain ⟨a, b, hab⟩ := ih m hmlt hmpos (fun p hp hpm =>
        h p hp (hm ▸ Dvd.dvd.mul_left hpm 2))
      exact ⟨a + 1, b, by rw [hm, hab]; ring⟩
    by_cases h3 : 3 ∣ k
    · obtain ⟨m, hm⟩ := h3
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hmlt : m < k := by omega
      obtain ⟨a, b, hab⟩ := ih m hmlt hmpos (fun p hp hpm =>
        h p hp (hm ▸ Dvd.dvd.mul_left hpm 3))
      exact ⟨a, b + 1, by rw [hm, hab]; ring⟩
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      rcases h p hp hpk with rfl | rfl
      · exact absurd hpk h2
      · exact absurd hpk h3

end CollatzConjecture.DonorSlopeSmoothness
