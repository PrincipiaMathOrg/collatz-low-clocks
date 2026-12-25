import Mathlib

/-! # Entrance progression valuation

For a progression `q = q0 + M z` and a centre `ξ`, write `a = q0 − ξ`, so `q − ξ = a + M z`
(for the rational centre `ξ = −37/243` use `243 q + 37 = 243 q0 + 37 + 243 M z`, which has the
same 2-adic valuation since 243 is odd). With `β = v2(M)`:

* `const_valuation`: if `v2(a) = e < β` then `v2(a + M z) = e` for every `z` (constant, finite sup);
* `unaligned_iff`: when `2^β ∣ M`, no point of the progression is divisible by `2^β` iff `2^β ∤ a`;
* `aligned_exact`: if `2^β ∣ a` and `M = 2^β m` with `m` odd, every valuation `k ≥ β` is attained
  exactly, so the sup is infinite.
Source: n-33cae5ea2d. -/

namespace CollatzConjecture.EntranceProgressionValuation

/-- An odd multiplier reaches every residue mod `2^j`. -/
theorem solve (c m : ℤ) (j : ℕ) (hm : Odd m) : ∃ z, (2 : ℤ) ^ j ∣ c + m * z := by
  obtain ⟨t, ht⟩ := hm
  have h2 : IsCoprime m 2 := ⟨1, -t, by rw [ht]; ring⟩
  obtain ⟨u, v, huv⟩ := (h2.pow_right : IsCoprime m (2 ^ j))
  exact ⟨-c * u, ⟨c * v, by linear_combination (-c) * huv⟩⟩

/-- Unaligned centre: the valuation is constant `e` along the progression. -/
theorem const_valuation (a M : ℤ) (e : ℕ) (r s : ℤ) (ha : a = 2 ^ e * r) (hr : Odd r)
    (hM : M = 2 ^ (e + 1) * s) (z : ℤ) :
    a + M * z = 2 ^ e * (r + 2 * (s * z)) ∧ Odd (r + 2 * (s * z)) :=
  ⟨by rw [ha, hM, pow_succ]; ring, hr.add_even (even_two_mul _)⟩

/-- With `2^β ∣ M`, the progression avoids `2^β ℤ` iff its offset does. -/
theorem unaligned_iff (a M : ℤ) (β : ℕ) (hM : (2 : ℤ) ^ β ∣ M) :
    (∀ z : ℤ, ¬ (2 : ℤ) ^ β ∣ a + M * z) ↔ ¬ (2 : ℤ) ^ β ∣ a := by
  constructor
  · intro h ha
    exact h 0 (by simpa using ha)
  · intro ha z hz
    exact ha ((dvd_add_left (dvd_mul_of_dvd_left hM z)).mp hz)

/-- Aligned centre: every valuation `k ≥ β` is attained exactly. -/
theorem aligned_exact (a M : ℤ) (β k : ℕ) (a' m : ℤ) (ha : a = 2 ^ β * a')
    (hM : M = 2 ^ β * m) (hm : Odd m) (hk : β ≤ k) :
    ∃ z w : ℤ, a + M * z = 2 ^ k * (2 * w + 1) := by
  obtain ⟨z, w, hw⟩ := solve (a' - 2 ^ (k - β)) m (k + 1 - β) hm
  refine ⟨z, w, ?_⟩
  have e1 : (2 : ℤ) ^ k = 2 ^ β * 2 ^ (k - β) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have e2 : (2 : ℤ) ^ (k + 1 - β) = 2 ^ (k - β) * 2 := by
    rw [show k + 1 - β = (k - β) + 1 by omega, pow_succ]
  rw [e2] at hw
  rw [ha, hM, e1]
  linear_combination 2 ^ β * hw

#print axioms aligned_exact
#print axioms const_valuation

end CollatzConjecture.EntranceProgressionValuation
