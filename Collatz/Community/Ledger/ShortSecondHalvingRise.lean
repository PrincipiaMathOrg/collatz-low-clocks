import Mathlib

namespace ShortSecondHalvingRise

/-- Rise bound along `O^k I^i` on the `y = x + 1` scale (n-b34d344e48).
Start from `y₀ = 2^k a` (so `k` odd steps `y ↦ 3y/2` are legal), reach `3^k a`, then apply `i`
legal odd inverses `y ↦ 2y/3` (legal for all `i` iff `3^i ∣ 3^k a`). With `c = v₃(a) = v₃(y₀)`:
`i ≤ k + c`, and the endpoint `Q₁ = 2^i (3^k a / 3^i)` satisfies `3^c Q₁ ≥ 2^c y₀`,
i.e. `Q + 1 ≥ (2/3)^c (W + 1)`. -/
theorem rise_bound (k i a : ℕ) (ha : a ≠ 0) (hleg : 3 ^ i ∣ 3 ^ k * a) :
    i ≤ k + multiplicity 3 a ∧
      2 ^ multiplicity 3 a * (2 ^ k * a) ≤ 3 ^ multiplicity 3 a * (2 ^ i * (3 ^ k * a / 3 ^ i)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set c := multiplicity 3 a with hc
  have hval : multiplicity 3 (3 ^ k * a) = k + c := by
    rw [Nat.multiplicity_mul (by positivity) ha, Nat.multiplicity_prime_pow]
  have hi : i ≤ k + c := by
    rw [← hval]
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) (by positivity)).mp hleg
  refine ⟨hi, ?_⟩
  obtain ⟨q, hq⟩ := hleg
  have hq' : 3 ^ k * a / 3 ^ i = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by positivity)
  rw [hq']
  have key : 3 ^ i * (2 ^ c * (2 ^ k * a)) ≤ 3 ^ i * (3 ^ c * (2 ^ i * q)) := by
    have e : 3 ^ i * (3 ^ c * (2 ^ i * q)) = 2 ^ i * 3 ^ c * (3 ^ k * a) := by
      rw [hq]; ring
    rw [e]
    have hpow : 3 ^ i * 2 ^ (c + k) ≤ 2 ^ i * 3 ^ (c + k) := by
      obtain ⟨d, hd⟩ : ∃ d, c + k = i + d := ⟨c + k - i, by omega⟩
      rw [hd, pow_add, pow_add]
      have : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
      calc 3 ^ i * (2 ^ i * 2 ^ d) = 2 ^ i * 3 ^ i * 2 ^ d := by ring
        _ ≤ 2 ^ i * 3 ^ i * 3 ^ d := Nat.mul_le_mul_left _ this
        _ = 2 ^ i * (3 ^ i * 3 ^ d) := by ring
    calc 3 ^ i * (2 ^ c * (2 ^ k * a)) = (3 ^ i * 2 ^ (c + k)) * a := by ring
      _ ≤ (2 ^ i * 3 ^ (c + k)) * a := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ i * 3 ^ c * (3 ^ k * a) := by ring
  exact Nat.le_of_mul_le_mul_left key (by positivity)

end ShortSecondHalvingRise

#print axioms ShortSecondHalvingRise.rise_bound
