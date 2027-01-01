import Mathlib

namespace CollatzConjecture.Ac17PeriodDensity

/-- Shifting `k` by `2^(j+3)` shifts the input `1 + 18k` by `144 * 2^j`. -/
theorem shift_input (k j : ℕ) :
    1 + 18 * (k + 2 ^ (j + 3)) = (1 + 18 * k) + 144 * 2 ^ j := by
  rw [pow_add]
  ring

/-- Under the same parity pattern, an affine iterate
`f x = (3^o * x + c) / 2^j` therefore shifts by exactly `3^o * 144`.
The affine form is an explicit hypothesis; no Q(B) claim is made. -/
theorem affine_shift (k j o : ℕ) (c : ℚ)
    (f : ℚ → ℚ) (hf : ∀ x : ℚ, f x = (3 ^ o * x + c) / 2 ^ j) :
    f (1 + 18 * (k + 2 ^ (j + 3))) - f (1 + 18 * k) = 3 ^ o * 144 := by
  rw [hf, hf]
  have h2 : (2 : ℚ) ^ j ≠ 0 := by positivity
  field_simp
  rw [pow_add]
  ring

/-- `v₂(2 + 18k) ≥ m` (as divisibility) iff `1 + 9k` is divisible by
`2^(m-1)`, for `m ≥ 1`. -/
theorem v2_dvd_iff (k m : ℕ) (hm : 1 ≤ m) :
    2 ^ m ∣ 2 + 18 * k ↔ 2 ^ (m - 1) ∣ 1 + 9 * k := by
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h
    have : 2 + 18 * k = 2 * (1 + 9 * k) := by ring
    rw [this, pow_succ] at ht
    have ht' : 2 * (1 + 9 * k) = 2 * (2 ^ m * t) := by linarith [ht]
    exact ⟨t, Nat.mul_left_cancel (by norm_num) ht'⟩
  · intro h
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    rw [pow_succ]
    have : 2 + 18 * k = 2 * (1 + 9 * k) := by ring
    rw [this, ht]
    ring

/-- The class in `v2_dvd_iff` is a single residue class modulo `2^(m-1)`:
any two solutions are congruent modulo `2^(m-1)`, since `9` is coprime
to every power of two. Hence its cylinder density is `1 / 2^(m-1)`. -/
theorem unique_class (a b m : ℕ) (hm : 1 ≤ m)
    (ha : 2 ^ m ∣ 2 + 18 * a) (hb : 2 ^ m ∣ 2 + 18 * b) :
    a ≡ b [MOD 2 ^ (m - 1)] := by
  rw [v2_dvd_iff a m hm] at ha
  rw [v2_dvd_iff b m hm] at hb
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  -- 9 * (a - b) is divisible by 2^(m-1) in ℤ, and gcd(9, 2^(m-1)) = 1.
  have hdvd : (2 ^ (m - 1) : ℤ) ∣ 9 * ((a : ℤ) - b) := by
    refine ⟨(s : ℤ) - t, ?_⟩
    have hs' : (1 : ℤ) + 9 * a = 2 ^ (m - 1) * s := by exact_mod_cast hs
    have ht' : (1 : ℤ) + 9 * b = 2 ^ (m - 1) * t := by exact_mod_cast ht
    linarith [hs', ht']
  have hcop : IsCoprime (9 : ℤ) (2 ^ (m - 1) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact Nat.Coprime.pow_right _ (by decide)
  have hdvd' : (2 ^ (m - 1) : ℤ) ∣ (a : ℤ) - b :=
    hcop.symm.dvd_of_dvd_mul_left hdvd
  obtain ⟨u, hu⟩ := hdvd'
  refine Nat.modEq_of_dvd ⟨-u, ?_⟩
  push_cast
  linarith [hu]

end CollatzConjecture.Ac17PeriodDensity
