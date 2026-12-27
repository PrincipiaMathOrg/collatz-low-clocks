import Collatz.Community.Ledger.GuardRayCore

namespace GuardRayPeriod

/-- Second staged slice for the sparse S guard ray
`17 + 243k = 2^e`. Exact arithmetic only: the exponent residue
condition `2^e ≡ 17 [MOD 243]` is periodic with period `162`
(since `2^162 % 243 = 1`), so `e = 33` and `e = 195` both satisfy
it; any instance with `k ≥ 1` has `k` odd and `e ≥ 9`; and the
stated rate `3.82` is the exact rational `191/50`, strictly
between `381/100` and `383/100`. Membership `B ∈ S`, cash time
`ret/L -> 3.82`, `H = ret`, and any Q(B) buyer chain remain
unproved; per the critic steer there is no written chain to Q(B)
at an actual buyer. -/
theorem pow162_mod : 2 ^ 162 % 243 = 1 := by norm_num

theorem period162 (e : ℕ) : 2 ^ (e + 162) % 243 = 2 ^ e % 243 := by
  rw [pow_add, Nat.mul_mod, pow162_mod, Nat.mul_one, Nat.mod_mod]

theorem instances_mod :
    2 ^ 33 % 243 = 17 ∧ 2 ^ 195 % 243 = 17 := by
  constructor
  · norm_num
  · have h : (195 : ℕ) = 33 + 162 := by norm_num
    rw [h, period162]; norm_num

theorem k_odd {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) (hk : 1 ≤ k) :
    k % 2 = 1 := by
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp at h; omega
    · exact he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ] at h
  omega

theorem e_ge_nine {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) (hk : 1 ≤ k) :
    9 ≤ e := by
  by_contra hcon
  interval_cases e <;> omega

theorem rate_exact :
    (382 : ℚ) / 100 = 191 / 50 ∧
    (381 : ℚ) / 100 < 382 / 100 ∧
    (382 : ℚ) / 100 < 383 / 100 := by
  norm_num

theorem package {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) (hk : 1 ≤ k) :
    k % 2 = 1 ∧ 9 ≤ e ∧ 2 ^ (e + 162) % 243 = 17 :=
  ⟨k_odd h hk, e_ge_nine h hk, by rw [period162]; exact GuardRay.mod_condition h⟩

end GuardRayPeriod
