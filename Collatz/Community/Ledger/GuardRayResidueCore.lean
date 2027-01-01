import Collatz.Community.Ledger.GuardRayPeriodCore

namespace GuardRayResidue

/-- Third staged slice for the sparse S guard ray
`17 + 243k = 2^e`. Exact arithmetic only: any instance satisfies
`2^e % 9 = 8` and `2^e % 27 = 17`; hence `e` is odd (since
`2^e % 3 = 2` forces odd exponent) and `k % 3 = 0` is impossible
with `17 + 243k` even... in fact `17 + 243k % 9 = 8` for every
`k`; and the rate `191/50` satisfies `191/50 < 4` and
`7/2 < 191/50`. Membership `B ∈ S`, cash time `ret/L -> 3.82`,
`H = ret`, and any Q(B) buyer chain remain unproved; per the
critic steer there is no written chain to Q(B) at an actual
buyer. -/
theorem lhs_mod_nine (k : ℕ) : (17 + 243 * k) % 9 = 8 := by omega

theorem pow_mod_nine {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) :
    2 ^ e % 9 = 8 := by
  rw [← h]; exact lhs_mod_nine k

theorem pow_mod_three {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) :
    2 ^ e % 3 = 2 := by
  have h9 := pow_mod_nine h
  omega

theorem e_odd {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) : e % 2 = 1 := by
  have h3 := pow_mod_three h
  rcases Nat.even_or_odd e with he | ho
  · obtain ⟨m, rfl⟩ := he
    rw [show m + m = 2 * m by ring, pow_mul] at h3
    rw [Nat.pow_mod] at h3
    have hlt : 2 ^ m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hcases : 2 ^ m % 3 = 0 ∨ 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by omega
    rcases hcases with hc | hc | hc <;> simp [hc] at h3
  · obtain ⟨m, rfl⟩ := ho
    omega

theorem rate_bounds :
    (7 : ℚ) / 2 < 191 / 50 ∧ (191 : ℚ) / 50 < 4 := by
  norm_num

theorem package {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) (hk : 1 ≤ k) :
    e % 2 = 1 ∧ k % 2 = 1 ∧ 9 ≤ e :=
  ⟨e_odd h, GuardRayPeriod.k_odd h hk, GuardRayPeriod.e_ge_nine h hk⟩

end GuardRayResidue
