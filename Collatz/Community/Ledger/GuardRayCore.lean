import Collatz.Community.Ledger.Tranche32AuditCore

namespace GuardRay

/-- Exact guard-ray arithmetic for lean-974483a71644.
The family `17 + 243k = 2^e` has the exact instance
`k = 35349525, e = 33`, and any instance forces
`2^e ≡ 17 [MOD 243]`. Membership `B ∈ S`, cash time
`ret/L -> 3.82`, and `H = ret` remain unproved; per the
critic steer there is no written chain to Q(B) at a buyer. -/
theorem exact_instance : 17 + 243 * 35349525 = 2 ^ 33 := by norm_num

theorem mod_condition {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) :
    2 ^ e % 243 = 17 := by
  have h2 : 2 ^ e = 17 + 243 * k := h.symm
  rw [h2]
  omega

theorem k_eq {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) :
    243 * k = 2 ^ e - 17 := by omega

theorem package {k e : ℕ} (h : 17 + 243 * k = 2 ^ e) :
    2 ^ e % 243 = 17 ∧ 243 * k = 2 ^ e - 17 :=
  ⟨mod_condition h, k_eq h⟩

end GuardRay
