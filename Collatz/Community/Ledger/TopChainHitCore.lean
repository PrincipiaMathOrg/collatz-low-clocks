import Collatz.Community.Ledger.Tranche14AuditCore

namespace TopChainHit

/-- Abstract core for the top-chain decomposition hit congruence:
modulus `3^14 = 4782969`, the `e = 8` and `e = 9` scales
`3^8 = 6561`, `3^9 = 19683` dividing it, congruence classes mod
`3^14` invariant under adding multiples of the modulus, and a
conditional exclusion package: if the top-chain condition at
scales 8 and 9 excludes a residue class, every lift of that
class is excluded. The enumeration certificate, the actual
top-chain condition identification, and any StepOnS buyer
remain unproved; per the critic steer this averaged/model
statement gives Q at no single caller. -/
theorem modulus_fact : 3 ^ 14 = 4782969 := by norm_num

theorem scale_facts : 3 ^ 8 = 6561 ∧ 3 ^ 9 = 19683 := by norm_num

theorem scales_dvd : 3 ^ 8 ∣ 3 ^ 14 ∧ 3 ^ 9 ∣ 3 ^ 14 := by
  constructor <;> exact pow_dvd_pow 3 (by norm_num)

theorem lift_mod (u k : ℕ) :
    (u + k * 4782969) % 4782969 = u % 4782969 := by
  rw [Nat.add_mul_mod_self_right]

theorem hit_congruence (u v : ℕ) (h : u % 4782969 = v % 4782969)
    (k : ℕ) : (u + k * 4782969) % 4782969 = v % 4782969 := by
  rw [lift_mod, h]

theorem exclusion_package
    {Hit : ℕ → Prop} {r : ℕ}
    (h8 : ∀ u : ℕ, u % 4782969 = r → ¬ Hit u)
    (u k : ℕ) (hu : u % 4782969 = r) :
    ¬ Hit (u + k * 4782969) := by
  apply h8
  rw [lift_mod, hu]

theorem package
    {Hit : ℕ → Prop}
    (h : ∀ u : ℕ, u % 4782969 = 0 → ¬ Hit u) :
    (∀ u k : ℕ, u % 4782969 = 0 → ¬ Hit (u + k * 4782969)) ∧
    3 ^ 14 = 4782969 :=
  ⟨fun u k hu => exclusion_package h u k hu, modulus_fact⟩

end TopChainHit
