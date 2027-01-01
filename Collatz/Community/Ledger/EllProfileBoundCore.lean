import Collatz.Community.Ledger.EllProfileSymmetryCore

namespace EllProfileBound

/-- Fourth staged slice, ell-profile model: profile count at most
the full power `2^(E+R-4)`, Psi ratio exactly `3/2`, hit constant
`2080 = 32*65`. Bijection Tau=X, Phi/Psi definitions, hit
equivalence, donor-tail identification unproved; critic steer:
model gives Q at no single caller. -/
theorem count_le_pow (E R : ℕ) :
    Nat.choose (E + R - 4) (E - 2) ≤ (E + R - 4) ^ (E - 2) :=
  Nat.choose_le_pow _ _

theorem psi_ratio (v : ℕ) :
    (2080 : ℚ) * (3 / 2) ^ (v + 1)
      = (3 / 2) * (2080 * (3 / 2) ^ v) := by
  rw [pow_succ]; ring

theorem hit_factor : 2080 = 32 * 65 ∧ 2080 % 32 = 0 := by norm_num

theorem package {E R v : ℕ} :
    Nat.choose (E + R - 4) (E - 2) ≤ (E + R - 4) ^ (E - 2) ∧
    (2080 : ℚ) * (3 / 2) ^ v < 2080 * (3 / 2) ^ (v + 1) :=
  ⟨count_le_pow E R, EllProfileSymmetry.psi_strict_mono v⟩

end EllProfileBound
