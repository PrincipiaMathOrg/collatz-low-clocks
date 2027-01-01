import Collatz.Community.Ledger.EllProfileCountCore

namespace EllProfileSymmetry

/-- Third staged slice for the ell-profile model and Psi hit
criterion. Exact abstract counting only: for `2 ≤ E` and `2 ≤ R`
the profile count is symmetric, `C(E+R-4, E-2) = C(E+R-4, R-2)`;
the Psi rational form is strictly increasing in the exponent,
`2080*(3/2)^v < 2080*(3/2)^(v+1)`; the hit constant satisfies
`2080^2 = 4326400` and `2080 % 16 = 0`; and the modulus scale
satisfies `3^16 % 9 = 0` with `43046721 = 9 * 4782969`. The
bijection with Tau=X primitive sets, the definitions of Phi/Psi,
the hit equivalence in ZMod, and the donor-tail identification
remain unproved; per the critic steer this model statement gives
Q at no single caller. -/
theorem count_symm {E R : ℕ} (hE : 2 ≤ E) (hR : 2 ≤ R) :
    Nat.choose (E + R - 4) (E - 2) = Nat.choose (E + R - 4) (R - 2) := by
  have hle : E - 2 ≤ E + R - 4 := by omega
  rw [← Nat.choose_symm hle]
  congr 1
  omega

theorem psi_strict_mono (v : ℕ) :
    (2080 : ℚ) * (3 / 2) ^ v < 2080 * (3 / 2) ^ (v + 1) := by
  rw [pow_succ]
  have h : (0 : ℚ) < 2080 * (3 / 2) ^ v := by positivity
  linarith

theorem hit_constant_more :
    2080 ^ 2 = 4326400 ∧ 2080 % 16 = 0 ∧ 2080 % 5 = 0 := by
  norm_num

theorem modulus_div : 43046721 = 9 * 4782969 ∧ 3 ^ 16 % 9 = 0 := by
  norm_num

theorem package {E R v : ℕ} (hE : 2 ≤ E) (hR : 2 ≤ R) :
    Nat.choose (E + R - 4) (E - 2) = Nat.choose (E + R - 4) (R - 2) ∧
    (2080 : ℚ) * (3 / 2) ^ v < 2080 * (3 / 2) ^ (v + 1) :=
  ⟨count_symm hE hR, psi_strict_mono v⟩

end EllProfileSymmetry
