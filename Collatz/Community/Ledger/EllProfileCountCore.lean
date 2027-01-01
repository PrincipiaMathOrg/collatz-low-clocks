import Collatz.Community.Ledger.EllProfilePsiCore
import Collatz.Community.Ledger.EntropyCapWordCountCore

namespace EllProfileCount

/-- Second staged slice for the ell-profile model and Psi hit
criterion. Exact abstract counting only: the profile count
`C(E+R-4, E-2)` is at most `2^(E+R-4)`; the hit constant satisfies
`2080 = 16 * 130`, `2080 % 9 = 1`, and `2048 < 2080 < 2187`
(i.e. strictly between `2^11` and `3^7`); the modulus scale base
satisfies `3^16 = 43046721`; and the Psi rational form
`2080 * 3^v / 2^v` equals `2080 * (3/2)^v` with the cross-multiplied
identity `2^v * (2080 * (3/2)^v) = 2080 * 3^v`. The bijection with
Tau=X primitive sets, the definitions of Phi/Psi, the hit
equivalence in ZMod, and the donor-tail identification remain
unproved; per the critic steer this model statement gives Q at no
single caller. -/
theorem count_le_two_pow (E R : ℕ) :
    Nat.choose (E + R - 4) (E - 2) ≤ 2 ^ (E + R - 4) :=
  EntropyCapWordCount.choose_le_two_pow _ _

theorem hit_constant_bounds :
    2080 = 16 * 130 ∧ 2080 % 9 = 1 ∧
    2 ^ 11 < 2080 ∧ 2080 < 3 ^ 7 := by
  norm_num

theorem modulus_base : 3 ^ 16 = 43046721 := by norm_num

theorem psi_form (v : ℕ) :
    (2080 : ℚ) * 3 ^ v / 2 ^ v = 2080 * (3 / 2) ^ v := by
  rw [div_pow]; ring

theorem psi_cross (v : ℕ) :
    (2 : ℚ) ^ v * (2080 * (3 / 2) ^ v) = 2080 * 3 ^ v := by
  rw [← psi_form v]
  field_simp

theorem package (E R v : ℕ) :
    Nat.choose (E + R - 4) (E - 2) ≤ 2 ^ (E + R - 4) ∧
    (2 : ℚ) ^ v * (2080 * (3 / 2) ^ v) = 2080 * 3 ^ v :=
  ⟨count_le_two_pow E R, psi_cross v⟩

end EllProfileCount
