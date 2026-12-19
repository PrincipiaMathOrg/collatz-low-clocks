import Mathlib

namespace CollatzConjecture.Depth12Memberships

/-- Conditional core: depth-12 memberships from n-2a6d22d01f.
Gate certificates (65536 / 28311552 moduli), LowDonors/Shield/
Foot definitions explicit hypotheses; arithmetic assembly only. -/
theorem modulus_b : 2 ^ 20 * 27 = 28311552 := by norm_num

theorem gate_total : 485 + 576 = 1061 := by norm_num

theorem foot_moduli : 3 ^ 6 = 729 ∧ 3 ^ 7 = 2187 ∧
    3 ^ 10 = 59049 ∧ 3 ^ 11 = 177147 := by norm_num

theorem not_shield_of_not_foot {shield foot : Prop}
    (h : shield → foot) (hf : ¬ foot) : ¬ shield :=
  fun hs => hf (h hs)

theorem keep_of_foot {keep foot : Prop}
    (h : foot → keep) (hf : foot) : keep := h hf

end CollatzConjecture.Depth12Memberships
