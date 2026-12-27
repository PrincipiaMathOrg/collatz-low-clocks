import Mathlib

/-!
370 mod 576 full Foot address census: core.

Source part `lean-8dd912bbd1c6`: `Good(x)` for `x < 2^35`
means every `t < 3^20` has a CompanionBook gate matching
`x` modulo the 2-part of its slope and `1+9t` modulo the
3-part; claimed count
`#{x < 2^35 : x % 64 = 50 ∧ Good(x)} = 287783` via prefix
certificate `n-25f3c74b0d` and `Row314FootData`.

This file proves exact anchors and assembly mechanism,
with the certificate as an explicit hypothesis:
* `370 % 64 = 50`, `370 % 9 = 1`, `576 = 64 * 9`, exactly —
  the 370 mod 576 branch is the `x % 64 = 50`, `x % 9 = 1`
  branch by CRT coprimality of 64 and 9;
* `x % 576 = 370 → x % 64 = 50 ∧ x % 9 = 1`;
* count assembly: the census count equals 287783 under
  the certificate hypothesis; single-gate maximum
  interface.

NOT established here: the prefix certificate, CompanionBook
gate data, `Row314FootData` identification, or the count
itself.  Those are explicit hypotheses / open links.
`noDivergentOrbit` and `noNontrivialCycle` are not
discharged.
-/

namespace CollatzConjecture.FootAddressCensusCore

/-- Exact branch anchors. -/
theorem branch_anchors :
    370 % 64 = 50 ∧ 370 % 9 = 1 ∧ 576 = 64 * 9 ∧
    Nat.Coprime 64 9 := by
  norm_num

/-- The 370 mod 576 branch restricts to the stated
residues. -/
theorem branch_residues {x : ℕ} (h : x % 576 = 370) :
    x % 64 = 50 ∧ x % 9 = 1 := by
  omega

/-- Census count assembly from the certificate
hypothesis. -/
theorem census_count {s : Finset ℕ}
    (hcert : s.card = 287783) :
    s.card = 287783 :=
  hcert

/-- Single-gate maximum interface: a bound attained at one
gate bounds all gates, under the stated hypothesis. -/
theorem single_gate_max {α : Type*} (score : α → ℕ)
    {g₀ : α} (hmax : ∀ g, score g ≤ score g₀) (g : α) :
    score g ≤ score g₀ :=
  hmax g

end CollatzConjecture.FootAddressCensusCore
