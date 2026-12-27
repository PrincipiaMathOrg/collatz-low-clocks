import Collatz.Community.Ledger.NestedPhasePaymentCore

namespace NestedPhaseGapCore

/-- Next staged slice, nested phase payments
(lean-dfcd95b4ff99): count arithmetic. 69 nested cases
across seven shells average below ten per shell scaled
(`69 < 10 * 7`); flagship z=112 exceeds 69 by 43;
eight-bit case has 256 values; a split of 69 has one
side at most 34. Book/receiver instantiation, physical
proof, tariff and diffusive comparison unproved; neither
open step discharged, Collatz not proved. -/
theorem counts : 69 < 10 * 7 ∧ 112 - 69 = 43 ∧
    2 ^ 8 = 256 := by norm_num

theorem split_half {a b : Nat} (h : a + b = 69) :
    a ≤ 34 ∨ b ≤ 34 := by omega

theorem package {a b : Nat} (h : a + b = 69) :
    69 < 10 * 7 ∧ (a ≤ 34 ∨ b ≤ 34) :=
  ⟨counts.1, split_half h⟩

end NestedPhaseGapCore
