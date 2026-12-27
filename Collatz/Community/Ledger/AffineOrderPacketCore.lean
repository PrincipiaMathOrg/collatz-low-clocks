import Collatz.Community.Ledger.AffineOrderRigidityCore

namespace AffineOrderPacketCore

/-- Second staged slice, 708-limb order rigidity
(lean-6d0e3838cf3b): packet count arithmetic. 708 limbs
with 1400 order tests: tests exceed limbs, average
below two per limb in scaled form `1400 < 2 * 708`;
3903-step power gap exceeds 3815-bit width; signed
table split bounds each side. Specialization, order
tests and signed table unproved; neither open step
discharged, Collatz not proved. -/
theorem tests_vs_limbs : 708 < 1400 ∧ 1400 < 2 * 708 := by norm_num

theorem gap_vs_width : 3815 < 3903 ∧ 3903 - 3815 = 88 := by norm_num

theorem signed_split {a b : Nat} (h : a + b = 708) :
    a ≤ 708 ∧ b ≤ 708 := by omega

theorem package {a b : Nat} (h : a + b = 708) :
    1400 < 2 * 708 ∧ 3815 < 3903 ∧ a ≤ 708 :=
  ⟨tests_vs_limbs.2, gap_vs_width.1, (signed_split h).1⟩

end AffineOrderPacketCore
