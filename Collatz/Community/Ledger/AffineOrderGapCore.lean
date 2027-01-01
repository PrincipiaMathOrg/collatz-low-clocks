import Collatz.Community.Ledger.AffineOrderPacketCore

namespace AffineOrderGapCore

/-- Third staged slice, 708-limb order rigidity
(lean-6d0e3838cf3b): gap arithmetic. 1400 order tests
exceed 708 limbs by 692; 3903-step power gap exceeds
limb count by 3195 and twice the 3815-bit width is
7630; a signed split of 708 has one side at most 354.
Specialization, order tests and signed table unproved;
neither open step discharged, Collatz not proved. -/
theorem count_gaps : 1400 - 708 = 692 ∧ 3903 - 708 = 3195 ∧
    2 * 3815 = 7630 := by norm_num

theorem split_half {a b : Nat} (h : a + b = 708) :
    a ≤ 354 ∨ b ≤ 354 := by omega

theorem package {a b : Nat} (h : a + b = 708) :
    1400 - 708 = 692 ∧ (a ≤ 354 ∨ b ≤ 354) ∧ 3815 < 3903 :=
  ⟨count_gaps.1, split_half h,
   AffineOrderPacketCore.gap_vs_width.1⟩

end AffineOrderGapCore
