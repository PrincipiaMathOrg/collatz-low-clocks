import Collatz.Community.Ledger.SliceForestAnchor4Core

namespace SliceForestWindowCore

/-- Next staged slice, Slice forest (lean-c89a5f345182):
window arithmetic. 19683 = 3^9 helpers; depth reduction
90 to 65 saves 25; helper split bounds each side.
Certificate, enumeration, incidence and identification
exports unproved; neither open step discharged,
Collatz not proved. -/
theorem helpers : 19683 = 3 ^ 9 := by norm_num

theorem depth_saving : 65 < 90 ∧ 90 - 65 = 25 := by norm_num

theorem helper_split {a b : Nat} (h : a + b = 19683) :
    a ≤ 19683 ∧ b ≤ 19683 := by omega

theorem package {a b : Nat} (h : a + b = 19683) :
    19683 = 3 ^ 9 ∧ 65 < 90 ∧ a ≤ 19683 :=
  ⟨helpers, depth_saving.1, (helper_split h).1⟩

end SliceForestWindowCore
