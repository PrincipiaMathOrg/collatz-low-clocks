import Collatz.Community.Ledger.SliceForestWindowCore

namespace SliceForestHelperGapCore

/-- Next staged slice, Slice forest (lean-c89a5f345182):
helper-gap arithmetic. 19683 helpers split into two
classes has one class at most 9841; depth 65 to 90 gap
25 exceeds one third of 65 scaled (`3 * 25 > 65`);
helper count exceeds depth by 19593. Certificate,
enumeration, incidence and identification unproved;
neither open step discharged, Collatz not proved. -/
theorem helper_half {a b : Nat} (h : a + b = 19683) :
    a ≤ 9841 ∨ b ≤ 9841 := by omega

theorem gaps : 3 * 25 > 65 ∧ 19683 - 90 = 19593 ∧
    19683 - 65 = 19618 := by norm_num

theorem package {a b : Nat} (h : a + b = 19683) :
    (a ≤ 9841 ∨ b ≤ 9841) ∧ 19683 = 3 ^ 9 ∧ 65 < 90 :=
  ⟨helper_half h, SliceForestWindowCore.helpers,
   SliceForestWindowCore.depth_saving.1⟩

end SliceForestHelperGapCore
