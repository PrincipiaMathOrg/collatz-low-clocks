/- Block complement mod27: count arithmetic core.
   Part lean-4406de53a5dd.  F/U identification is explicit
   hypotheses; this file proves the stated class-count arithmetic:
   7 of 27 classes is the 25.9% share (cleared: 700/27 percent,
   between 25 and 26 percent), complement 20 classes. -/

namespace BlockComplement27Core

theorem complement_count : 27 - 7 = 20 := by decide

theorem share_bounds : 25 * 27 < 7 * 100 ∧ 7 * 100 < 26 * 27 := by
  decide

/-- Positive fraction: 7/27 > 1/4 cleared of denominators. -/
theorem share_gt_quarter : 1 * 27 < 7 * 4 := by decide

/-- Assembly with F-zero class identification explicit. -/
theorem package
    (zeroF : Nat → Prop) (classes : List Nat)
    (hlen : classes.length = 7)
    (hz : ∀ c ∈ classes, zeroF c) :
    classes.length = 7 ∧ (∀ c ∈ classes, zeroF c) ∧
    25 * 27 < 7 * 100 := by
  exact ⟨hlen, hz, share_bounds.1⟩

end BlockComplement27Core
