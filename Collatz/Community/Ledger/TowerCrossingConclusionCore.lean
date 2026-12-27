import Collatz.Community.Ledger.TowerClockFirstCrossingCore

/- Unequal tower clocks, crossing-conclusion arithmetic
   slice (lean-a70179b0766f, n-134ebe6494).
   Conclusion-form arithmetic only.  Meeting-derived
   SV/SX bounds, survivor-layer parity, S identification,
   and the sufficiently-large threshold remain explicit
   unproved inputs; remainder released open. -/

namespace TowerCrossingConclusionCore

/-- Crossing conclusion form: a gap bound
    (h + 2 - t + SV) - SX ≤ 5 at some j ≤ J is exactly
    h + 2 - t + SV ≤ 5 + SX in integers. -/
theorem conclusion_iff {h t SV SX : Int} :
    (h + 2 - t + SV ≤ 5 + SX) ↔ (h + 2 - t + SV) - SX ≤ 5 := by
  constructor <;> intro hh <;> omega

/-- Clock window: meeting clocks i, l ≤ J + 5 with J = 4h
    lie in [0, 4h + 5], and their difference is at most
    J + 5 in absolute value. -/
theorem clock_window {i l h : Nat} (hi : i ≤ 4 * h + 5)
    (hl : l ≤ 4 * h + 5) :
    i ≤ 4 * h + 5 ∧ l ≤ 4 * h + 5 ∧
    (i : Int) - l ≤ 4 * h + 5 ∧ (l : Int) - i ≤ 4 * h + 5 := by
  refine ⟨hi, hl, ?_, ?_⟩ <;> omega

/-- Offset range: 0 ≤ b ≤ h - 19 in naturals gives
    b + 19 ≤ h, hence h ≥ 19 and b < h. -/
theorem offset_range {b h : Nat} (hb : b + 19 ≤ h) :
    19 ≤ h ∧ b < h ∧ b + 19 ≤ h := by omega

/-- Odd-fraction partition: an interval of length L ≥ h/3
    in integer form 3L ≥ h with at most 0.59 odd fraction
    in integer form 100 * odds ≤ 59 * L gives
    100 * odds ≤ 59 * L and odds ≤ L. -/
theorem odd_fraction {odds L h : Nat}
    (hL : h ≤ 3 * L) (hf : 100 * odds ≤ 59 * L) :
    odds ≤ L ∧ 100 * odds ≤ 59 * L := by
  constructor <;> omega

/-- Assembly with meeting bounds, survivor parity, and
    S identification explicit. -/
theorem package
    (meetingBounds survivorParity sIdentification : Prop)
    (hm : meetingBounds) (hs : survivorParity)
    (hid : sIdentification)
    {h t SV SX : Int} (hg : (h + 2 - t + SV) - SX ≤ 5) :
    meetingBounds ∧ survivorParity ∧ sIdentification ∧
      h + 2 - t + SV ≤ 5 + SX :=
  ⟨hm, hs, hid, conclusion_iff.mpr hg⟩

end TowerCrossingConclusionCore
