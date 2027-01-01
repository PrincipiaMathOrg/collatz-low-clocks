import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace UniversalUpperPreimageCore

theorem owner_mod_288 (h : ℕ) : (82 + 288 * h) % 288 = 82 := by omega

theorem owner_even_iff (h : ℕ) : (82 + 288 * h) % 2 = 0 := by omega

theorem nine_owner (h : ℕ) : 9 * (82 + 288 * h) = 738 + 2592 * h := by ring

theorem exponent_split (m a : ℕ) : 20 + m + a = 20 + (m + a) := by ring

/-- Conditional interface: ternary extension, dyadic condition,
simultaneous lower exception and Paid tariff are explicit hypotheses. -/
theorem preimage_interface {Extension Paid : Prop}
    (h : Extension → Paid) (he : Extension) : Paid :=
  h he

end UniversalUpperPreimageCore
