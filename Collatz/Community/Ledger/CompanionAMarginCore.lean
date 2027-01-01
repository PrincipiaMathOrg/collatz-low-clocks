import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace CompanionAMarginCore

theorem margin_lt : 2 ^ 30 < 2 ^ 96 := by norm_num
theorem margin_ratio : 2 ^ 96 = 2 ^ 66 * 2 ^ 30 := by norm_num

/-- Margin failure: a fee at most 2^30 cannot meet a requirement of
at least 2^96. -/
theorem not_priced_of_margin {fee required : Nat}
    (hfee : fee ≤ 2 ^ 30) (hreq : 2 ^ 96 ≤ required) :
    ¬ required ≤ fee := by
  intro h
  have h1 : 2 ^ 96 ≤ 2 ^ 30 := le_trans hreq (le_trans h hfee)
  norm_num at h1

/-- Conditional priced interface: Shield-contact identification is an
explicit hypothesis, not established here. -/
theorem priced_interface {Priced Contacts : Prop}
    (h : Contacts → Priced) (hc : Contacts) : Priced := h hc

end CompanionAMarginCore
