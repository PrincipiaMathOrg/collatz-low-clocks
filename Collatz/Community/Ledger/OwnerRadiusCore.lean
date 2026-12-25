import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace OwnerRadiusCore

theorem radius_bound {owner q : Nat}
    (h : 2 * owner ≤ 9 * (82 + 576 * q) + 2) :
    owner ≤ 2592 * q + 370 := by omega

theorem discounted_bound {h q : Nat}
    (hh : 2 * (h + 2592 * q + 369) ≤ 9 * (82 + 576 * q) + 2) :
    h ≤ 9 * q + 1 := by omega

theorem nodes_positive : 4865 > 0 := by norm_num

/-- Conditional finite-clock interface: minima certificate, normal form,
common clock and enumerator are explicit hypotheses. -/
theorem clock_interface {Certificate Test : Prop}
    (h : Certificate → Test) (hc : Certificate) : Test := h hc

end OwnerRadiusCore
