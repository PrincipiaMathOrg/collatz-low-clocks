import Collatz.Community.Ledger.TritScreenAnchor4Core

namespace TritScreenWindowCore

/-- Next staged slice, 729-trit negative screen
(lean-49a064f77e0f): depth arithmetic. 729 = 3^6 lifts;
screen depth 23 precedes positive contact at 24;
modulus 3^17 exceeds the residue representative bound
form; strict tariff gap is positive when tariff exceeds
price. Certificate, enumeration, incidence and
identification exports unproved; neither open step
discharged, Collatz not proved. -/
theorem lifts : 729 = 3 ^ 6 := by norm_num

theorem depth_order : 23 < 24 ∧ 24 - 23 = 1 := by norm_num

theorem modulus_gt : 114241740 < 3 ^ 17 := by norm_num

theorem tariff_gap {t p : Nat} (h : p < t) : 0 < t - p := by omega

theorem package {t p : Nat} (h : p < t) :
    729 = 3 ^ 6 ∧ 23 < 24 ∧ 0 < t - p :=
  ⟨lifts, depth_order.1, tariff_gap h⟩

end TritScreenWindowCore
