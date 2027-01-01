import Collatz.Community.Ledger.ArbitraryCentreComposeCore

namespace ArbitraryCentreThresholdCore

/-- Eighth staged slice, arbitrary-centre reduction
(lean-1bdc31e94ffe): scaled excess threshold arithmetic.
Adjusted excess at least 3.6992, scaled by 10000, exceeds
3, exceeds the corrected constant's numerator bounds, and
is incompatible with excess below 3.6992; clock balance
`b + o_r + o' = e + o_s` bounds each term by the total.
Shell instantiation, constant derivation, identification
and callback unproved; neither open step discharged,
Collatz not proved. -/
theorem excess_gt_three {E : Nat} (h : 36992 ≤ E) :
    30000 < E ∧ 36900 < E := by omega

theorem excess_not_below {E : Nat} (h : 36992 ≤ E) :
    ¬ E < 36992 := by omega

theorem clock_bounds {b orr op e os : Nat}
    (h : b + orr + op = e + os) :
    b ≤ e + os ∧ orr ≤ e + os ∧ op ≤ e + os := by omega

theorem package {E b orr op e os : Nat}
    (hE : 36992 ≤ E) (h : b + orr + op = e + os) :
    30000 < E ∧ b ≤ e + os ∧ ¬ E < 36992 :=
  ⟨(excess_gt_three hE).1, (clock_bounds h).1, excess_not_below hE⟩

end ArbitraryCentreThresholdCore
