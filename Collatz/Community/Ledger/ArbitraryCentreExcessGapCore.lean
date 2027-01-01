import Collatz.Community.Ledger.ArbitraryCentreThresholdCore

namespace ArbitraryCentreExcessGapCore

/-- Ninth staged slice, arbitrary-centre reduction
(lean-1bdc31e94ffe): scaled excess-gap arithmetic.
Adjusted excess at least 3.6992, scaled by 10000 as `E`,
exceeds the integer threshold 3 by at least 6992 scaled
units and the 3.69 level by at least 92; clock balance
`b + o_r + o' = e + o_s` gives `e ≤ b + o_r + o'` and
`o_s ≤ b + o_r + o'`. Shell instantiation, constant
derivation, identification and callback unproved;
neither open step discharged, Collatz not proved. -/
theorem excess_gap {E : Nat} (h : 36992 ≤ E) :
    6992 ≤ E - 30000 ∧ 92 ≤ E - 36900 ∧ E ≠ 36991 := by
  omega

theorem clock_reverse {b orr op e os : Nat}
    (h : b + orr + op = e + os) :
    e ≤ b + orr + op ∧ os ≤ b + orr + op := by
  omega

theorem package {E b orr op e os : Nat}
    (hE : 36992 ≤ E) (h : b + orr + op = e + os) :
    6992 ≤ E - 30000 ∧ e ≤ b + orr + op ∧ 30000 < E :=
  ⟨(excess_gap hE).1, (clock_reverse h).1,
   (ArbitraryCentreThresholdCore.excess_gt_three hE).1⟩

end ArbitraryCentreExcessGapCore
