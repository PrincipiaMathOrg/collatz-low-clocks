import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Sharp entropy all-lifts H1 Source shadow: arithmetic core.
   Part lean-c1a44e4228a0.  WalletEntropyCharts projection,
   entropy digits, tilt identification and the sharp
   H(log 2 / log 3) value are explicit hypotheses; this file
   proves the 19/20 bracket and dyadic covering arithmetic
   cleared of denominators. -/

namespace SharpEntropyCore

/-- The replaced exponent 19/20 lies between 9/10 and 1,
    cleared of denominators. -/
theorem exponent_bracket : 9 * 20 < 19 * 10 ∧ 19 < 20 := by decide

/-- Dyadic covering: balls at depth d number 2^d, and
    refining depth multiplies the count. -/
theorem dyadic_cover (d : Nat) : 2 ^ (d + 1) = 2 * 2 ^ d := by
  rw [pow_succ]
  omega

/-- Projected representatives are at most the full cover. -/
theorem projected_le {projected rest : Nat} :
    projected ≤ projected + rest := by omega

/-- Covering-number bound transport under enlarging the cap. -/
theorem cover_transport {cover cap cap' : Nat}
    (h : cover ≤ cap) (hc : cap ≤ cap') : cover ≤ cap' :=
  Nat.le_trans h hc

/-- Assembly with projection, digits, tilt and sharp-value
    identification explicit. -/
theorem package
    (projection digits tilt sharp : Prop)
    (hp : projection) (hd : digits) (ht : tilt) (hs : sharp) :
    projection ∧ digits ∧ tilt ∧ sharp ∧ 19 < 20 :=
  ⟨hp, hd, ht, hs, by decide⟩

end SharpEntropyCore
