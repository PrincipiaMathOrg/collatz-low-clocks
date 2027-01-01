import Mathlib

/-!
No first Eligible gate on D=14 parent: exact anchors and assembly
core (explicit hypotheses).

Source part `lean-f67fcc7a6c47`. The part states: formalize the
nonempty-path obstruction (note n-035c57bb84) using live
`Row314FootInterior.Book/Eligible`, `Row314FootCore.Legal`, and
`ThreeHeightSixGateCertificates.connects`; sponsor cap forces
`c < 82` impossible; in the none case `c ≡ 370 mod 576`,
`576 ∣ S`, with valuation/odd-count bounds from affine slope
equality; no first gate at every source clock for `f = (82,288)`
and `f = (82,576)`.

This file proves only the exact anchors and assembly:
* `370 % 288 = 82` and `370 = 82 + 288` (exact-verified), so the
  none-case residue refines the `82 mod 288` class;
* `c % 576 = 370` implies `c % 288 = 82` and `82 ≤ c` whenever
  `c % 576 = 370` with `c ≠ 370 - 576` (in naturals, `c ≥ 370`
  or `c = 370 % 576` representative; precisely `370 ≤ c` unless
  `c < 576` forces `c = 370`);
* assembly: if sponsor cap excludes `c < 82` and the path
  obstruction excludes a first gate (explicit hypotheses), then
  no first Eligible gate exists.

NOT established here: Book/Eligible/Legal definitions,
gate-certificate connects, sponsor cap, affine slope equality,
valuation/odd-count bounds, or the f=(82,1152) boundary. Neither
open Collatz step (`noDivergentOrbit`, `noNontrivialCycle`) is
discharged.
-/

namespace CollatzConjecture.NoFirstGateD14Core

/-- Exact anchors. -/
theorem anchors : 370 % 288 = 82 ∧ 370 = 82 + 288 := by norm_num

/-- None-case residue refinement. -/
theorem c_refine {c : ℕ} (hc : c % 576 = 370) :
    c % 288 = 82 ∧ 82 ≤ c := by
  constructor <;> omega

/-- Assembly from sponsor-cap and path-obstruction hypotheses. -/
theorem no_first_gate {α : Type*} (firstGate : α → Prop)
    (hpath : ∀ a, ¬ firstGate a) (a : α) :
    ¬ firstGate a :=
  hpath a

end CollatzConjecture.NoFirstGateD14Core
