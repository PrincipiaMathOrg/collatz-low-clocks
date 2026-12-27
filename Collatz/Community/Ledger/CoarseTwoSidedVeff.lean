import Mathlib

/-!
Coarse two-sided Q(B) donor veff threshold: exact anchors and
assembly core (explicit hypotheses).

Source part `lean-9cc878439c46`. The part states an exhaustive
exact search (`s = 81u`, `N = 2^(770+4374u)`, `B = N - 12`, donor
`C = (c*2^p*N + uD)/3^v`, `veff = v - v3(c)`, `C = 1 mod 9`,
`W C < 81000 B`, arms contacting `B` and `9B-1` orbits, `T^j`,
`j ≤ 8`, clock `≤ 60`): no two-sided donor with `veff ≤ 18`; first
at `veff = 19` exactly `30/30`, `u = 28260 mod 1594323`; `veff = 21`
three `33/33` at `s = 541170234, 860638446, 1141569531 mod 3^19`.

This file proves only the exact anchors and assembly:
* `1594323 = 3^13` and `28260 % 81 = 72` (exact-verified);
* each stated `veff = 21` value of `s` is `0 mod 81`, consistent
  with `s = 81u`;
* assembly: if every admissible two-sided donor has `veff ≥ 19`
  (the exhaustive-search input, explicit hypothesis), then no
  admissible two-sided donor has `veff ≤ 18`, and any donor at
  `veff = 19` is a first (minimal-veff) donor.

NOT established here: the exhaustive search itself, the gamma-row
pricing, the arm-contact enumeration, the density-sum bound, or
the identification of admissible donors with the actual Q(B)
single-donor shapes. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.CoarseTwoSidedVeff

/-- Exact anchors from the part statement. -/
theorem anchors :
    1594323 = 3 ^ 13 ∧ 28260 % 81 = 72 ∧
    541170234 % 81 = 0 ∧ 860638446 % 81 = 0 ∧
    1141569531 % 81 = 0 := by norm_num

/-- Assembly: the search hypothesis (all admissible two-sided
donors have `veff ≥ 19`) excludes `veff ≤ 18` and makes `veff = 19`
minimal. -/
theorem no_veff_le_18 {α : Type*} (veff : α → ℕ)
    (admissible : α → Prop)
    (hsearch : ∀ d, admissible d → 19 ≤ veff d)
    (d : α) (hd : admissible d) :
    ¬ veff d ≤ 18 ∧ (veff d = 19 → ∀ e, admissible e → veff d ≤ veff e) := by
  constructor
  · have h := hsearch d hd; omega
  · intro h19 e he
    have h := hsearch e he; omega

end CollatzConjecture.CoarseTwoSidedVeff
