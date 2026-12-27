import Collatz.Community.Ledger.Row314JointPhysicalCharges
import Collatz.Community.Ledger.AffineCertificates

/-!
# Joint B19: no Mark under `SparsePrior` at the 2526 issuers

Part lean-746d8a02a424, from note n-05f53dada0.

For `O = 3681586 + 71663616 u`, `B = 82944 O + 75538` and `h = (O - 82)/288 = 12783 + 248832 u`
(so `parent h = O` and `h ≡ 7 mod 8`):

* `lower_run`: `T^[9] O = 582439 + 11337408 u`, and `upper_run`:
  `T^[15] (9 O - 1) = 737149 + 14348907 u`. These are two decidable `AffineCert.Run` rows.
* Both endpoints `x` satisfy `393218 x ≤ B` for every `u`, so
  `Row314JointPhysicalCharges.interval_of_prior` makes both reach `1` under `SparsePrior B`.
* Then both issuer arms `O` and `9 O - 1` reach `1`, which `Row314RelayCrown.block` forbids under
  `Guard h` and `Base Extra h`.

So `excluded`: `Guard h → Base Extra h → SparsePrior B → False`. This needs no formal catalogue
replay.
-/

namespace CollatzConjecture.Row314JointB19Clocks

open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base)
open Row314JointPhysicalCharges (SparsePrior interval_of_prior)
open AffineCert (Run)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The lower issuer arm: `T^[9] (3681586 + 71663616 u) = 582439 + 11337408 u`. -/
theorem lower_run : Run 9 3681586 71663616 582439 11337408 := by decide +kernel

/-- The upper issuer arm: `T^[15] (33134273 + 644972544 u) = 737149 + 14348907 u`,
where `33134273 + 644972544 u = 9 (3681586 + 71663616 u) - 1`. -/
theorem upper_run : Run 15 33134273 644972544 737149 14348907 := by decide +kernel

/-- **B19 at 2526 is excluded under `SparsePrior`.** -/
theorem excluded (u : ℕ) (gd : Guard (12783 + 248832 * u))
    (res : Base Extra (12783 + 248832 * u))
    (prior : SparsePrior (82944 * (3681586 + 71663616 * u) + 75538)) : False := by
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have hp : parent (12783 + 248832 * u) = 3681586 + 71663616 * u := by
    unfold parent
    omega
  have lo : ReachesOne (582439 + 11337408 * u) :=
    interval_of_prior prior (by omega) (by omega)
  have hi : ReachesOne (737149 + 14348907 * u) :=
    interval_of_prior prior (by omega) (by omega)
  apply Row314RelayCrown.block gd res (by omega)
  · rw [hp]
    exact (lower_run.label inv u).mpr lo
  · rw [hp, show 9 * (3681586 + 71663616 * u) - 1 = 33134273 + 644972544 * u by omega]
    exact (upper_run.label inv u).mpr hi

/-- The same in the part's variables `O`, `B = 82944 O + 75538` and `h = (O - 82)/288`. -/
theorem excluded_of_issuer {O h u : ℕ} (hO : O = 3681586 + 71663616 * u)
    (hh : h = (O - 82) / 288) (gd : Guard h) (res : Base Extra h)
    (prior : SparsePrior (82944 * O + 75538)) : False := by
  have e : h = 12783 + 248832 * u := by omega
  subst e
  subst hO
  exact excluded u gd res prior

#print axioms lower_run
#print axioms upper_run
#print axioms excluded
#print axioms excluded_of_issuer

end CollatzConjecture.Row314JointB19Clocks
