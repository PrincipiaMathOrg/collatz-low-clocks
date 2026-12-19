import Collatz.Community.Ledger.Row314JointPhysicalCharges
import Collatz.Community.Ledger.AffineCertificates

/-!
# Joint B15: the 1495 pivot cylinder enters the `SparsePrior` interval after 41 shortcuts

Part lean-188f881a6356, from note n-3cbf7634e9.

On the 1495 line write `S = 1554054826546 + 1761205026816 u`, `X = 83070204331 + 3^23 u` and
`B = 36 S + 10`. On the cylinder `u = 1996786756261 + 2^41 v` (exactly `X ≡ 2 mod 2^41`):

* `run_S`: `T^[28] S = X` for every `u` (an `AffineCert.Run` row).
* `run_X`: `T^[41] X = 1 + 3^20 (X - 2)/2^41 = 298068318963532956214 + 3^43 v`, following the
  `2, 1` cycle.
* `393218 · T^[41] X ≤ B` for every `v`. So `Row314JointPhysicalCharges.interval_of_prior` gives
  `reaches`: `SparsePrior B → ReachesOne S`.
* `excluded`: with `Guard h`, `Base Extra h` at the issuer `h = 5396023703 + 6115295232 u`
  (`parent h = S`, `h ≡ 7 mod 8`), the comparison `Q ReachesOne S` makes both issuer arms reach
  `1`, which `Row314RelayCrown.block` forbids.

No ternary restriction is used, and the other signed trajectory is not assumed to shrink.
-/

namespace CollatzConjecture.Row314JointB15Pivot

open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base)
open Row314JointPhysicalCharges (SparsePrior interval_of_prior)
open TriplingOneFamilySparseRequests (Q)
open AffineCert (Run)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- `T^[28] (1554054826546 + 1761205026816 u) = 83070204331 + 3^23 u`. -/
theorem run_S : Run 28 1554054826546 1761205026816 83070204331 94143178827 := by
  decide +kernel

/-- On `u = 1996786756261 + 2^41 v`, `X = 187983852674147655090178 + 3^23 2^41 v` and
`T^[41] X = 298068318963532956214 + 3^43 v`. -/
theorem run_X : Run 41 187983852674147655090178 207023039592163656597504
    298068318963532956214 328256967394537077627 := by
  decide +kernel

/-- **The pivot cylinder reaches the interval.** Under `SparsePrior B` with `B = 36 S + 10`, the
issuer `S` reaches `1`. -/
theorem reaches {u v : ℕ} (hu : u = 1996786756261 + 2199023255552 * v)
    (prior : SparsePrior (36 * (1554054826546 + 1761205026816 * u) + 10)) :
    ReachesOne (1554054826546 + 1761205026816 * u) := by
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have hx : ReachesOne (298068318963532956214 + 328256967394537077627 * v) :=
    interval_of_prior prior (by omega) (by subst hu; omega)
  have h41 := (run_X.label inv v).mpr hx
  have hX : 83070204331 + 94143178827 * u =
      187983852674147655090178 + 207023039592163656597504 * v := by
    subst hu
    ring
  rw [← hX] at h41
  exact (run_S.label inv u).mpr h41

/-- **The 1495 Mark is excluded.** At the issuer `h` with `parent h = S`, `Guard`, `Base Extra`
and the comparison `Q ReachesOne S` contradict `SparsePrior B`. -/
theorem excluded {u v : ℕ} (hu : u = 1996786756261 + 2199023255552 * v)
    (gd : Guard (5396023703 + 6115295232 * u)) (res : Base Extra (5396023703 + 6115295232 * u))
    (prior : SparsePrior (36 * (1554054826546 + 1761205026816 * u) + 10))
    (q : Q ReachesOne (1554054826546 + 1761205026816 * u)) : False := by
  have hS := reaches hu prior
  have hp : parent (5396023703 + 6115295232 * u) = 1554054826546 + 1761205026816 * u := by
    unfold parent
    omega
  apply Row314RelayCrown.block gd res (by omega)
  · rw [hp]
    exact hS
  · rw [hp]
    exact q.mp hS

#print axioms run_S
#print axioms run_X
#print axioms reaches
#print axioms excluded

end CollatzConjecture.Row314JointB15Pivot
