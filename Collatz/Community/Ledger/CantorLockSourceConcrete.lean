import Collatz.Community.Ledger.CantorLockFourExclusions
import Collatz.Community.Ledger.Row314HeavyArmLock

/-! # Cantor lock: concrete `Source` emptiness (part lean-44fa0635c539, n-b31da82984)

The lock is `h = 2q` with `q % 32 = 16 ∨ q % 32 = 20`, so `parent h = 82 + 576 q` lies in
`{9298, 11602} (mod 18432)`.

* `lock_not_ray`, `lock_not_scale`, `lock_not_nested`, `lock_not_special`: the four finite
  `Source` exclusions are empty on the lock (from `CantorLockFourExclusions`).
* `quarter_free` and `lock_not_quarter`: `Row314BatchJointFrontier.Quarter` is empty too. Its
  base progression `8297248978 + 10871635968 s` is `10450 (mod 18432)`.
* `lock_guard`: the raw `Live314` guard form on the lock (`Row314HeavyArmLock.guard_live314_on_lock`).
* `seed_exponent`, `seed_lock`: a Seed cover `h = a + 2^(j+5480) t` has cylinder exponent
  `j + 5480 ≥ 5483`, and on the lock its anchor keeps `a ≡ 2q (mod 64)`.
* `source_iff`: on the lock, `Source (2q)` is its ten remaining conjuncts. The unbounded
  `Callback`, `PaidCrossed`, `Seed`, `Mixed`, `Stalled`, `Square`, `Prepaid`, `External` and `Gap`
  fields stay as they are.

ryansandford's `CantorLockSourceEmptiness` proves the residue arithmetic over abstract predicates; this file
instantiates it on the landed `Row314ResidualBuyerRank.Source` fields. It uses the Community copies; the Ledger `Row314Batch*` duplicates clash (n-76512fb041). -/

namespace CollatzConjecture.CantorLockSourceConcrete

open Row314CommonRank (Guard parent)
open Row314PrepaidFrontier (old)
open Row314ExternalFrontier (Gap)
open Row314FloorSourceJointFrontier (Stalled)
open ThreeHeightSixGateCertificates (value)
open CantorLockFourExclusions (Lock)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The `q`-form lock gives the heavy lock at `h = 2q`. -/
theorem lock_of {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) : Lock (2*q) := by
  show (2*q) % 64 = 32 ∨ (2*q) % 64 = 40
  omega

theorem parent_mod {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    parent (2*q) % 18432 = 9298 ∨ parent (2*q) % 18432 = 11602 := by
  show (82 + 288*(2*q)) % 18432 = 9298 ∨ (82 + 288*(2*q)) % 18432 = 11602
  omega

/-- The joint-frontier quarter progression misses the heavy lock. -/
theorem quarter_free {h : ℕ} (lock : Lock h) : ¬Row314BatchJointFrontier.Quarter (parent h) := by
  rintro ⟨s, hs, -⟩
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  change 82 + 288*h = 8297248978 + 10871635968*s at hs
  omega

theorem lock_not_ray {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    ¬Row314BatchFloorRay16.Cut (parent (2*q)) :=
  CantorLockFourExclusions.ray_free (lock_of hq)

theorem lock_not_scale {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    ¬((parent (2*q))%576=82 ∧ Row314BatchFloorAllScales.Covered (parent (2*q)) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent (2*q)%m=r) :=
  CantorLockFourExclusions.scale_free (lock_of hq)

theorem lock_not_nested {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    ¬Row314NestedPhysicalFamilies.Whole (parent (2*q)) :=
  CantorLockFourExclusions.nested_free (lock_of hq)

theorem lock_not_special {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    ¬∃ t, parent (2*q) = value Row314FloorTerminalAudit.caller t :=
  CantorLockFourExclusions.special_free (lock_of hq)

theorem lock_not_quarter {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    ¬Row314BatchJointFrontier.Quarter (parent (2*q)) :=
  quarter_free (lock_of hq)

/-- The raw `Live314` guard shape on the lock. -/
theorem lock_guard {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    ¬ (2 ^ 6 ∣ 46 + 162 * (2 * q) ∨ 2 ^ 7 ∣ 56 + 216 * (2 * q) ∨
      ∃ g w : ℕ, 3 * (82 + 288 * (2 * q)) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19) ∧
    (82 + 288 * (2 * q)) % 256 = 82 :=
  Row314HeavyArmLock.guard_live314_on_lock (by omega)

/-- The Seed cylinder exponent is at least `5483` (with `j ≥ 3`). -/
theorem seed_exponent {h : ℕ} (hit : Row314BatchSeedCriterion.Covered h) :
    ∃ a j t : ℕ, Row314PositiveSeedNeighborhoods.Family a ∧ 3 ≤ j ∧ 5483 ≤ j+5480 ∧
      h = a + 2^(j+5480)*t := by
  obtain ⟨a, j, t, fam, hj, -, -, e⟩ := hit
  exact ⟨a, j, t, fam, hj, by omega, e⟩

/-- On the lock, a Seed cover's anchor keeps the lock residue mod `64`. -/
theorem seed_lock {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20)
    (hit : Row314BatchSeedCriterion.Covered (2*q)) :
    ∃ a j t : ℕ, Row314PositiveSeedNeighborhoods.Family a ∧ 3 ≤ j ∧
      2*q = a + 2^(j+5480)*t ∧ (a % 64 = 32 ∨ a % 64 = 40) := by
  obtain ⟨a, j, t, fam, hj, -, e⟩ := seed_exponent hit
  have pw : 2^(j+5480)*t = 64*(2^(j+5474)*t) := by
    rw [show j+5480 = 6+(j+5474) by omega, pow_add]; ring
  refine ⟨a, j, t, fam, hj, e, ?_⟩
  rw [pw] at e
  omega

/-- On the lock, `Source (2q)` is its ten remaining conjuncts. -/
theorem source_iff {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    Row314ResidualBuyerRank.Source (2*q) ↔
    (Guard (2*q) ∧ Callback (2*q) ∧ ¬Row314PaidCrossed.PaidCrossed old (2*q) ∧
      ¬Row314BatchSeedCriterion.Covered (2*q) ∧
      ¬((parent (2*q))%576=82 ∧ Row314BatchMixedPrice.Covered (parent (2*q))) ∧
      Stalled Extra (parent (2*q)) ∧
      ¬Row314BatchRationalSquare.Covered old (parent (2*q)) ∧
      ¬Row314PrepaidFrontier.NewPurchase (parent (2*q)) ∧
      ¬Row314ExternalBudget.Purchased (parent (2*q)) ∧ Gap (parent (2*q))) := by
  rw [CantorLockFourExclusions.source_iff (lock_of hq)]
  constructor
  · rintro ⟨gd, cb, cr, sd, mx, -, st, sq, pp, ex, gp⟩
    exact ⟨gd, cb, cr, sd, mx, st, sq, pp, ex, gp⟩
  · rintro ⟨gd, cb, cr, sd, mx, st, sq, pp, ex, gp⟩
    exact ⟨gd, cb, cr, sd, mx, lock_not_quarter hq, st, sq, pp, ex, gp⟩

#print axioms quarter_free
#print axioms lock_guard
#print axioms seed_lock
#print axioms source_iff
end CollatzConjecture.CantorLockSourceConcrete
