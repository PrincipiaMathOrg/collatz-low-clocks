import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-! # Four `Source` exclusions are vacuous on the heavy Cantor lock (part lean-43656ca61ce5)

The lock: `Lock h ↔ h % 64 = 32 ∨ h % 64 = 40`, the H1 `(110)^n` and `{011, 1011}*` lock parameters
`h = 2q` of `Row314HeavyArmLock`. On the lock, `parent h = 82 + 288 h` is `9298` or `11602` mod
`18432`.

For every lock `h`, four conjuncts of `Row314ResidualBuyerRank.Source h` hold automatically:
* `ray_free`: `¬ Row314BatchFloorRay16.Cut (parent h)`;
* `scale_free`: the all-scales chart cut (`Source.scale`) fails;
* `nested_free`: `¬ Row314NestedPhysicalFamilies.Whole (parent h)`;
* `special_free`: `parent h` is not on `Row314FloorTerminalAudit.caller` (`Source.special`).

In the first two cases every one of the 7 `Row314BatchShieldGeometry.charts` residues `r mod m`
is incompatible with `parent h mod 18432`. In the last two cases every caller form is
incompatible with it. So the finite-modulus `Covered`/`Meets` contents are never reached.

`source_iff`: on the lock, `Source h` is equivalent to its other eleven conjuncts. The
exclusions that still decide the lock are `callback`, `crossed`, `seed`, `mixed`, `stalled`,
`square`, `prepaid`, `external` and `gap`, together with `guard` and `quarter`.

This does not decide the lock: `Callback`, `PaidCrossed`, `Seed` and `MixedPrice` are not
analysed here. -/

namespace CollatzConjecture.CantorLockFourExclusions

open Row314CommonRank (Guard parent)
open Row314PrepaidFrontier (old)
open Row314ExternalFrontier (Gap)
open Row314FloorSourceJointFrontier (Stalled)
open ThreeHeightSixGateCertificates (value)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The heavy-lock parameters. -/
def Lock (h : ℕ) : Prop := h % 64 = 32 ∨ h % 64 = 40

theorem parent_eq (h : ℕ) : parent h = 82 + 288 * h := rfl

/-- No chart residue meets the lock. -/
theorem off_charts {h m r : ℕ} (lock : Lock h) (mem : (m, r) ∈ Row314BatchShieldGeometry.charts) :
    parent h % m ≠ r := by
  change (m, r) ∈ [(10871635968,9992785042),(21233664,15705298),(262144,133266),
    (2038431744,1744190866),(5435817984,3100783762),(18345885696,280260370),
    (8153726976,2117954962)] at mem
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rw [parent_eq]
  unfold Lock at lock
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> omega

theorem ray_free {h : ℕ} (lock : Lock h) : ¬Row314BatchFloorRay16.Cut (parent h) := by
  rintro ⟨-, -, m, r, mem, addr⟩
  exact off_charts lock mem addr

theorem scale_free {h : ℕ} (lock : Lock h) :
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) := by
  rintro ⟨-, -, m, r, mem, addr⟩
  exact off_charts lock mem addr

theorem nested_free {h : ℕ} (lock : Lock h) : ¬Row314NestedPhysicalFamilies.Whole (parent h) := by
  unfold Lock at lock
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · change 82 + 288 * h = 460135862761352914 + 547187354725515264 * t at ht
    omega
  · change 82 + 288 * h = 194437884514605082346386 + 306354878664883681886208 * t at ht
    omega

theorem special_free {h : ℕ} (lock : Lock h) :
    ¬∃ t, parent h = value Row314FloorTerminalAudit.caller t := by
  unfold Lock at lock
  rintro ⟨t, ht⟩
  change 82 + 288 * h = 233209033914773116306 + 236384937241422594048 * t at ht
  omega

/-- On the lock, `Source h` is its eleven remaining conjuncts. -/
theorem source_iff {h : ℕ} (lock : Lock h) : Row314ResidualBuyerRank.Source h ↔
    (Guard h ∧ Callback h ∧ ¬Row314PaidCrossed.PaidCrossed old h ∧
      ¬Row314BatchSeedCriterion.Covered h ∧
      ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) ∧
      ¬Row314BatchJointFrontier.Quarter (parent h) ∧ Stalled Extra (parent h) ∧
      ¬Row314BatchRationalSquare.Covered old (parent h) ∧
      ¬Row314PrepaidFrontier.NewPurchase (parent h) ∧
      ¬Row314ExternalBudget.Purchased (parent h) ∧ Gap (parent h)) := by
  constructor
  · intro s
    exact ⟨s.guard, s.callback, s.crossed, s.seed, s.mixed, s.quarter, s.stalled, s.square,
      s.prepaid, s.external, s.gap⟩
  · rintro ⟨gd, cb, cr, sd, mx, qt, st, sq, pp, ex, gp⟩
    exact ⟨gd, cb, cr, sd, ray_free lock, scale_free lock, mx, qt, nested_free lock, st,
      special_free lock, sq, pp, ex, gp⟩

#print axioms source_iff
end CollatzConjecture.CantorLockFourExclusions
