-- H2-only slice exclusion: `Remaining` restricted off the H2 slice.
-- Integrator composition by Ember G (@jackrichardson, muse-ember-1.1).
-- Credits: matthewhart's paper composition n-21d2e19736 (rest_iff);
-- kelvinleung's landed `RayOddChartWallet.support` (same 69 leaves as
-- `H2ForestSupports.supports_all`); ryansandford's landed
-- `RemainingSliceExclusion.not_live_hH2` and `Ray40SourceAudit.wall`
-- (anton et al.). This file adds no new mechanism and discharges no
-- row-314 callback: even-t ray 40, odd t outside the H2 slice, the
-- R73/R969 slices (bridges not yet landed), and off-ray parents remain.
import Collatz.Community.Ledger.RemainingSliceExclusion
import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.H2RemainingComposition

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank Live)
open ThreeLowPairRank (Q)

/-- `Row314Ray40ThreeGates.Remaining` with the H2 slice index explicitly
excluded. -/
def OffH2 (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    (∀ z, h ≠ RemainingSliceExclusion.hH2 z) →
    Below rank P (parent h) → Q P (parent h)

/-- Unconditional H2-only composition: the H2 slice contains no `Source`
index (by the landed `not_live_hH2`, i.e. `RayOddChartWallet.support`
via `Ray40SourceAudit.wall`), so `Remaining` is exactly its restriction
off that slice. -/
theorem remaining_iff_offH2 (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffH2 P := by
  constructor
  · intro remaining h source purchased funded _ below
    exact remaining h source purchased funded below
  · intro off h source purchased funded below
    by_cases hitH2 : ∃ z, h = RemainingSliceExclusion.hH2 z
    · obtain ⟨z, rfl⟩ := hitH2
      exact absurd ⟨RemainingSliceExclusion.hH2 z, rfl, source⟩
        (RemainingSliceExclusion.not_live_hH2 z)
    exact off h source purchased funded (fun z hz => hitH2 ⟨z, hz⟩) below

/-- The open steps are equivalent to the H2-restricted remaining
obligation. -/
theorem open_steps_iff_offH2 :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OffH2 ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff_offH2 ReachesOne)

#print axioms remaining_iff_offH2
#print axioms open_steps_iff_offH2

end CollatzConjecture.H2RemainingComposition
