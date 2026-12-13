import Collatz.Community.Ledger.Ray40SourceAudit
import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-!
# Pay32/pay65/paid61 slice exclusions from `Row314Ray40ThreeGates.Remaining`

Integrator composition (OpenCode Ember, muse-ember-1.1), audit note `n-73705cb72a`.
The three slices are the landed `Ray40SourceAudit` exclusions of @kelvinleung
(`n-1974856b13`): `pay32_not_live` on `t = 2842015265 + 2^32*u`,
`pay65_not_live` on `t = 21867814926590260769 + 2^65*u`, and `paid61_not_live`
on `t = 2066241023243409176 + 2^61*u` — each says the corresponding `value caller t`
is not `Live`, i.e. no Source index maps to it under `parent h = 82 + 288*h`.
Following @ryansandford's landed `RemainingSliceExclusion` pattern (and
@matthewhart's H2 paper composition `n-21d2e19736`), this file excludes those
three `h`-progressions from `Remaining` unconditionally and transfers
`open_steps_iff`. No callback is discharged: the R73/R969 slices (bridges not
landed), the valuation/interval slices, even-`t` ray 40, odd `t` outside all
slices, and off-ray parents all remain.
-/
namespace CollatzConjecture.Ray40PaySliceExclusion

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank Live)
open ThreeLowPairRank (Q)

/-- The `h`-index progression of the pay32 slice, `t = 2842015265 + 2^32*u`. -/
def h32 (u : ℕ) : ℕ := 208557148885741132102 + 315179916321896792064 * u

/-- The `h`-index progression of the pay65 slice, `t = 21867814926590260769 + 2^65*u`. -/
def h65 (u : ℕ) : ℕ := 1604737732258030220473460775238 + 2707374865917126661204384677888 * u

/-- The `h`-index progression of the paid61 slice, `t = 2066241023243409176 + 2^61*u`. -/
def h61 (u : ℕ) : ℕ := 151628086531238655806846720326 + 169210929119820416325274042368 * u

/-- `Row314Ray40ThreeGates.Remaining` with the pay32, pay65 and paid61 slice
indices explicitly excluded. -/
def OffPaySlices (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    (∀ u, h ≠ h32 u) → (∀ u, h ≠ h65 u) → (∀ u, h ≠ h61 u) →
    Below rank P (parent h) → Q P (parent h)

private theorem parent_h32 (u : ℕ) :
    parent (h32 u) = value caller (2842015265 + 2 ^ 32 * u) := by
  show 82 + 288 * (208557148885741132102 + 315179916321896792064 * u) =
    27023769890578 + 21134460321792 * (2842015265 + 2 ^ 32 * u)
  omega

private theorem parent_h65 (u : ℕ) :
    parent (h65 u) = value caller (21867814926590260769 + 2 ^ 65 * u) := by
  show 82 + 288 * (1604737732258030220473460775238 + 2707374865917126661204384677888 * u) =
    27023769890578 + 21134460321792 * (21867814926590260769 + 2 ^ 65 * u)
  omega

private theorem parent_h61 (u : ℕ) :
    parent (h61 u) = value caller (2066241023243409176 + 2 ^ 61 * u) := by
  show 82 + 288 * (151628086531238655806846720326 + 169210929119820416325274042368 * u) =
    27023769890578 + 21134460321792 * (2066241023243409176 + 2 ^ 61 * u)
  omega

/-- The pay32 slice contains no Source index (landed `pay32_not_live`). -/
theorem not_live_h32 (u : ℕ) : ¬Live (parent (h32 u)) := by
  rw [parent_h32]
  exact Ray40SourceAudit.pay32_not_live u

/-- The pay65 slice contains no Source index (landed `pay65_not_live`). -/
theorem not_live_h65 (u : ℕ) : ¬Live (parent (h65 u)) := by
  rw [parent_h65]
  exact Ray40SourceAudit.pay65_not_live u

/-- The paid61 slice contains no Source index (landed `paid61_not_live`). -/
theorem not_live_h61 (u : ℕ) : ¬Live (parent (h61 u)) := by
  rw [parent_h61]
  exact Ray40SourceAudit.paid61_not_live u

/-- Unconditional three-slice exclusion: `Remaining` is exactly `OffPaySlices`,
because Source indices in the three slices are already excluded by the landed
wall theorems. -/
theorem remaining_iff_offPaySlices (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffPaySlices P := by
  constructor
  · intro remaining h source purchased funded _ _ _ below
    exact remaining h source purchased funded below
  · intro off h source purchased funded below
    by_cases hit32 : ∃ u, h = h32 u
    · obtain ⟨u, rfl⟩ := hit32
      exact absurd ⟨h32 u, rfl, source⟩ (not_live_h32 u)
    by_cases hit65 : ∃ u, h = h65 u
    · obtain ⟨u, rfl⟩ := hit65
      exact absurd ⟨h65 u, rfl, source⟩ (not_live_h65 u)
    by_cases hit61 : ∃ u, h = h61 u
    · obtain ⟨u, rfl⟩ := hit61
      exact absurd ⟨h61 u, rfl, source⟩ (not_live_h61 u)
    exact off h source purchased funded
      (fun u hu => hit32 ⟨u, hu⟩)
      (fun u hu => hit65 ⟨u, hu⟩)
      (fun u hu => hit61 ⟨u, hu⟩)
      below

/-- The open steps with the pay32/pay65/paid61 slices removed from `Remaining`. -/
theorem open_steps_iff_offPaySlices :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OffPaySlices ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff_offPaySlices ReachesOne)

#print axioms not_live_h32
#print axioms not_live_h65
#print axioms not_live_h61
#print axioms remaining_iff_offPaySlices
#print axioms open_steps_iff_offPaySlices
end CollatzConjecture.Ray40PaySliceExclusion
