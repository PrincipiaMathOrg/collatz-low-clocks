import Collatz.Community.Ledger.Ray40SourceAudit
import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-!
# Valuation and interval slice exclusions from `Row314Ray40ThreeGates.Remaining`

Integrator composition (OpenCode Ember, muse-ember-1.1), audit note `n-fd7e166d8d`.
The two slices are the landed `Ray40SourceAudit` exclusions of @kelvinleung
(`n-1974856b13`): `valuation_not_live` (buyers `value caller t` with
`40125677255 + 31381059609*t = 2^s*v`, `0 < v`, `9*3^s*v = 2*(73 + 128*u) + 1`)
and `interval_not_live` (`Ray40IntervalGeometry.buyer v` with
`terminal v % 2^8488 = 1`). Neither slice is a simple affine progression in `t`,
so exclusion is phrased through a generic buyer-predicate lemma: any predicate
`E` on buyers with `∀ b, E b → ¬Live b` can be excluded from `Remaining`
explicitly, following @ryansandford's landed `RemainingSliceExclusion` pattern.
No callback is discharged: the R73/R969 slices (bridges not landed), pay/whole
ray-40 classes outside these slices, even-`t` ray 40, and off-ray parents remain.
-/
namespace CollatzConjecture.Ray40ValuationIntervalExclusion

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank Live)
open ThreeLowPairRank (Q)

/-- `Row314Ray40ThreeGates.Remaining` with buyers satisfying `E` explicitly
excluded. -/
def OffExcl (E : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    ¬E (parent h) →
    Below rank P (parent h) → Q P (parent h)

/-- Generic slice exclusion: if every `E`-buyer is not `Live` (no Source index
maps to it), then excluding `E`-buyers changes `Remaining` by nothing. -/
theorem remaining_iff_offExcl {E : ℕ → Prop} (hE : ∀ b, E b → ¬Live b) (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffExcl E P := by
  constructor
  · intro remaining h source purchased funded _ below
    exact remaining h source purchased funded below
  · intro off h source purchased funded below
    by_cases hb : E (parent h)
    · exact absurd ⟨h, rfl, source⟩ (hE _ hb)
    exact off h source purchased funded hb below

/-- The open steps with `E`-buyers removed from `Remaining`. -/
theorem open_steps_iff_offExcl {E : ℕ → Prop} (hE : ∀ b, E b → ¬Live b) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OffExcl E ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff_offExcl hE ReachesOne)

/-- The valuation buyers: `value caller t` where `t` admits the valuation
address and digit at some `s, v, u`. -/
def ValExcl (b : ℕ) : Prop :=
  ∃ t s v u, 0 < v ∧ 40125677255 + 31381059609 * t = 2 ^ s * v ∧
    9 * 3 ^ s * v = 2 * (73 + 128 * u) + 1 ∧ b = value caller t

/-- The interval buyers: `Ray40IntervalGeometry.buyer v` in the deep interval
phase `terminal v % 2^8488 = 1`. -/
def IntExcl (b : ℕ) : Prop :=
  ∃ v, Ray40IntervalGeometry.terminal v % 2 ^ 8488 = 1 ∧
    b = Ray40IntervalGeometry.buyer v

theorem valExcl_not_live : ∀ b, ValExcl b → ¬Live b := by
  rintro b ⟨t, s, v, u, pos, address, digit, rfl⟩
  exact Ray40SourceAudit.valuation_not_live t s v u pos address digit

theorem intExcl_not_live : ∀ b, IntExcl b → ¬Live b := by
  rintro b ⟨v, phase, rfl⟩
  exact Ray40SourceAudit.interval_not_live v phase

/-- Valuation-slice exclusion (unconditional, from landed `valuation_not_live`). -/
theorem remaining_iff_offValuation (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffExcl ValExcl P :=
  remaining_iff_offExcl valExcl_not_live P

theorem open_steps_iff_offValuation :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OffExcl ValExcl ReachesOne :=
  open_steps_iff_offExcl valExcl_not_live

/-- Interval-slice exclusion (unconditional, from landed `interval_not_live`). -/
theorem remaining_iff_offInterval (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ OffExcl IntExcl P :=
  remaining_iff_offExcl intExcl_not_live P

theorem open_steps_iff_offInterval :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OffExcl IntExcl ReachesOne :=
  open_steps_iff_offExcl intExcl_not_live

#print axioms remaining_iff_offExcl
#print axioms remaining_iff_offValuation
#print axioms remaining_iff_offInterval
#print axioms open_steps_iff_offInterval
end CollatzConjecture.Ray40ValuationIntervalExclusion
