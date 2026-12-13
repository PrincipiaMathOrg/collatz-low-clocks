import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Ray40SourceAudit

/-!
Conditional removal of physical ray 40 from `Row314Ray40ThreeGates.Remaining`.

Under the explicit hypothesis `all : ∀ t, Supports old (value caller t) (old (value caller t))`
(the all-t old-price support asked for by the audit n-07f5d4cfcf of n-701f926494; it is NOT proved
here and stays a hypothesis), no `Source` parent lies on ray 40 (`Ray40SourceAudit.wall`), so the
open steps are equivalent to the off-ray remainder `RemainingOffRay ReachesOne`.
-/

namespace CollatzConjecture.Ray40AllTOffRay
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314ResidualBuyerRank (rank Source Purchased)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)

/-- `Row314Ray40ThreeGates.Remaining` restricted to parents off physical ray 40. -/
def RemainingOffRay (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) → (∀ t, parent h ≠ value caller t) →
    Below rank P (parent h) → Q P (parent h)

/-- (a) Under all-t old-price support, no `Source` parent lies on ray 40. -/
theorem no_source_on_ray (all : ∀ t, Supports old (value caller t) (old (value caller t))) :
    ∀ h t, Source h → parent h ≠ value caller t :=
  fun h t src eq => Ray40SourceAudit.wall t (all t) ⟨h, eq, src⟩

/-- (b) Under all-t old-price support, the open steps are equivalent to the off-ray remainder. -/
theorem open_steps_iff_off_ray
    (all : ∀ t, Supports old (value caller t) (old (value caller t))) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingOffRay ReachesOne := by
  refine Row314Ray40ThreeGates.open_steps_iff.trans ⟨?_, ?_⟩
  · intro rem h src out off below
    exact rem h src out (fun t eq _ => (off t eq).elim) below
  · intro rest h src out _ below
    exact rest h src out (fun t => no_source_on_ray all h t src) below

#print axioms no_source_on_ray
#print axioms open_steps_iff_off_ray
end CollatzConjecture.Ray40AllTOffRay
