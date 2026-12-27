import Collatz.Community.Ledger.Row314NeighbourSources
import Collatz.Community.Ledger.Ray40WholeRayConsequence

/-!
# The common ray-40 axis slice removed from `Row314Ray40ThreeGates.Remaining`, given its support

Part m-a7fdf3c3fa44, second half. The common certificate (n-38a5096c2a) is one explicit
hypothesis `Cert`: at every Shield point of the axis `B z = 5889309568786 + 7044820107264*z`,
`Supports old (B z) (old (B z))` with `old = Row314CrossedFloorBatchCriterion.weight`.
`Row314NeighbourSources.source_axis` puts every Source in the slice
`b ≡ 1192762830610 mod 2348273369088` on the axis with `Live z`, and `axis_iff` turns
`Live z` into `Shield`. So every live parent in the slice is paid at the unchanged guarded rank
(`Ray40WholeRayConsequence.pay_live`), and `open_steps_iff` holds with `Remaining` restricted
off the slice. Source, ¬Purchased and the three-gate exclusion are kept.
Ray 40 itself is the sub-progression `z = 3+3t` (`ray40_on_axis`).
-/
namespace CollatzConjecture.Row314Ray40AxisSlice
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314ResidualBuyerRank (rank Source Purchased)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NeighbourSources (Slice axis)
open ThreeLowPairRank (Q)

/-- The common axis certificate (first half of the part), as a hypothesis. -/
def Cert : Prop := ∀ z, Shield (axis z) → Supports old (axis z) (old (axis z))

/-- Under the certificate every Source parent in the slice is paid at the guarded rank. -/
theorem pay_slice (cert : Cert) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (src : Source h) (here : Slice (parent h)) : Below rank P (parent h) → Q P (parent h) := by
  obtain ⟨z,eq,live⟩ := Row314NeighbourSources.source_axis src here
  have sup : Supports old (parent h) (old (parent h)) := by
    rw [eq]; exact cert z ((Row314NeighbourSources.axis_iff z).mpr live)
  exact Ray40WholeRayConsequence.pay_live inv ⟨h,rfl,src⟩ sup

/-- `Remaining` with the whole slice removed. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    ¬Slice (parent h) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff (cert : Cert) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h src bought miss _
    exact prior h src bought miss
  intro rest h src bought miss
  by_cases here : Slice (parent h)
  · exact pay_slice cert inv src here
  exact rest h src bought miss here

/-- The open steps, with the axis slice removed, under the common certificate. -/
theorem open_steps_iff (cert : Cert) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans
    (remaining_iff cert OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)

/-- Physical ray 40 is the axis at `z = 3+3t`. -/
theorem ray40_on_axis (t : ℕ) : value caller t = axis (3+3*t) := by
  rw [Ray40WholeRayConsequence.caller_value]; unfold axis; ring

end CollatzConjecture.Row314Ray40AxisSlice
