import Collatz.Community.Ledger.C15RefinementCore

/- b81_42 two paths (lean-3eb1dc3073b0), staged core.
   Progression form, u parity split, and the support
   interface. NOT established here: the 15 Forms, receipt
   arguments, one-fork Tree, or NativeProfileFlow.Supported
   for any u. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.B8142TwoPathsCore

/-- The chart progression. -/
def chart (u : ℕ) : ℕ :=
  3262650918149458 + 4874877920083968 * (12967 + 16384 * u)

/-- Closed form: chart u = base + step * u with the exact
    base at u = 0, and chart is strictly increasing. -/
theorem chart_form (u : ℕ) :
    chart u = 63215804640646962514 +
        4874877920083968 * 16384 * u ∧ chart u < chart (u + 1) := by
  unfold chart
  constructor <;> ring_nf <;> omega

/-- Both u parities: every u is even or odd, the two paths. -/
theorem u_parity (u : ℕ) : u % 2 = 0 ∨ u % 2 = 1 := by omega

/-- Support interface: both-parity path certificates giving
    support for every u, as caller hypotheses. -/
theorem support_package {Supported : ℕ → Prop}
    (heven : ∀ u, u % 2 = 0 → Supported (chart u))
    (hodd : ∀ u, u % 2 = 1 → Supported (chart u)) :
    ∀ u, Supported (chart u) := by
  intro u
  rcases u_parity u with h | h
  · exact heven u h
  · exact hodd u h

end CollatzConjecture.B8142TwoPathsCore
