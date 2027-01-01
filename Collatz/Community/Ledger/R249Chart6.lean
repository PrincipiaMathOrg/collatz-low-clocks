import Mathlib.Tactic

/-!
# R249 chart6 notMark and callback reduction (abstract form)

Part `lean-9159e0107205`.  Chart6 constants
`(18345885696, 280260370)`; chart membership / Shield / weight
identifications are explicit hypotheses.
-/

namespace CollatzConjecture.R249Chart6

/-- Chart6 affine family. -/
def B (w : ℕ) : ℕ := 18345885696 + 280260370 * w

theorem B_pos (w : ℕ) : 0 < B w := by unfold B; omega

theorem B_strictMono : StrictMono B := by
  intro a b hab
  unfold B
  omega

theorem B_injective : Function.Injective B :=
  B_strictMono.injective

/-- notMark from chart membership: if Mark implies not-chart,
chart membership gives notMark. -/
theorem notMark_of_chart {Mark Chart : ℕ → Prop} {w : ℕ}
    (hchart : Chart (B w))
    (hmark : ∀ x, Mark x → ¬ Chart x) : ¬ Mark (B w) :=
  fun hm => hmark _ hm hchart

/-- Callback reduction: under Shield and notMark, callback iff
notPaid and notCrossed (explicit hypotheses). -/
theorem callback_iff {Callback Paid Crossed Shield Mark : Prop}
    (hshield : Shield) (hmark : ¬ Mark)
    (hiff : Shield → ¬ Mark →
      (Callback ↔ ¬ Paid ∧ ¬ Crossed)) :
    Callback ↔ ¬ Paid ∧ ¬ Crossed :=
  hiff hshield hmark

/-- Combined: chart + Shield gives callback iff notPaid ∧
notCrossed for every `w`. -/
theorem callback_iff_all {Mark Chart : ℕ → Prop}
    {Callback Paid Crossed Shield : ℕ → Prop}
    (hchart : ∀ w, Chart (B w))
    (hmark : ∀ x, Mark x → ¬ Chart x)
    (hshield : ∀ w, Shield w)
    (hiff : ∀ w, Shield w → ¬ Mark (B w) →
      (Callback w ↔ ¬ Paid w ∧ ¬ Crossed w)) (w : ℕ) :
    Callback w ↔ ¬ Paid w ∧ ¬ Crossed w :=
  hiff w (hshield w) (notMark_of_chart (hchart w) hmark)

#print axioms B_injective
#print axioms callback_iff_all

end CollatzConjecture.R249Chart6
