import Mathlib

namespace CollatzConjecture.DonorPriceNesting

/-- Abstract donor-price/nesting core. Concrete `D_j`, admissibility,
and `q`-nesting definitions are explicit parameters/hypotheses. -/

theorem donor_bound_trans {D bound cap : ℚ}
    (hD : D ≤ bound) (hb : bound ≤ cap) : D ≤ cap := le_trans hD hb

theorem admissible_of_price_le {α : Type*} {admissible : α → Prop}
    {price : α → ℚ} {budget : ℚ} {a : α}
    (h : price a ≤ budget → admissible a) (hp : price a ≤ budget) :
    admissible a := h hp

theorem nesting_trans {α : Type*} {s t u : Set α}
    (hst : s ⊆ t) (htu : t ⊆ u) : s ⊆ u :=
  Set.Subset.trans hst htu

theorem nesting_mem {α : Type*} {s t : Set α} {a : α}
    (hst : s ⊆ t) (ha : a ∈ s) : a ∈ t := hst ha

theorem donor_price_sum_le {p q budget₁ budget₂ : ℚ}
    (hp : p ≤ budget₁) (hq : q ≤ budget₂) :
    p + q ≤ budget₁ + budget₂ := by linarith

/-- Pointwise exclusion interface: a donor price bound plus a strict
separation at the actual caller excludes that caller. Averaged bounds
alone do not supply the pointwise separation hypothesis. -/
theorem excluded_of_bound_lt {D threshold : ℚ}
    (hD : D ≤ threshold) (hlt : threshold < D) : False := by linarith

end CollatzConjecture.DonorPriceNesting
