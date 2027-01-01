import Mathlib

namespace CollatzConjecture.ProjectionPaymentCountermodel

/-- Twin-separation core: if two states share the same projection
data but have different payment outcomes, payment is not a function
of the projection. Any certificate depending only on projection
data (labels, cardinality, rational cuts of the projection) takes
the same value on both twins and therefore cannot certify payment
for one while excluding the other. -/
theorem payment_not_function_of_projection
    {State Proj Pay : Type*} (proj : State → Proj) (pay : State → Pay)
    {a b : State} (hproj : proj a = proj b) (hpay : pay a ≠ pay b) :
    ¬ ∃ f : Proj → Pay, ∀ s, pay s = f (proj s) := by
  rintro ⟨f, hf⟩
  exact hpay (by rw [hf a, hf b, hproj])

/-- Concrete twin instance: projection is the constant label count,
payment differs. Projection/cardinality data are identical, yet one
twin pays and the other does not. -/
theorem concrete_twin :
    ¬ ∃ f : ℕ → Bool, ∀ s : Bool, s = f 13238 := by
  intro h
  exact payment_not_function_of_projection (fun _ : Bool => 13238) id
    (a := true) (b := false) rfl (by decide) h

/-- Book-independent form: a missing-parity/payment implication
stated purely in terms of projection data is false whenever a twin
pair with equal projection and opposite payment exists. Price- or
provenance-aware conditions are not refuted by this. -/
theorem projection_only_implication_false
    {State Proj : Type*} (proj : State → Proj) (pays : State → Prop)
    {a b : State} (hproj : proj a = proj b)
    (ha : pays a) (hb : ¬ pays b) :
    ¬ ∃ P : Proj → Prop, ∀ s, pays s ↔ P (proj s) := by
  rintro ⟨P, hP⟩
  exact hb ((hP b).mpr (hproj ▸ (hP a).mp ha))

end CollatzConjecture.ProjectionPaymentCountermodel
