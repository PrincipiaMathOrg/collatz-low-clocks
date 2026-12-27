import Collatz.Community.Ledger.OneFamilySparsePairShape
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparsePairShapeClient

open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparsePairMinimum

/-- The fixed-shape conclusion applies to the original compressed request list without extra positivity premises. -/
theorem paper_fixed_shape {r : RequestRay} (mem : r ∈ paperRequests) (t : ℕ) :
    (key r t).1=(key r 0).1 := by
  have bounds := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  have base := (bounds.2 0).1
  simp only [parent, Nat.mul_zero, Nat.add_zero] at base
  exact OneFamilySparsePairShape.fixed_shape r base bounds.1 t

/-- Equality of the two static shapes and the dynamic first coordinate gives an authentic physical comparison. -/
theorem paper_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r e : RequestRay} (hr : r ∈ paperRequests) (he : e ∈ paperRequests)
    (t j : ℕ) (shape : (key r 0).1 = (key e 0).1)
    (point : (key r t).2 = (key e j).2) : Q P (parent r t) ↔ Q P (parent e j) := by
  apply transfer inv
  exact Prod.ext ((paper_fixed_shape hr t).trans (shape.trans (paper_fixed_shape he j).symm)) point

/-- Literal coefficient rows 17446 and 18449 illustrate the two static shapes at every cofactor. -/
theorem extremal_shapes (t : ℕ) :
    (key ⟨5858863,2985984,121489411978,61917364224⟩ t).1=(9,(2:ℤ)) ∧
    (key ⟨18977919,17915904,655137164170,618475290624⟩ t).1=(729,(-3884:ℤ)) := by
  constructor
  · rw [OneFamilySparsePairShape.fixed_shape (⟨5858863,2985984,121489411978,61917364224⟩ : RequestRay) (by decide) (by decide) t]
    decide +kernel
  · rw [OneFamilySparsePairShape.fixed_shape (⟨18977919,17915904,655137164170,618475290624⟩ : RequestRay) (by decide) (by decide) t]
    decide +kernel

#print axioms extremal_shapes
#print axioms paper_fixed_shape
#print axioms paper_transfer
end CollatzConjecture.OneFamilySparsePairShapeClient
