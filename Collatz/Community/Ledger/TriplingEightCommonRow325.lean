import Collatz.Community.Ledger.TriplingEightCommonVerified
import Collatz.Community.Ledger.TriplingProfileRowForm

namespace CollatzConjecture.TriplingEightCommonVerified

/-- The callback formulation for an arbitrary predicate at the certified rank. -/
theorem row_325 (P : ℕ → Prop) : TriplingProfileRowForm.Row P marks 2 5 3 := by
  intro u v ou ov adm shape free _below
  have member := (TriplingEightCommonCoordinates.free_iff_profile
    (d := 2) (D := 5) (g := 3) (Nat.odd_iff.mp ou) (Nat.odd_iff.mp ov)
    adm (by decide) (Or.inr rfl) shape).mp free
  exact False.elim ((by decide : (3, 2, 5) ∉ TriplingEightCommonCoordinates.profiles) member)

#print axioms row_325

end CollatzConjecture.TriplingEightCommonVerified
