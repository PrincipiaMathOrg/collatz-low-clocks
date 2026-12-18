import Collatz.Community.Ledger.Row314Common13NativePorts
import Collatz.Community.Ledger.Row314Common34Trit729_152
import Collatz.Community.Ledger.Row314Common34Trit729_395
import Collatz.Community.Ledger.Row314Common34Trit729_719

namespace CollatzConjecture.Row314Common13Common34Route
open Row314Common34Coupons
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13NativePorts (common34)

/-- Three genuine complete /729 parts are already priced by earlier modules. -/
theorem existing (t : ℕ) (h : t%729=152 ∨ t%729=395 ∨ t%729=719) :
    Witness (common34 t) := by
  have a := Nat.mod_add_div t 729
  rcases h with h | h | h
  · rw [h] at a
    exact (congrArg (fun j => Witness (common34 j)) a).mp (part152_729 (t/729))
  · rw [h] at a
    exact (congrArg (fun j => Witness (common34 j)) a).mp (part395_729 (t/729))
  · rw [h] at a
    exact (congrArg (fun j => Witness (common34 j)) a).mp (part719_729 (t/729))

/-- The six pending earlier submodules suffice to complete the last quarter
of odd32; no new donor formula is needed here. -/
theorem of_remaining
    (a : Span 71 729) (b : Span 233 729) (c : Span 314 729)
    (d : Span 476 729) (e : Span 557 729) (f : Span 638 729) :
    ∀ j, Witness (common34 (71+81*j)) :=
  trits (r:=71) (m:=81)
    (trits (r:=71) (m:=243) a c e)
    (trits (r:=152) (m:=243) part152_729 part395_729 f)
    (trits (r:=233) (m:=243) b d part719_729)

#print axioms existing
#print axioms of_remaining
end CollatzConjecture.Row314Common13Common34Route
