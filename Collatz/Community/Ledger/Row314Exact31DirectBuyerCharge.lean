import Collatz.Community.Ledger.Row314Exact31DirectBuyer
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314Exact31DirectBuyerCharge
open Row314Exact31DirectBuyer (buyer)
open Row314CofactorCharge (reading)

/-- A reading at the actual buyer degree selects the matching physical equality. -/
theorem original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (seen : reading 4036138705162619529490 39 21 9032034002029735476384948971527 146 0 (buyer t) ∨
            reading 4036138705162619529490 39 21 722598735217225231575577382798737434631 601 0 (buyer t)) :
    P (buyer t) ↔ P (9*buyer t-1) := by
  have read (r h : ℕ) : reading 4036138705162619529490 39 21 r h 0 (buyer t) ↔
      ∃ n : ℕ, t = r+2^h*n := by
    simpa only [buyer, Row314CofactorCharge.stride, pow_zero, mul_one,
      show (2 : ℕ)^39 * 3^21 = 5750639988671212683264 by norm_num] using
      Row314CofactorCharge.decode 4036138705162619529490 39 21 t r h 0
  rcases seen with near | first
  · obtain ⟨n, eqn⟩ := (read _ _).mp near
    rw [eqn]
    exact Row314Exact31DirectBuyer.nearby inv n
  · obtain ⟨n, eqn⟩ := (read _ _).mp first
    rw [eqn]
    exact Row314Exact31DirectBuyer.first_crt inv n

#print axioms original
end CollatzConjecture.Row314Exact31DirectBuyerCharge
