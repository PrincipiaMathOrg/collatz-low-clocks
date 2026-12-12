import Collatz.Community.Ledger.Profile214CylinderCounts

/-!
`Profile214CylinderCounts.bnd` was introduced as a verbatim copy of the certificate's integer
function `Profile214IncidenceCertificate.bound` (whose inner loop is private).  Here the two are
proved equal as functions, so `Profile214CylinderCounts.sound` is a statement about the
certificate's own `bound` (`sound_bound`).
-/
namespace CollatzConjecture.Profile214BoundEq
open Profile214IncidenceCertificate (unit cap ceil incidence bound)
open Profile214CylinderCounts (loop bnd loop_zero loop_succ bnd_zero bnd_succ)
open private remainingEvenRuns from Collatz.Community.Ledger.Profile214DensityLimits

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

theorem loop_eq (recurse : ℕ→ℕ→ℕ) (a b e denom : ℕ) : ∀ fuel r mass,
    loop recurse a b e denom fuel r mass=remainingEvenRuns recurse a b e denom fuel r mass := by
  intro fuel
  induction fuel with
  | zero =>
    intro r mass
    rw [loop_zero]
    first | rfl | rw [remainingEvenRuns] | simp only [remainingEvenRuns]
  | succ fuel ih =>
    intro r mass
    rw [loop_succ,ih]
    first | rfl | rw [remainingEvenRuns] | simp only [remainingEvenRuns]

theorem bnd_eq (p : ℕ) : ∀ e a b denom, bnd p e a b denom=bound p e a b denom := by
  intro e
  induction e with
  | zero =>
    intro a b denom
    rw [bnd_zero]
    first | rfl | rw [bound] | simp only [bound]
  | succ e ih =>
    intro a b denom
    rw [bnd_succ,loop_eq,
      show (fun x y=>bnd p e x y (8*denom))=fun x y=>bound p e x y (8*denom) from
        funext fun x=>funext fun y=>ih x y (8*denom)]
    first | rfl | rw [bound] | simp only [bound]

/-- The copied bound is the certificate's bound. -/
theorem bnd_eq_bound : bnd=bound := by
  funext p e a b denom
  exact bnd_eq p e a b denom

#print axioms bnd_eq_bound
end CollatzConjecture.Profile214BoundEq
