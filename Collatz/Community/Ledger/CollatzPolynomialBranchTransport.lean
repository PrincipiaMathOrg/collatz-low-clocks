import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# Polynomial transport on the two ordinary shortcut branches
These elementary identities realize polynomial semiconjugacy on a fixed
branch, with time multiplied by the degree. The final exact example checks
that compatibility at a change of branch is an additional requirement.
-/
namespace CollatzConjecture.CollatzPolynomialBranchTransport
open Function

def centeredPower (m x : ℕ) : ℕ := (x+1)^m-1

/-- The even branch admits the degree-m power transport with m shortcut steps. -/
theorem evenPowerTransport (m x : ℕ) (even : Even x) :
    shortcutStep^[m] (x^m)=(shortcutStep x)^m := by
  obtain ⟨k,hk⟩ := even
  have hx : x=2*k := by omega
  rw [hx,mul_pow,shortcutFork_halvings]
  simp [shortcutStep]

/-- The odd branch admits the centered degree-m power transport with m shortcuts. -/
theorem oddCenteredPowerTransport (m x : ℕ) (odd : Odd x) :
    shortcutStep^[m] (centeredPower m x)=centeredPower m (shortcutStep x) := by
  obtain ⟨k,hk⟩ := odd
  have hx : x=2*k+1 := by omega
  rw [hx]
  have start : centeredPower m (2*k+1)=2^m*((k+1)^m)-1 := by
    unfold centeredPower
    rw [show 2*k+1+1=2*(k+1) by omega,mul_pow]
  have step : shortcutStep (2*k+1)+1=3*(k+1) := by simp [shortcutStep];omega
  rw [start,adaptive_odd_shift m ((k+1)^m) (by positivity)]
  unfold centeredPower
  rw [step,mul_pow]

/-- The quadratic centered transport fails on an actual change to the even branch. -/
theorem centeredQuadraticBranchObstruction :
    shortcutStep^[2] (centeredPower 2 2)=2 ∧
    centeredPower 2 (shortcutStep 2)=3 := by decide +kernel

#print axioms evenPowerTransport
#print axioms oddCenteredPowerTransport
#print axioms centeredQuadraticBranchObstruction
end CollatzConjecture.CollatzPolynomialBranchTransport
