import Mathlib

namespace CollatzConjecture.ClockSevenHart
def S (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2

theorem runMinusOne {P : ℕ → Prop} (step : ∀ n, P n ↔ P (S n))
    (a z : ℕ) (hz : 0 < z) : P (2^a*z-1) ↔ P (3^a*z-1) := by
  induction a generalizing z with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ, mul_assoc (2^a) 2 z, mul_assoc (3^a) 3 z]
    have hp : 0 < 2^a*z := by positivity
    have e : S (2^a*(2*z)-1) = 2^a*(3*z)-1 := by
      rw [show 2^a*(2*z)=2*(2^a*z) by ring, show 2^a*(3*z)=3*(2^a*z) by ring]
      unfold S
      split <;> omega
    refine (step _).trans ?_
    rw [e]
    exact ih (3*z) (by omega)

theorem exchangeBranches (r : ℕ) :
    (S (S (4*r)) = r ∧ S (S (12*r+2)) = 9*r+2 ∧ S (S (36*r+8)) = 9*r+2) ∧
    (S (S (4*r+2)) = 3*r+2 ∧ S (S (12*r+8)) = 3*r+2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> unfold S <;> split_ifs <;> omega
end CollatzConjecture.ClockSevenHart
