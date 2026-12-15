import Collatz.Community.Ledger.CommonRankNegativeCentre

namespace CollatzConjecture.CommonPositivePredecessors
open Function
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre

/-- Two five-step positive return words have the same ternary factor. -/
theorem heads {B m : ℕ} (eq : 32*B=3*m+5) :
    shortcutStep^[5] (m-1)=B ∧ shortcutStep^[5] (9*m-1)=9*B-1 := by
  let q:=B/3
  have hf : B=1+3*q := by dsimp [q];omega
  have e : m-1=8+2^5*q := by omega
  have f : 9*m-1=16+2^5*(2+9*q) := by omega
  rw [e,f,shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[5] 8=1 by decide,show shortcutSlope 5 8=3 by decide,
      show shortcutStep^[5] 16=2 by decide,show shortcutSlope 5 16=3 by decide]
  omega

/-- When 32B−5=3^(k+1)v, both original arms have explicit positive
predecessors. Their sizes differ by a factor of four before subtracting one. -/
theorem returns {B k v : ℕ} (eq : 32*B=3^(k+1)*v+5) (pv : 0<v) :
    shortcutStep^[k+5] (2^k*v-1)=B ∧
    shortcutStep^[(k+2)+5] (2^(k+2)*v-1)=9*B-1 := by
  have form : 32*B=3*(3^k*v)+5 := by simpa only [pow_succ,mul_right_comm,mul_comm,mul_left_comm,mul_assoc] using eq
  obtain ⟨lo,hi⟩:=heads form
  rw [show k+5=5+k by omega,show k+2+5=5+(k+2) by omega,
      iterate_add_apply,iterate_add_apply,run k v pv,run (k+2) v pv]
  refine ⟨lo,?_⟩
  rw [show (3:ℕ)^(k+2)*v=9*(3^k*v) by rw [pow_add];ring]
  exact hi

#print axioms heads
#print axioms returns
end CollatzConjecture.CommonPositivePredecessors
