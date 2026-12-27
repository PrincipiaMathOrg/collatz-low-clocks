import Collatz.Community.Ledger.Row314Receiver6857CrestKernel

namespace CollatzConjecture.HeightOneThreeOddLabels
open Row314Receiver6857CrestKernel (trough)

/-- Among consecutive three-powers of a positive input minus one, the
middle label agrees with one of its neighbors, at an unbounded physical clock. -/
theorem either_neighbor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {u : ℕ} (pos : 0<u) :
    (P (u-1) ↔ P (3*u-1)) ∨ (P (3*u-1) ↔ P (9*u-1)) := by
  obtain ⟨d,t,odd,h⟩:=Nat.exists_eq_two_pow_mul_odd (show u≠0 by omega)
  have positive : 0<t := by rcases odd with ⟨k,e⟩;omega
  by_cases good : 3^d*t%4=3
  · left
    have eq : u-1+1=2^d*t := by omega
    have same := trough inv positive eq good
    rwa [show 3*(u-1)+2=3*u-1 by omega] at same
  · right
    have o : Odd (3^d*t) := ((by decide : Odd (3:ℕ)).pow).mul odd
    have other : (3^d*(3*t))%4=3 := by
      rw [show 3^d*(3*t)=3*(3^d*t) by ring]
      rcases o with ⟨j,e⟩;omega
    have seq : 3*u-1+1=2^d*(3*t) := by
      rw [show 3*u-1+1=3*u by omega,h];ring
    have same := trough inv (by omega : 0<3*t) seq other
    rwa [show 3*(3*u-1)+2=9*u-1 by omega] at same

/-- Paying the outer two original labels therefore pays both successive comparisons. -/
theorem of_ends {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {u : ℕ} (pos : 0<u)
    (outer : P (u-1) ↔ P (9*u-1)) :
    (P (u-1) ↔ P (3*u-1)) ∧ (P (3*u-1) ↔ P (9*u-1)) := by
  rcases either_neighbor inv pos with left|right
  · exact ⟨left,left.symm.trans outer⟩
  · exact ⟨outer.trans right.symm,right⟩

#print axioms either_neighbor
#print axioms of_ends
end CollatzConjecture.HeightOneThreeOddLabels
