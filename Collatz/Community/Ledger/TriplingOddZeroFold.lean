import Collatz.Community.Ledger.TriplingCrossClockShift

namespace CollatzConjecture.TriplingOddZeroFold
open Function
open private labels from Collatz.Community.Ledger.TriplingCrossClockSignedFold

private theorem prefix5 {b t : ℕ} (shape : 27*b=1+32*t) : shortcutStep^[5] b=1+t := by
  have bclass : b=19+32*(b/32) := by omega
  have lift := shortcutIterate_add_pow 5 19 (b/32)
  rw [show (2:ℕ)^5=32 by decide,←bclass,show shortcutStep^[5] 19=17 by decide,
    show shortcutSlope 5 19=27 by decide] at lift
  rw [lift]
  omega

/-- At every odd upper clock from seven on, the depth-zero lower cofactor
merges with a power of three times the upper cofactor after one further step. -/
theorem odd_merger {b v : ℕ} (h : ℕ) (hv : Odd v) (shape : 27*b=1+2^(7+2*h)*v) :
    shortcutStep^[7+2*h+1] b = shortcutStep (3^h*v) := by
  have p : 2^(7+2*h)=32*4^(h+1) := by rw [pow_add,pow_mul,pow_succ];ring
  have before := prefix5 (b:=b) (t:=4^(h+1)*v) (by simpa only [p,Nat.mul_assoc] using shape)
  have phase := TriplingCrossClockSignedFold.positiveCycleLift (h+1) v
  have odd : Odd (3^h*v) := ((by decide : Odd (3:ℕ)).pow).mul hv
  have last : shortcutStep (3^(h+1)*v+1) = shortcutStep (3^h*v) := by
    rw [show 3^(h+1)*v+1=3*(3^h*v)+1 by rw [pow_succ];ring]
    have ev : Even (3*(3^h*v)+1) := by
      rw [Nat.even_iff]; have := Nat.odd_iff.mp odd; omega
    simp only [shortcutStep,ite_eq_left ev,ite_eq_right (Nat.not_even_iff_odd.mpr odd)]
  rw [show 7+2*h+1=1+(2*(h+1)+5) by omega,iterate_add_apply,iterate_add_apply,before,
    Nat.add_comm 1,phase,iterate_one,last]

theorem parent_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b v : ℕ} (h : ℕ) (hv : Odd v) (shape : 27*b=1+2^(7+2*h)*v) :
    (P b ↔ P (9*b-1)) ↔ (P (3^h*v) ↔ P v) := by
  have pos : 0<b := by omega
  have fold := (labels hp (odd_merger h hv shape)).trans (hp _).symm
  have upper : P (9*b-1) ↔ P v := by
    have e := triplingUpperHalving_upperLabel hp (d:=3) (h:=0) pos
      (by omega : 2≤7+2*h) (Or.inr rfl) shape
    simpa only [pow_zero,one_mul] using e
  exact iff_congr fold upper

#print axioms odd_merger
#print axioms parent_iff
end CollatzConjecture.TriplingOddZeroFold
