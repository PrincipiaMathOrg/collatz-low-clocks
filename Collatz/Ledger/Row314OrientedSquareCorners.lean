import Collatz.Ledger.Row314RationalOrbitSquare
import Collatz.Ledger.Row314BatchRationalSquareBudget

namespace CollatzConjecture.Row314OrientedSquareCorners

open Row314RationalOrbitSquare (Contacts)
open Row314SmallerTransfers (Meets)
open Row314BatchRationalDiscount (cap)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

private theorem reverse_meet {x y : ℕ} (hit : Meets x y) : Meets y x := by
  obtain ⟨i,j,eq⟩ := hit
  exact ⟨j,i,eq.symm⟩

private theorem horizontal {x c e f : ℕ} (sq : Contacts x c e f) : Contacts c x f e :=
  ⟨reverse_meet sq.xc,sq.cf,sq.xe,reverse_meet sq.ef⟩

private theorem vertical {x c e f : ℕ} (sq : Contacts x c e f) : Contacts e f x c :=
  ⟨sq.ef,reverse_meet sq.xe,reverse_meet sq.cf,sq.xc⟩

/-- Use the larger factor on each axis at the caller. This permits either
    one, both, or neither of the rational returns to run backwards. -/
theorem orient {F : ℕ → ℕ → ℕ} {a b c e : ℕ}
    (sq : Contacts (F a c) (F b c) (F a e) (F b e)) :
    Contacts (F (max a b) (max c e)) (F (min a b) (max c e))
      (F (max a b) (min c e)) (F (min a b) (min c e)) := by
  rcases le_total a b with h | h <;> rcases le_total c e with k | k
  · simpa only [max_eq_right h,min_eq_left h,max_eq_right k,min_eq_left k] using vertical (horizontal sq)
  · simpa only [max_eq_right h,min_eq_left h,max_eq_left k,min_eq_right k] using horizontal sq
  · simpa only [max_eq_left h,min_eq_right h,max_eq_right k,min_eq_left k] using vertical sq
  · simpa only [max_eq_left h,min_eq_right h,max_eq_left k,min_eq_right k] using sq

theorem margins {h a b c e : ℕ} (hp : 0<h) (ap : 0<a) (cp : 0<c)
    (left : cap*b<a) (right : cap*e<c) :
    cap*(h*b*c)<h*a*c ∧ cap*(h*a*e)<h*a*c ∧ cap*(h*b*e)<h*a*c := by
  have aa := Nat.mul_lt_mul_of_pos_right left (Nat.mul_pos hp cp)
  have bb := Nat.mul_lt_mul_of_pos_right right (Nat.mul_pos hp ap)
  have ec : e≤c := (Nat.le_mul_of_pos_left _ (by decide : 0<cap)).trans right.le
  have cc : cap*(h*b*e)≤cap*(h*b*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ec)
  have first : cap*(h*b*c)<h*a*c := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using aa
  exact ⟨first,by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bb,cc.trans_lt first⟩

#print axioms orient
#print axioms margins
end CollatzConjecture.Row314OrientedSquareCorners
