import Collatz.Community.Ledger.B09TwoReturns

/-! Three contracting returns for the second run after exactly two halvings. -/
namespace CollatzConjecture.B09ShortReturns
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 12000

/-- Each constructor except the final merger strictly reduces the argument
when read from the conclusion back to the premise. -/
inductive Chain : ℕ → Prop
  | merger (t : ℕ) : Chain (25+64*t)
  | three (t : ℕ) : Chain (187+243*t) → Chain (1575+2048*t)
  | four (t : ℕ) : Chain (7+9*t) → Chain (98+128*t)
  | five (t : ℕ) : Chain (7+9*t) → Chain (196+256*t)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem merger {g : ℕ} (path : Chain g) : P g ↔ P (9*g-1) := by
  induction path with
  | merger t =>
    rw [show 9*(25+64*t)-1=224+2^6*9*t by omega, nf inv 6 224 9 11 27 t (by decide +kernel)]
    exact nf inv 6 25 1 11 27 t (by decide +kernel)
  | three t _ ih =>
    rw [show 9*(1575+2048*t)-1=14174+2^11*9*t by omega,
        nf inv 11 14174 9 1682 2187 t (by decide +kernel)]
    rw [show 9*(187+243*t)-1=1682+2187*t by omega] at ih
    exact (nf inv 11 1575 1 187 243 t (by decide +kernel)).trans ih
  | four t _ ih =>
    rw [show 9*(98+128*t)-1=881+2^7*9*t by omega,
        nf inv 7 881 9 62 81 t (by decide +kernel)]
    rw [show 9*(7+9*t)-1=62+81*t by omega] at ih
    exact (nf inv 7 98 1 7 9 t (by decide +kernel)).trans ih
  | five t _ ih =>
    rw [show 9*(196+256*t)-1=1763+2^8*9*t by omega,
        nf inv 8 1763 9 62 81 t (by decide +kernel)]
    rw [show 9*(7+9*t)-1=62+81*t by omega] at ih
    exact (nf inv 8 196 1 7 9 t (by decide +kernel)).trans ih

/-- There is no upper bound on the depth or the number of returns. -/
theorem close {j b q g : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (path : Chain g) : Q P (b9 j) := by
  rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at run
  obtain ⟨v,eq,odd⟩ : ∃ v, 3^b*q=4*v+1 ∧ v%2=1 := by
    refine ⟨3^b*q/4, ?_, ?_⟩ <;> omega
  apply (two inv paid scale eq).mpr
  unfold N
  rw [odd_label inv (x:=v) (y:=g) odd (by omega),
      odd_label inv (x:=9*v+2) (y:=9*g-1) (by omega) (by omega)]
  exact merger inv path

#print axioms close
end CollatzConjecture.B09ShortReturns
