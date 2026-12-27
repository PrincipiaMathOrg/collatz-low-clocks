import Collatz.Community.Ledger.WalletSuffixLower
import Collatz.Community.Ledger.Lower16DoublePurchase
import Collatz.Ledger.SignedFiveAdaptive
namespace CollatzConjecture.WalletUpperSharpSpine
open WalletSuffixLower (b)
open WalletSuffixKernel (M)
open OriginalEveryH1Clock (lower higher)
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 16000
set_option maxRecDepth 22000
def R : ℕ:=10405
def Head (h q w : ℕ):=104+729*q=2^h*w
private theorem cycle (j : ℕ) : shortcutStep^[2*j] 1=1 ∧ shortcutSlope (2*j) 1=3^j :=by
  induction j with
  | zero=>simp [shortcutSlope]
  | succ j ih=>
    constructor
    · rw [show 2*(j+1)=2+2*j by omega,Function.iterate_add_apply,ih.1]
      decide +kernel
    · rw [show 2*(j+1)=2+2*j by omega,shortcutSlope_add,
        show shortcutStep^[2] 1=1 by decide +kernel,show shortcutSlope 2 1=3 by decide +kernel,ih.2,pow_succ]
      ring
private theorem anchor : shortcutStep^[R] 3=1 ∧ shortcutSlope R 3=3^5202 :=by
  have c:=cycle 5200
  constructor
  · change shortcutStep^[2*5200+5] 3=1
    rw [Function.iterate_add_apply,show shortcutStep^[5] 3=1 by decide +kernel,c.1]
  · change shortcutSlope (5+2*5200) 3=3^5202
    rw [shortcutSlope_add,show shortcutStep^[5] 3=1 by decide +kernel,
      show shortcutSlope 5 3=9 by decide +kernel,c.2]
    decide +kernel
theorem lower_fit {h q w : ℕ} (deep : R≤h) (head : Head h q w) :
    0<shortcutStep^[R+6] (b q) ∧ M*shortcutStep^[R+6] (b q)<b q :=by
  obtain ⟨g,eg⟩:=Nat.exists_eq_add_of_le deep
  let x:=2^g*w
  have shape : 104+729*q=2^R*x :=by rw [Head,eg,pow_add] at head;dsimp [x];simpa only [Nat.mul_assoc] using head
  have xp : 0<x :=by by_contra! z;rw [show x=0 by omega,Nat.mul_zero] at shape;omega
  have form : lower q=3+2^R*x :=by unfold lower;omega
  have bound : 3*(2^R*x)≤4*b q :=by rw [←shape];unfold b;omega
  have value : shortcutStep^[R+6] (b q)=1+3^5202*x :=by
    rw [Function.iterate_add_apply,show shortcutStep^[6] (b q)=lower q from (OriginalEveryH1Clock.six q).1,
      form,shortcutIterate_add_pow,anchor.1,anchor.2]
  rw [value]
  refine ⟨by omega,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=4)
  have coeff : 4*M*(1+3^5202)<3*2^R :=by decide +kernel
  calc
    _ ≤ 4*M*((1+3^5202)*x) :=by
      rw [←Nat.mul_assoc,Nat.add_mul,Nat.one_mul];exact Nat.mul_le_mul_left _ (by omega)
    _ = (4*M*(1+3^5202))*x :=by ring
    _ < (3*2^R)*x :=Nat.mul_lt_mul_of_pos_right coeff xp
    _ = _ :=by ring
    _ ≤ _ :=bound
theorem upper_form {h q w : ℕ} (head : Head h q w) : shortcutStep^[h+6] (9*b q-1)=9*3^h*w-1 :=by
  have wp : 0<w :=by by_contra! z;unfold Head at head;rw [show w=0 by omega,Nat.mul_zero] at head;omega
  have form : higher q=2^h*(9*w)-1 :=by unfold higher;rw [show 2^h*(9*w)=9*(2^h*w) by ring,←head];omega
  rw [Function.iterate_add_apply,show shortcutStep^[6] (9*b q-1)=higher q from (OriginalEveryH1Clock.six q).2,
    form,signedFive_adaptive_odd_run _ _ (by omega : 0<9*w)]
  congr 1;ring
#print axioms lower_fit
#print axioms upper_form
end CollatzConjecture.WalletUpperSharpSpine
