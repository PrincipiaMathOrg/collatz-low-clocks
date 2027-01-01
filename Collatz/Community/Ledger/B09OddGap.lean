import Collatz.Community.Ledger.B09RankPeel

namespace CollatzConjecture.B09OddGap
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09RankPeel

def E (P : ℕ → Prop) (y : ℕ) := P (y-1) ↔ P (3*y-1)

def start (k u : ℕ) (odd : Bool) :=
  if odd then 8*(4^k*u)+1 else 4*(4^k*u)+1

def finish (k u : ℕ) (odd : Bool) :=
  if odd then 3^(k+1)*u else 2*(3^(k+1)*u)+1

theorem factor {y : ℕ} (g : 1<y) (o : y%4=1) :
    ∃ k u odd, u%2=1 ∧ y=start k u odd := by
  obtain ⟨d,u,e,b⟩ := B09RankPeel.split ((y-1)/4) (by omega)
  by_cases h : d%2=0
  · refine ⟨d/2,u,false,b,?_⟩
    rw [show 2^d=4^(d/2) by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(d/2)=d by omega]] at e
    change y=4*(4^(d/2)*u)+1
    omega
  refine ⟨d/2,u,true,b,?_⟩
  rw [show 2^d=2*4^(d/2) by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_succ',show 2*(d/2)+1=d by omega],
    mul_assoc] at e
  change y=8*(4^(d/2)*u)+1
  omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem slide (m q : ℕ) : E P (2^m*q) ↔ E P (3^m*q) := by
  unfold E
  rw [mul_left_comm 3 (2^m),shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul_sub_one inv,mul_left_comm 3 (3^m)]

theorem plus (k a : ℕ) : P (4^k*a+1) ↔ P (3^k*a+1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have f : ∀ x, P (4*x+1) ↔ P (3*x+1) := by
      intro x
      exact (odd_label inv (y:=2*(3*x+1)) (by omega) (by omega)).trans (double_label inv _)
    rw [pow_succ' 4,pow_succ 3,mul_assoc,mul_assoc,f,mul_left_comm 3]
    exact ih (3*a)

theorem left (k u : ℕ) (odd : Bool) : P (start k u odd-1) ↔ P u := by
  have a := shortcutLabel_two_pow_mul inv (2*k) u
  rw [pow_mul] at a
  change P (4^k*u) ↔ P u at a
  cases odd
  · change P (4*(4^k*u)+1-1) ↔ P u
    rw [Nat.add_sub_cancel]
    exact (shortcutLabel_two_pow_mul inv 2 _).trans a
  change P (8*(4^k*u)+1-1) ↔ P u
  rw [Nat.add_sub_cancel]
  exact (shortcutLabel_two_pow_mul inv 3 _).trans a

theorem right {k u : ℕ} (odd : Bool) (b : u%2=1) :
    P (3*start k u odd-1) ↔ P (finish k u odd) := by
  cases odd
  · change P (3*(4*(4^k*u)+1)-1) ↔ P (2*(3^(k+1)*u)+1)
    rw [show 3*(4*(4^k*u)+1)-1=2*(4^k*(6*u)+1) by
          rw [mul_left_comm (4^k)];omega,
        double_label inv,plus inv,pow_succ]
    ring_nf
  change P (3*(8*(4^k*u)+1)-1) ↔ P (3^(k+1)*u)
  rw [show 3*(8*(4^k*u)+1)-1=2*(4^(k+1)*(3*u)+1) by
        rw [pow_succ',mul_assoc,mul_left_comm (4^k)];omega,
      double_label inv,plus inv,show 3^(k+1)*(3*u)=3*(3^(k+1)*u) by ring]
  have o : (3^(k+1)*u)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod];simp [b]
  rw [show 3*(3^(k+1)*u)+1=2*((3*(3^(k+1)*u)+1)/2) by omega,double_label inv]
  exact (odd_label inv o (by omega)).symm

theorem normal {m q k u : ℕ} {odd : Bool}
    (eq : 3^m*q=start k u odd) (b : u%2=1) :
    E P (2^m*q) ↔ (P u ↔ P (finish k u odd)) := by
  rw [slide inv,eq]
  exact iff_congr (left inv _ _ _) (right inv odd b)

#print axioms factor
#print axioms slide
#print axioms plus
#print axioms left
#print axioms right
#print axioms normal
end CollatzConjecture.B09OddGap
