import Collatz.Community.Ledger.B09Grammar

/-! At an odd representative n of A the 91-mod-144 part of Paid can
compare n with (n+1)/2. The ternary depth is arbitrary. -/
namespace CollatzConjecture.B09ARay
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem turn (m : ℕ) : P (4*m+1) ↔ P (3*m+1) := by
  rw [odd_label inv (x:=4*m+1) (y:=2*(3*m+1)) (by omega) (by omega),double_label inv]

theorem turnPow (r q : ℕ) : P (4^r*q+1) ↔ P (3^r*q+1) := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' 4,pow_succ 3,mul_assoc,mul_assoc,turn inv,mul_left_comm 3]
    exact ih (3*q)

/-- A single bottom comparison settles the pair at any qualifying depth. -/
theorem ray {H r q : ℕ} (paid : Paid P H)
    (depth : 2≤r) (trit : (4^r*q)%27=1) (fee : 2*(4^r*q)+1<3*H) :
    P (3^r*q+1) ↔ P (3*(3^r*q)+1) := by
  have bit : (4^r*q)%16=0 := by
    obtain ⟨d,hd⟩ : ∃ d, r=2+d := ⟨r-2,by omega⟩
    rw [hd,pow_add,show 4^2=16 by decide,mul_assoc]
    omega
  obtain ⟨c,e⟩ : ∃ c, 3*c=2*(4^r*q)+1 := ⟨(2*(4^r*q)+1)/3,by omega⟩
  have key := paid c (by omega) (Or.inl (by omega)) (by omega)
  rw [odd_label inv (x:=c) (y:=4^r*q+1) (by omega) (by omega),
      show 9*c-1=2*(3*(4^r*q)+1) by omega,double_label inv,
      turnPow inv, mul_left_comm 3, turnPow inv, ←mul_left_comm 3] at key
  exact key

/-- At A the first two odd steps of n=4x-9 reach 9x-19. -/
theorem aDrop {H r q x : ℕ} (paid : Paid P H) (hx : 3≤x)
    (rep : 4*x-9=3^r*q) (depth : 2≤r)
    (trit : (4^r*q)%27=1) (fee : 2*(4^r*q)+1<3*H) :
    P (9*x-19) ↔ P (2*x-4) := by
  have key := ray inv paid depth trit fee (q:=q)
  rw [←rep,show 4*x-9+1=2*(2*x-4) by omega,double_label inv,
      show 3*(4*x-9)+1=2*(6*x-13) by omega,double_label inv,
      odd_label inv (x:=6*x-13) (y:=9*x-19) (by omega) (by omega)] at key
  exact key.symm


/-- Shift the depth once. The odd representative has a second
simple neighbour even when there is only one factor of three. -/
theorem aDropLeft {H s q x : ℕ} (paid : Paid P H) (hx : 3≤x) (ev : x%2=0)
    (rep : 4*x-9=3^s*q) (depth : 1≤ s)
    (trit : (4^(s+1)*q)%27=1) (fee : 2*(4^(s+1)*q)+1<3*H) :
    P (9*x-19) ↔ P (2*x-5) := by
  have key := ray inv paid (by omega : 2≤ s+1) trit fee (q:=q)
  rw [pow_succ' 3,mul_assoc,←rep,
      show 3*(4*x-9)+1=2*(6*x-13) by omega,double_label inv,
      odd_label inv (x:=6*x-13) (y:=9*x-19) (by omega) (by omega),
      show 3*(3*(4*x-9))+1=2*(2*(2*((9*x-20)/2))) by omega,
      double_label inv,double_label inv,double_label inv] at key
  rw [odd_label inv (x:=2*x-5) (y:=3*x-7) (by omega) (by omega),
      odd_label inv (x:=3*x-7) (y:=(9*x-20)/2) (by omega) (by omega)]
  exact key

#print axioms aDrop
#print axioms aDropLeft
end CollatzConjecture.B09ARay
