import Collatz.Community.Ledger.B09ThirdClock

/-! A terminal comparison for a run of three-step returns.
Only two earlier addresses are required, independently of the initial depth. -/
namespace CollatzConjecture.B09EndRun
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem end_run {B y : ℕ} (paid : Paid P B) (pos : 0<y)
    (trit : 3^9 ∣ 5*y-1) (cost : 959*y ≤ B) : Q P y := by
  obtain ⟨m,hm⟩ := trit
  norm_num at hm
  obtain ⟨t,rfl⟩ : ∃ t, y=11810+19683*t := ⟨y/19683,by omega⟩
  have l := paid (11324692+18874368*t) (by omega) (by unfold Bottom;omega) (by omega)
  have r := paid (9555220+15925248*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 9*(11324692+18874368*t)-1=101922227+2^21*81*t by omega,
      show 11324692+18874368*t=11324692+2^21*9*t by omega,
      nf inv 21 11324692 9 956609 1594323 t (by decide +kernel),
      nf inv 21 101922227 81 11810 19683 t (by decide +kernel)] at l
  rw [show 9*(9555220+15925248*t)-1=85996979+2^16*2187*t by omega,
      show 9555220+15925248*t=9555220+2^16*243*t by omega,
      nf inv 16 9555220 243 956609 1594323 t (by decide +kernel),
      nf inv 16 85996979 2187 106289 177147 t (by decide +kernel)] at r
  rw [show 9*(11810+19683*t)-1=106289+177147*t by omega]
  exact l.symm.trans r

/-- Binary divisibility at entry becomes ternary divisibility at exit.
A pre-existing power of three counts toward the threshold. -/
theorem close {B g n d : ℕ} (paid : Paid P B) (pos : 0<g)
    (old : 3^d ∣ 5*g-1) (run : 8^n ∣ 5*g-1) (enough : 9 ≤ n+d)
    (cost : 959*(3^n*(5*g-1)+8^n) ≤ 8^n*(5*B)) : Q P g := by
  obtain ⟨y,py,eq,rel⟩ := B09ThirdClock.chain inv pos run
  apply rel.mpr
  apply end_run inv paid py
  · have cop : Nat.Coprime (3^9) (8^n) := (Nat.Coprime.pow_left 9 ((show Nat.Coprime 3 8 by decide).pow_right n))
    apply cop.dvd_of_dvd_mul_left
    rw [eq]
    apply dvd_trans (pow_dvd_pow 3 enough)
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ old
  · rw [←eq,←Nat.mul_add_one,show 5*y-1+1=5*y by omega] at cost
    exact le_of_mul_le_mul_left (a:=8^n*5) (by
      calc
        8^n*5*(959*y) = 959*(8^n*(5*y)) := by ring
        _ ≤ 8^n*(5*B) := cost
        _ = 8^n*5*B := by ring) (by positivity)
#print axioms close
end CollatzConjecture.B09EndRun
