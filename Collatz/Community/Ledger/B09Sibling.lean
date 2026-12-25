import Collatz.Community.Ledger.B09TwoReturns

/-! A short self-return for the comparison at g, and a single earlier address
for fourteen low binary digits. Only the three earlier rows are used. -/
namespace CollatzConjecture.B09Sibling
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

/-- Whenever a previous return ends at 7 mod 9 and the three-step return is available,
one earlier comparison gives the freedom to continue from either of two new arguments. -/
theorem switch {B y w : ℕ} (paid : Paid P B) (trit : y%9=7)
    (run : 3*y+1=8*w) (cost : 4*y<B) :
    (Q P y ↔ Q P w) ∧ (Q P y ↔ Q P (9*w-1)) := by
  obtain ⟨t,h₁,h₂⟩ : ∃ t, y=61+72*t ∧ w=23+27*t := by
    exact ⟨y/72,by omega,by omega⟩
  subst y w
  have e := paid (244+288*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 244+288*t=2^2*(61+72*t) by omega,
      show 9*(2^2*(61+72*t))-1=2195+2^5*81*t by omega,
      shortcutLabel_two_pow_mul inv 2,
      nf inv 5 2195 81 1853 2187 t (by decide +kernel)] at e
  rw [show 9*(61+72*t)-1=548+2^3*81*t by omega,
      show 61+72*t=61+2^3*9*t by omega, nf inv 3 61 9 23 27 t (by decide +kernel),
      nf inv 3 548 81 206 243 t (by decide +kernel),
      show 9*(23+27*t)-1=206+243*t by omega,
      show 9*(206+243*t)-1=1853+2187*t by omega]
  rw [show 61+72*t=61+2^3*9*t by omega,nf inv 3 61 9 23 27 t (by decide +kernel)] at e
  exact ⟨Iff.rfl, ⟨fun a => a.symm.trans e,fun a => e.trans a.symm⟩⟩

theorem finish {B y : ℕ} (paid : Paid P B) (trit : y%9=7)
    (res : y%72=61) (cost : 4*y<B)
    (hit : Q P ((3*y+1)/8) ∨ Q P ((27*y+1)/8)) : Q P y := by
  have r : 3*y+1=8*((3*y+1)/8) := by omega
  have h := switch inv paid trit r cost
  rw [show (27*y+1)/8=9*((3*y+1)/8)-1 by omega] at hit
  exact hit.elim h.1.mpr h.2.mpr

theorem switchN {B y : ℕ} (paid : Paid P B)
    (res : y%27=25) (cost : 64*y≤3*B) :
    Q P y ↔ N P (shortcutStep (9*y-1)) := by
  obtain ⟨t,e⟩ : ∃ t, y=25+27*t := ⟨y/27,by omega⟩
  subst y
  have a := paid (532+576*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 9*(532+576*t)-1=4787+2^6*81*t by omega,
      show 532+576*t=532+2^6*9*t by omega,
      nf inv 6 532 9 25 27 t (by decide +kernel),
      nf inv 6 4787 81 2020 2187 t (by decide +kernel),
      show 2020+2187*t=9*(9*(25+27*t)-1)+4 by omega] at a
  have aux (x : ℕ) : shortcutStep (9*x+4)=9*shortcutStep x+2 := by
    rcases show x%2=0 ∨ x%2=1 by omega with hx|hx
    · rw [shortcutStep_of_mod_two_eq_zero (by omega),shortcutStep_of_mod_two_eq_zero hx];omega
    · rw [shortcutStep_of_mod_two_eq_one (by omega),shortcutStep_of_mod_two_eq_one hx];omega
  unfold N
  rw [a, inv (9*(9*(25+27*t)-1)+4), aux, inv (9*(25+27*t)-1)]
  exact iff_comm

theorem even_three {B t : ℕ} (paid : Paid P B)
    (even : (187+243*t)%2=0) (cost : 21268+27648*t<B) : Q P (187+243*t) := by
  have a := paid (21268+27648*t) (by omega) (by unfold Bottom;omega) cost
  unfold Q at *
  rw [show 9*(21268+27648*t)-1=191411+2^10*243*t by omega,
      show 21268+27648*t=21268+2^10*27*t by omega,
      nf inv 10 21268 27 187 243 t (by decide +kernel),
      nf inv 10 191411 243 5047 6561 t (by decide +kernel),
      show 5047+6561*t=3*(9*(187+243*t)-1)+1 by omega] at a
  exact a.trans (shortcutLabel_three_mul_add_one inv (by omega)).symm

theorem four_class {B t : ℕ} (paid : Paid P B) (cost : 112852+1179648*t<B) :
    Q P (124+1296*t) := by
  have a := paid (112852+1179648*t) (by omega) (by unfold Bottom;omega) cost
  unfold Q at *
  rw [show 9*(112852+1179648*t)-1=1015667+2^17*81*t by omega,
      show 112852+1179648*t=112852+2^13*144*t by omega,
      nf inv 13 112852 144 124 1296 t (by decide +kernel),
      nf inv 17 1015667 81 1883 19683 t (by decide +kernel)] at a
  rw [show 9*(124+1296*t)-1=1115+2^4*729*t by omega,
      nf inv 4 1115 729 1883 19683 t (by decide +kernel)]
  exact a

#print axioms four_class
#print axioms switch
#print axioms switchN
#print axioms even_three
end CollatzConjecture.B09Sibling
