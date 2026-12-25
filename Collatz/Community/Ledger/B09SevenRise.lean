import Collatz.Community.Ledger.B09DescentClock

namespace CollatzConjecture.B09SevenRise
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def v (t : ℕ) := 94487+118098*t
def j (t : ℕ) := 204+256*t

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

private theorem row {t : ℕ} (paid : Paid P (b9 (j t))) (k a m x y z w : ℕ)
    (ok : norm k a m=(x,y) ∧ norm k (9*a-1) (9*m)=(z,w) ∧
       0<a ∧ a<60403474 ∧ 2^k*m≤75497472 ∧
       (a%144=91 ∧ (2^k*m)%144=0 ∨ a%288=82 ∧ (2^k*m)%288=0)) :
    P (x+y*t) ↔ P (z+w*t) := by
  obtain ⟨l,r,p,h,c,d⟩ := ok
  have cheap : a + 2^k*m*t < b9 (j t) := by
    have z1 := Nat.mul_le_mul_right t c
    unfold b9 j
    omega
  have addr : Bottom (a + 2^k*m*t) := by
    rcases d with ⟨e,f⟩|⟨e,f⟩
    · exact Or.inl (test_mod _ _ _ _ _ e f)
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ e f))
  have join := paid _ (by omega) addr cheap
  rw [show 9*(a+2^k*m*t)-1=9*a-1+2^k*(9*m)*t by
    rw [show 2^k*(9*m)*t=9*(2^k*m*t) by ring];omega] at join
  exact (nf inv k a m _ _ t l).symm.trans (join.trans (nf inv k (9*a-1) (9*m) _ _ t r))

theorem transfer {t : ℕ} (paid : Paid P (b9 (j t))) :
    (P (48341+59049*j t) ↔ P (27*v t)) ∧
    (P (v t) ↔ P ((27*v t-1)/2)) ∧ (P (v t) ↔ P 1) := by
  have a := row inv paid 18 50965435 243 11480174 14348907 3826724 4782969 (by decide +kernel)
  have b := row inv paid 15 707851 27 425195 531441 141731 177147 (by decide +kernel)
  have c := row inv paid 17 2831410 27 425195 531441 1275574 1594323 (by decide +kernel)
  have d := row inv paid 8 49771 243 47245 59049 425195 531441 (by decide +kernel)
  have e := row inv paid 15 235954 9 47249 59049 47245 59049 (by decide +kernel)
  have root := nf inv 8 12094337 59049 11480174 14348907 t (by decide +kernel)
  have high := nf inv 1 2551149 1594323 3826724 4782969 t (by decide +kernel)
  have low := nf inv 1 94487 59049 141731 177147 t (by decide +kernel)
  have anchor := nf inv 2 20999 6561 47249 59049 t (by decide +kernel)
  have small := interval inv paid (n:=20999+26244*t) (by omega) (by unfold b9 j;omega)
  unfold j v
  rw [show 48341+59049*(204+256*t)=12094337+2^8*59049*t by omega,
      show 27*(94487+118098*t)=2551149+2^1*1594323*t by omega,
      show (2551149+2^1*1594323*t-1)/2=1275574+1594323*t by omega]
  exact ⟨root.trans (a.trans high.symm),low.trans (b.symm.trans c),
    low.trans (b.symm.trans (d.symm.trans (e.symm.trans (anchor.symm.trans small))))⟩

theorem pair {t : ℕ} (paid : Paid P (b9 (j t))) {h z : ℕ}
    (rise : 27*v t+1=2^(h+1)*z) :
    Q P (b9 (j t)) ↔ (P (3^h*z-1) ↔ P (3*(3^h*z)-1)) := by
  have h1 : 2^h*z=(27*v t+1)/2 := by rw [pow_succ',Nat.mul_assoc] at rise;omega
  obtain ⟨upper,lower,_⟩ := transfer inv paid
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j t)=2^7*v t by unfold v j;omega,
      show 2+(48339+59049*j t)=48341+59049*j t by omega,
      shortcutLabel_two_pow_mul inv,lower,upper,
      show (27*v t-1)/2=2^h*z-1 by omega,show 27*v t=2^(h+1)*z-1 by omega,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv,
      pow_succ',Nat.mul_assoc]

theorem close {t : ℕ} (paid : Paid P (b9 (j t))) {h z : ℕ}
    (rise : 27*v t+1=2^(h+1)*z) (hit : 3^h*z%4=3) : Q P (b9 (j t)) := by
  rw [pair inv paid rise]
  obtain ⟨a,ha⟩ : ∃ a, 3^h*z=4*a+3 := ⟨3^h*z/4,by omega⟩
  rw [ha]
  have meet : shortcutStep (shortcutStep (4*a+3-1)) =
      shortcutStep (shortcutStep (3*(4*a+3)-1)) := by
    rw [show 4*a+3-1=2*(2*a+1) by omega,show 3*(4*a+3)-1=2*(2*(3*a+2)) by omega,
      shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul_add_one]
  exact ((inv _).trans (inv _)).trans ((iff_of_eq (congrArg P meet)).trans
    ((inv _).trans (inv _)).symm)
theorem remaining {t : ℕ} (paid : Paid P (b9 (j t))) {h z a : ℕ}
    (rise : 27*v t+1=2^(h+1)*z) (miss : 3^h*z=4*a+1) :
    Q P (b9 (j t)) ↔ (P 1 ↔ P (9*a+2)) := by
  obtain ⟨_,label,small⟩ := transfer inv paid
  have h1 : 2^h*z=(27*v t+1)/2 := by rw [pow_succ',Nat.mul_assoc] at rise;omega
  have low : P (3^h*z-1) ↔ P 1 := by
    rw [←shortcutLabel_two_pow_mul_sub_one inv,
        show 2^h*z-1=(27*v t-1)/2 by omega,←label,small]
  rw [pair inv paid rise,low,miss,show 3*(4*a+1)-1=2*(2*(3*a)+1) by omega]
  have h2 : P (2*(2*(3*a)+1)) ↔ P (9*a+2) := by
    have r := (inv (2*(2*(3*a)+1))).trans (inv _)
    rw [shortcutStep_two_mul,shortcutStep_two_mul_add_one,
        show 3*(3*a)+2=9*a+2 by omega] at r
    exact r
  rw [h2]

#print axioms transfer
#print axioms remaining
#print axioms close
end CollatzConjecture.B09SevenRise
