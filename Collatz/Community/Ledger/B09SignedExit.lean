import Collatz.Community.Ledger.B09OddReturn

/-! A family of returns through arbitrarily many negative ranks.
Each exit uses one earlier comparison. -/
namespace CollatzConjecture.B09SignedExit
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

private def gap (P : ℕ → Prop) (a : ℕ) := (P (4*a-7) ↔ P (4*a-10))

private theorem loop (h a : ℕ) (ha : 0<a) :
    gap P (8^h*a) ↔ gap P (9^h*a) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    rw [show 8^h*(9*a)=9*(8^h*a) by ring]
    have pos : 0<8^h*a := by positivity
    obtain ⟨t,ht⟩ : ∃ t, 8^h*a=t+1 := ⟨8^h*a-1,by omega⟩
    rw [ht]
    unfold gap
    rw [show 4*(8*(t+1))-7=25+2^3*1*(4*t) by omega,
        show 4*(8*(t+1))-10=22+2^3*1*(4*t) by omega,
        nf inv 3 25 1 29 9 (4*t) (by decide +kernel),
        nf inv 3 22 1 26 9 (4*t) (by decide +kernel),
        show 4*(9*(t+1))-7=29+9*(4*t) by omega,
        show 4*(9*(t+1))-10=26+9*(4*t) by omega]

theorem pulse {h a g w : ℕ} (entry : 9*g+25=256*(8^h*a))
    (out : 8*w+5=81*(9^h*a)) : Q P g ↔ Q P w := by
  have ha : 0<a := by by_contra! he; rw [show a=0 by omega,mul_zero] at out;omega
  refine Iff.trans ?_ ((loop inv h (27*a) (by omega)).trans ?_)
  · obtain ⟨t,ht⟩ : ∃ t, g=47+64*t := ⟨g/64,by omega⟩
    unfold gap Q
    rw [ht,show 9*(47+64*t)-1=422+2^6*9*t by omega,
        show 47+64*t=47+2^6*1*t by omega,
        nf inv 6 47 1 182 243 t (by decide +kernel),
        nf inv 6 422 9 179 243 t (by decide +kernel),
        show 8^h*(27*a)=27*(8^h*a) by ring,
        show 4*(27*(8^h*a))-7=182+243*t by omega,
        show 4*(27*(8^h*a))-10=179+243*t by omega]
  · rw [show 9^h*(27*a)=27*(9^h*a) by ring]
    obtain ⟨t,ht,hw⟩ : ∃ t, 27*(9^h*a)=8*t+7 ∧ w=2+3*t :=
      ⟨w/3,by omega,by omega⟩
    unfold gap Q
    rw [ht,hw,show 4*(8*t+7)-7=21+2^5*1*t by omega,
        show 4*(8*t+7)-10=18+2^5*1*t by omega,
        nf inv 5 21 1 2 3 t (by decide +kernel),
        nf inv 5 18 1 17 27 t (by decide +kernel),
        show 9*(2+3*t)-1=17+27*t by omega]

theorem double {B w : ℕ} (paid : Paid P B) (trit : 9 ∣ 8*w+5)
    (res : w%16=10) (cost : 2*w<B) : Q P w := by
  obtain ⟨t,rfl⟩ : ∃ t, w=122+144*t := ⟨w/144,by omega⟩
  have p := paid (244+288*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 9*(244+288*t)-1=2195+2^5*81*t by omega,
      nf inv 5 2195 81 1853 2187 t (by decide +kernel),
      show 244+288*t=244+2^5*9*t by omega,
      nf inv 5 244 9 23 27 t (by decide +kernel)] at p
  rw [show 9*(122+144*t)-1=1097+2^4*81*t by omega,
      nf inv 4 1097 81 1853 2187 t (by decide +kernel),
      show 122+144*t=122+2^4*9*t by omega,
      nf inv 4 122 9 23 27 t (by decide +kernel)]
  exact p

theorem short {B w : ℕ} (paid : Paid P B) (trit : 81 ∣ 8*w+5)
    (res : w%256=229) (cost : 3*w+1<16*B) : Q P w := by
  obtain ⟨t,rfl⟩ : ∃ t, w=15845+20736*t := ⟨w/20736,by omega⟩
  have p := paid (2971+3888*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 9*(2971+3888*t)-1=26738+2^4*2187*t by omega,
      nf inv 4 26738 2187 15041 19683 t (by decide +kernel),
      show 2971+3888*t=2971+2^4*243*t by omega,
      nf inv 4 2971 243 5015 6561 t (by decide +kernel)] at p
  rw [show 9*(15845+20736*t)-1=142604+2^8*729*t by omega,
      nf inv 8 142604 729 15041 19683 t (by decide +kernel),
      show 15845+20736*t=15845+2^8*81*t by omega,
      nf inv 8 15845 81 5015 6561 t (by decide +kernel)]
  exact p

theorem cross {B w : ℕ} (paid : Paid P B) (trit : 243 ∣ 8*w+5)
    (res : w%1048576=838861) (cost : 8*w≤27*B) : Q P w := by
  obtain ⟨t,rfl⟩ : ∃ t, w=212651213+254803968*t := ⟨w/254803968,by omega⟩
  have p := paid (63007732+75497472*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 9*(63007732+75497472*t)-1=567069587+2^23*81*t by omega,
      nf inv 23 567069587 81 443524 531441 t (by decide +kernel),
      show 63007732+75497472*t=63007732+2^23*9*t by omega,
      nf inv 23 63007732 9 1330571 1594323 t (by decide +kernel)] at p
  rw [show 9*(212651213+254803968*t)-1=1913860916+2^20*2187*t by omega,
      nf inv 20 1913860916 2187 1330571 1594323 t (by decide +kernel),
      show 212651213+254803968*t=212651213+2^20*243*t by omega,
      nf inv 20 212651213 243 443524 531441 t (by decide +kernel)]
  exact p.symm

theorem ninth {B w : ℕ} (paid : Paid P B) (trit : 81 ∣ 8*w+5)
    (res : w%8388608=5033165) (cost : w≤9*B) : Q P w := by
  obtain ⟨t,rfl⟩ : ∃ t, w=382520525+679477248*t := ⟨w/679477248,by omega⟩
  have p := paid (42502258+75497472*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 9*(42502258+75497472*t)-1=382520321+2^23*81*t by omega,
      nf inv 23 382520321 81 897545 1594323 t (by decide +kernel),
      show 42502258+75497472*t=42502258+2^23*9*t by omega,
      nf inv 23 42502258 9 299182 531441 t (by decide +kernel)] at p
  rw [show 9*(382520525+679477248*t)-1=3442684724+2^23*729*t by omega,
      nf inv 23 3442684724 729 897545 1594323 t (by decide +kernel),
      show 382520525+679477248*t=382520525+2^23*81*t by omega,
      nf inv 23 382520525 81 299182 531441 t (by decide +kernel)]
  exact p

theorem close {h a g w j b q : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^(h+1)*a)) (out : 8*w+5=81*(9^(h+1)*a))
    (exit : (w%16=10 ∧ 2*w<b9 j) ∨
      (w%256=229 ∧ 3*w+1<16*b9 j) ∨
      (2^20 ∣ 5*w-1 ∧ 8*w≤27*b9 j) ∨
      (2^23 ∣ 5*w-1 ∧ w≤9*b9 j)) : Q P (b9 j) := by
  rw [B09OddReturn.at_depth inv paid scale run, pulse inv entry out]
  rw [pow_succ,show 9^h*9*a=9*(9^h*a) by ring] at out
  rcases exit with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
  · exact double inv paid (by omega) r s
  · exact short inv paid (by omega) r s
  · exact cross inv paid (by omega) (by omega) s
  · exact ninth inv paid (by omega) (by omega) s
#print axioms close
#print axioms pulse
end CollatzConjecture.B09SignedExit
