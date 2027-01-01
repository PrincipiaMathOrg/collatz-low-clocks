import Collatz.Community.Ledger.B09DoubleGap
import Collatz.Community.Ledger.B09DescentCore

/-! Two-halving returns using only the three earlier rows. -/
namespace CollatzConjecture.B09TwoReturns
open AdjacentSmoothTransport B09BottomDescent B09Transfer B09Order B09DoubleGap
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def N (P : ℕ → Prop) (x : ℕ) := (P x ↔ P (9*x+2))
def D (P : ℕ → Prop) (x : ℕ) := (P x ↔ P (3*x-2))
def A (P : ℕ → Prop) (x : ℕ) := (P x ↔ P (x+1))
def R (P : ℕ → Prop) (x : ℕ) := (P x ↔ P (3*x))
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
private theorem funding {j : ℕ} (paid : Paid P (b9 j)) :
    ∃ R, Face R ∧ Below R P (b9 j) := by
  let R : ℕ → ℕ := fun c =>
    if c%288=82 ∨ c%288=244 ∨ c%144=91 then c else b9 j
  have face : Face R := by intro c bot; exact ite_eq_left bot
  refine ⟨R,face,?_⟩
  intro c pos _ earlier
  rw [face (b9 j) (Or.inl (by unfold b9;omega))] at earlier
  by_cases hh : c%288=82 ∨ c%288=244 ∨ c%144=91
  · rw [face _ hh] at earlier
    exact paid _ pos (by unfold Bottom;omega) earlier
  · unfold R at earlier
    rw [ite_eq_right hh] at earlier
    omega

include inv

private theorem pair (u : ℕ) : P (12*u+2) ↔ P (9*u+2) := by
  rw [show 12*u+2=2*(2*(3*u)+1) by omega,double_label inv]
  exact odd_label inv (by omega) (by omega)

theorem two {j b q v : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^b*q=4*v+1) :
    Q P (b9 j) ↔ N P v := by
  have h := (edge0 inv j).mp (paid (g0 j) (by unfold g0;omega)
    (Or.inl (by unfold g0;omega)) (by unfold g0 b9;omega))
  rw [show 145022+177147*j=2^b*(3*q)-1 by
        rw [show 2^b*(3*q)=3*(2^b*q) by ring,←scale];omega,
      shortcutLabel_two_pow_mul_sub_one inv,
      show 3^b*(3*q)-1=12*v+2 by rw [show 3^b*(3*q)=3*(3^b*q) by ring,run];omega,
      pair inv] at h
  rw [nine inv]
  unfold Near N
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega,h,
      shortcutLabel_two_pow_mul_sub_one inv,run,show 4*v+1-1=2^2*v by omega,
      shortcutLabel_two_pow_mul inv]

theorem both {j k q a : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^(k+3)*q) (large : 2≤k) (odd : q%2=1)
    (val : 3^(k+1)*q=4*a+1) (hit : N P a ∨ N P (9*a+2)) : Q P (b9 j) := by
  obtain ⟨W,face,prior⟩ := funding paid
  by_contra bad
  obtain ⟨z,h,_,_,l,r⟩ := double_gap inv face j k q prior bad scale large odd
  rw [show z=a by omega] at l r
  rw [show 81*a+20=9*(9*a+2)+2 by omega] at r
  exact hit.elim l r
theorem cycle (r m : ℕ) : P (4^r*m+1) ↔ P (3^r*m+1) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have first : P (4*(4^r*m)+1) ↔ P (3*(4^r*m)+1) := by
      have h := odd_label inv (x:=4*(4^r*m)+1) (y:=2*(3*(4^r*m)+1)) (by omega) (by omega)
      exact h.trans (double_label inv _)
    rw [pow_succ', Nat.mul_assoc 4,first,
        show 3*(4^r*m)=4^r*(3*m) by ring,ih, pow_succ, Nat.mul_assoc]

theorem shrink (r m : ℕ) : D P (4^r*m+1) ↔ D P (3^r*m+1) := by
  unfold D
  rw [cycle inv,show 3*(4^r*m+1)-2=4^r*(3*m)+1 by
        rw [show 4^r*(3*m)=3*(4^r*m) by ring];omega,
      cycle inv,show 3^r*(3*m)+1=3*(3^r*m+1)-2 by
        rw [show 3^r*(3*m)=3*(3^r*m) by ring];omega]

theorem positive (r m : ℕ) :
    N P (4^(r+5)*m+1) ↔ D P (3^(r+5)*m+1) := by
  have u := shortcutLabel_add_mul_of_eq (k:=10) (r:=11) (y:=1) (c:=4)
    (β:=9216) (γ:=729) (u:=9) inv (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (4^r*m)
  rw [←shrink inv]
  unfold N D
  have v := cycle inv 5 (3*(4^r*m))
  rw [show 9*(4^(r+5)*m+1)+2=11+9216*(4^r*m) by ring,u,
      show 3*(4^(r+5)*m+1)-2=4^5*(3*(4^r*m))+1 by
        rw [show 4^(r+5)*m=1024*(4^r*m) by ring];omega,v,
      show 1+729*(4^r*m)=3^5*(3*(4^r*m))+1 by ring]

theorem output {z : ℕ} (odd : z%2=1) : D P (3*z+1) ↔ R P z := by
  unfold D R
  rw [show 3*(3*z+1)-2=3*(3*z)+1 by omega,
      shortcutLabel_three_mul_add_one inv odd,
      shortcutLabel_three_mul_add_one inv (show (3*z)%2=1 by omega)]

theorem first (r m : ℕ) (odd : m%2=1) :
    N P (4^(r+5)*m+1) ↔ R P (3^(r+4)*m) := by
  rw [positive inv,show 3^(r+5)*m=3*(3^(r+4)*m) by ring]
  apply output inv
  rw [Nat.mul_mod,odd,Nat.pow_mod];simp

theorem next {z h w : ℕ} (run : z+1=2^(h+3)*w) :
    R P z ↔ (P (3*(3^(h+2)*w)-1) ↔ P (3^(h+2)*w-1)) := by
  let t := 2^h*w
  have e : z+1=8*t := by unfold t;rw [run,pow_add];ring
  have u : P (3*z) ↔ P (9*t-1) := by
    have eq : shortcutStep (shortcutStep (shortcutStep (3*z)))=9*t-1 := by
      rw [show 3*z=2*(12*t-2)+1 by omega,shortcutStep_two_mul_add_one,
          show 3*(12*t-2)+2=2*(2*(9*t-1)) by omega,
          shortcutStep_two_mul,shortcutStep_two_mul]
    exact ((inv _).trans ((inv _).trans (inv _))).trans (iff_of_eq (congrArg P eq))
  unfold R
  rw [u, show 9*t=2^h*(9*w) by unfold t;ring,shortcutLabel_two_pow_mul_sub_one inv,
      show z=2^(h+3)*w-1 by omega,shortcutLabel_two_pow_mul_sub_one inv,
      show 3^(h+3)*w=3*(3^(h+2)*w) by ring,
      show 3^h*(9*w)=3^(h+2)*w by ring]

theorem finish {u : ℕ} (ok : u%4=3) : P (3*u-1) ↔ P (u-1) := by
  have eq : shortcutStep (shortcutStep (3*u-1))=shortcutStep (shortcutStep (u-1)) := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    ((iff_of_eq (congrArg P eq)).trans ((inv _).trans (inv _)).symm)

theorem all_depths {j b q r m h w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^b*q=4*(4^(r+5)*m+1)+1)
    (odd : m%2=1) (rise : 3^(r+4)*m+1=2^(h+3)*w)
    (ok : 3^(h+2)*w%4=3) : Q P (b9 j) := by
  rw [two inv paid scale run,first inv r m odd,next inv rise]
  exact finish inv ok

theorem repeat_step {r m h w a : ℕ} (odd : m%2=1)
    (rise : 3^(r+4)*m+1=2^(h+3)*w) (miss : 3^(h+2)*w=4*a+1) :
    N P (4^(r+5)*m+1) ↔ N P a := by
  rw [first inv r m odd,next inv rise,miss,show 3*(4*a+1)-1=12*a+2 by omega,
      pair inv,show 4*a+1-1=2^2*a by omega,shortcutLabel_two_pow_mul inv]
  exact iff_comm

/-- If a comparison fails, one label must differ from two others. -/
def Split (P : ℕ → Prop) (x y z : ℕ) := ¬(P x ↔ P y) ∧ ¬(P x ↔ P z)
def X (P : ℕ → Prop) (x : ℕ) := Split P x (3*x-2) ((x+1)/27)
def Y (P : ℕ → Prop) (x : ℕ) := Split P (3*x-2) x (81*x-55)
def Z (P : ℕ → Prop) (x : ℕ) := Split P x (3*x-2) (x+4)

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem startX (t : ℕ) : Split P (9*(4*t+1)+2) (81*(4*t+1)+20) (4*t+1)
    ↔ X P (81*t+26) := by
  unfold X Split
  have l := nf inv 2 11 9 26 81 t (by decide +kernel)
  have r := nf inv 2 101 81 76 243 t (by decide +kernel)
  have s := nf inv 2 1 1 1 3 t (by decide +kernel)
  rw [show 9*(4*t+1)+2=11+2^2*9*t by omega,l,
    show 81*(4*t+1)+20=101+2^2*81*t by omega,r,show 4*t+1=1+2^2*1*t by omega,s,
    show 81*t+26=26+81*t by omega,show 3*(26+81*t)-2=76+243*t by omega,
    show (26+81*t+1)/27=1+3*t by omega]

theorem startY (t : ℕ) : Split P (9*(4*t+3)+2) (4*t+3) (81*(4*t+3)+20)
    ↔ Y P (9*t+8) := by
  unfold Y Split
  have l := nf inv 2 29 9 22 27 t (by decide +kernel)
  have r := nf inv 2 263 81 593 729 t (by decide +kernel)
  have s := nf inv 2 3 1 8 9 t (by decide +kernel)
  rw [show 9*(4*t+3)+2=29+2^2*9*t by omega,l,
    show 81*(4*t+3)+20=263+2^2*81*t by omega,r,show 4*t+3=3+2^2*1*t by omega,s,
    show 9*t+8=8+9*t by omega,show 3*(8+9*t)-2=22+27*t by omega,
    show 81*(8+9*t)-55=593+729*t by omega]

theorem xy {a : ℕ} (ok : 27 ∣ 8*a+1) : X P (8*a) ↔ Y P ((a+2)/3) := by
  obtain ⟨t,rfl⟩ : ∃ t,a=27*t+10 := ⟨a/27,by omega⟩
  have l := nf inv 3 238 81 269 729 t (by decide +kernel)
  have r := nf inv 3 3 1 4 9 t (by decide +kernel)
  unfold X Y Split
  rw [show 8*(27*t+10)=2^3*(27*t+10) by omega,shortcutLabel_two_pow_mul inv,
    show 3*(2^3*(27*t+10))-2=238+2^3*81*t by omega,l,
    show (2^3*(27*t+10)+1)/27=3+2^3*1*t by omega,r,
    show (27*t+10+2)/3=4+9*t by omega,show 3*(4+9*t)-2=27*t+10 by omega,
    show 81*(4+9*t)-55=269+729*t by omega,and_comm]

theorem yz (t : ℕ) : Y P (8*t+7) ↔ Z P (27*t+22) := by
  have l := nf inv 3 19 3 22 27 t (by decide +kernel)
  have r := nf inv 3 7 1 26 27 t (by decide +kernel)
  unfold Y Z Split
  rw [show 3*(8*t+7)-2=19+2^3*3*t by omega,l,
    show 81*(8*t+7)-55=2^3*(81*t+64) by omega,shortcutLabel_two_pow_mul inv,
    show 8*t+7=7+2^3*1*t by omega,r,
    show 27*t+22=22+27*t by omega,show 3*(22+27*t)-2=81*t+64 by omega,
    show 22+27*t+4=26+27*t by omega,and_comm]

#print axioms all_depths
#print axioms repeat_step
#print axioms both
#print axioms xy
#print axioms yz
end CollatzConjecture.B09TwoReturns
