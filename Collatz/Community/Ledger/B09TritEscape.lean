import Collatz.Community.Ledger.B09Shallow
import Collatz.Community.Ledger.B09DescentClock

/-! Transfer from every short signed expansion back to an odd-run predecessor.
The first criterion works for arbitrarily many trailing ones after the expansion.
The price estimate is independent of the binary suffix. -/
namespace CollatzConjecture.B09TritEscape
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

private theorem loop (h a : ℕ) (ha : 0<a) :
    P (4*(8^h*a)-7) ↔ P (4*(9^h*a)-7) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    rw [show 8^h*(9*a)=9*(8^h*a) by ring]
    have pos : 0<8^h*a := by positivity
    obtain ⟨t,ht⟩ : ∃ t, 8^h*a=t+1 := ⟨8^h*a-1,by omega⟩
    rw [ht,show 4*(8*(t+1))-7=25+2^3*1*(4*t) by omega,
        nf inv 3 25 1 29 9 (4*t) (by decide +kernel),
        show 4*(9*(t+1))-7=29+9*(4*t) by omega]

theorem left {h a g w : ℕ} (entry : 9*g+25=256*(8^h*a))
    (out : 8*w+5=81*(9^h*a)) : P g ↔ P w := by
  have ha : 0<a := by by_contra! he; rw [show a=0 by omega,mul_zero] at out;omega
  refine Iff.trans ?_ ((loop inv h (27*a) (by omega)).trans ?_)
  · obtain ⟨t,ht⟩ : ∃ t, g=47+64*t := ⟨g/64,by omega⟩
    rw [ht,show 47+64*t=47+2^6*1*t by omega,
        nf inv 6 47 1 182 243 t (by decide +kernel),
        show 8^h*(27*a)=27*(8^h*a) by ring,
        show 4*(27*(8^h*a))-7=182+243*t by omega]
  · rw [show 9^h*(27*a)=27*(9^h*a) by ring]
    obtain ⟨t,ht,hw⟩ : ∃ t, 27*(9^h*a)=8*t+7 ∧ w=2+3*t :=
      ⟨w/3,by omega,by omega⟩
    rw [ht,hw,show 4*(8*t+7)-7=21+2^5*1*t by omega,
        nf inv 5 21 1 2 3 t (by decide +kernel)]

theorem first_arm {j b q g : ℕ}
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g) :
    Q P (b9 j) ↔ (P g ↔ P (48341+59049*j)) := by
  rw [nine inv]
  unfold Near
  rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at run
  obtain ⟨v,e,odd⟩ : ∃ v, 3^b*q=4*v+1 ∧ v%2=1 :=
    ⟨3^b*q/4,by omega,by omega⟩
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega,
      shortcutLabel_two_pow_mul_sub_one inv, e,show 4*v+1-1=2^2*v by omega,
      shortcutLabel_two_pow_mul inv,odd_label inv (x:=v) (y:=g) odd (by omega)]

/-- The terminal comparison after passing to the new predecessor. -/
theorem post {w k u a d : ℕ} (out : 8*w+5=3^d*a) (suffix : w+1=2^k*u) :
    (P w ↔ P (2^d*a-1)) ↔ (P (3^k*u-1) ↔ P (3*(3^k*u)-1)) := by
  rw [shortcutLabel_two_pow_mul_sub_one inv,←out,show 8*w+5-1=2^2*(2*w+1) by omega,
      shortcutLabel_two_pow_mul inv,
      show 2*w+1=2^(k+1)*u-1 by rw [pow_succ',Nat.mul_assoc];omega,
      show w=2^k*u-1 by omega,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul_sub_one inv,pow_succ',Nat.mul_assoc]

theorem hit {w k u a d : ℕ} (out : 8*w+5=3^d*a) (suffix : w+1=2^k*u)
    (res : 3^k*u%4=3) : P w ↔ P (2^d*a-1) :=
  (post inv out suffix).mpr (finish inv res).symm

omit inv in
theorem budget {j b q h g a d e : ℕ} (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^h*a))
    (split : d+e=2*h+4) (enough : 87*3^b ≤ 2^(h+e)*2^b) :
    2048*(2^d*a-1)<b9 j := by
  have ha : 0<a := by by_contra! he; rw [show a=0 by omega,mul_zero] at entry;omega
  have ht : 0<2^d*a := by positivity
  have identity : 2^(h+e)*(2048*(2^d*a))=432*(3^b*q)+3344 := by
    calc
      _ = 128*(256*(8^h*a)) := by
        rw [show 2^(h+e)*(2048*(2^d*a))=2048*(2^(h+(d+e))*a) by rw [pow_add,pow_add,pow_add]; ring,
            split,show (8:ℕ)^h=2^h*2^h*2^h by rw [←mul_pow,←mul_pow];norm_num,
            pow_add,pow_add,pow_mul'];ring
      _ = 432*(3^b*q)+3344 := by
        rw [←entry];rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at run;omega
  have aux : 87*(3^b*q) ≤ 2^(h+e)*(48341+59049*j) := by
    rw [scale,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right q enough
  have big : 87 ≤ 2^(h+e) := by
    have mul := (Nat.mul_le_mul_left 87 (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) b)).trans enough
    exact le_of_mul_le_mul_right mul (by positivity)
  have exactH : 432*(48341+59049*j)+3344<87*b9 j := by unfold b9;omega
  have hpos : 0<2^(h+e) := by positivity
  have high := Nat.mul_lt_mul_of_pos_left exactH hpos
  rw [show 2^(h+e)*(432*(48341+59049*j)+3344)=432*(2^(h+e)*(48341+59049*j))+3344*2^(h+e) by ring,
    show 2^(h+e)*(87*b9 j)=87*(2^(h+e)*b9 j) by ring] at high
  have hlt : 2048*(2^d*a)<b9 j := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(h+e)))
    omega
  omega

theorem close {j b q h g a w k u : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*a)) (out : 8*w+5=81*(9^h*a))
    (high : 6≤b) (enough : 87*3^b ≤ 2^h*2^b)
    (suffix : w+1=2^k*u) (res : 3^k*u%4=3) : Q P (b9 j) := by
  have ht : 8*w+5=3^(2*h+4)*a := by
    rw [out,pow_add,pow_mul];ring
  have div : 64 ∣ 48341+59049*j := by
    rw [scale];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) q
  have ha : 0<a := by by_contra! he; rw [show a=0 by omega,mul_zero] at entry;omega
  have pos : 0<2^(2*h+4)*a-1 := by
    rw [pow_add]
    have hp : 0<2^(2*h)*a := by positivity
    rw [show 2^(2*h)*2^4*a=16*(2^(2*h)*a) by ring];omega
  rw [first_arm inv scale run,left inv entry out,hit inv ht suffix res]
  exact (interval inv paid pos (budget (e:=0) scale run entry (by omega) enough)).trans
    (B09ArbitraryClock.six_right inv paid div).symm


/-- An earlier point on the same ternary ray accounts for another 1/8
of all binary output classes. -/
theorem quarter {w d a z : ℕ} (out : 8*w+5=3^(d+2)*a)
    (div : w=4*z) : P (2^d*a-1) ↔ P (3*z+2) := by
  rw [shortcutLabel_two_pow_mul_sub_one inv]
  rw [pow_add,show 3^d*3^2*a=9*(3^d*a) by ring] at out
  obtain ⟨v,e⟩ : ∃ v, 2*w-1=9*v := ⟨(2*w-1)/9,by omega⟩
  rw [show 3^d*a-1=2^2*v by omega,shortcutLabel_two_pow_mul inv]
  obtain ⟨l,h⟩ : ∃ l, 3*l=w+1 := ⟨(w+1)/3,by omega⟩
  rw [odd_label inv (x:=v) (y:=l) (by omega) (by omega),
    odd_label inv (x:=l) (y:=2*z+1) (by omega) (by omega),
    odd_label inv (x:=2*z+1) (y:=3*z+2) (by omega) (by omega)]

theorem hit_quarter {w d a z k u : ℕ} (out : 8*w+5=3^(d+2)*a)
    (div : w=4*z) (suffix : z+1=2^k*u) (res : 3^k*u%4=3) :
    P w ↔ P (2^d*a-1) := by
  rw [quarter inv out div,show w=2^2*z by omega,shortcutLabel_two_pow_mul inv,
    show 3*z+2=2^k*(3*u)-1 by rw [show 2^k*(3*u)=3*(2^k*u) by ring];omega,
    show z=2^k*u-1 by omega,shortcutLabel_two_pow_mul_sub_one inv,
    shortcutLabel_two_pow_mul_sub_one inv,show 3^k*(3*u)=3*(3^k*u) by ring]
  exact (finish inv res).symm

theorem close_quarter {j b q h g a w k u z : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*a)) (out : 8*w+5=81*(9^h*a))
    (high : 6≤b) (enough : 87*3^b ≤ 2^(h+2)*2^b)
    (div : w=4*z) (suffix : z+1=2^k*u) (res : 3^k*u%4=3) :
    Q P (b9 j) := by
  have ht : 8*w+5=3^(2*h+2+2)*a := by
    rw [out,pow_add,pow_add,pow_mul];ring
  have dv : 64 ∣ 48341+59049*j := by
    rw [scale];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) q
  have ha : 0<a := by by_contra! he; rw [show a=0 by omega,mul_zero] at entry;omega
  have pos : 0<2^(2*h+2)*a-1 := by
    rw [pow_add]
    have hp : 0<2^(2*h)*a := by positivity
    rw [show 2^(2*h)*2^2*a=4*(2^(2*h)*a) by ring];omega
  rw [first_arm inv scale run,left inv entry out,hit_quarter inv ht div suffix res]
  exact (interval inv paid pos (budget (e:=2) scale run entry (by omega) enough)).trans
    (B09ArbitraryClock.six_right inv paid dv).symm

#print axioms close
#print axioms close_quarter
end CollatzConjecture.B09TritEscape
