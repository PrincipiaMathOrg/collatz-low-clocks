import Collatz.Community.Ledger.B09Reentry

/-! Unwinding an expanding signed return by label-preserving comparisons. -/
namespace CollatzConjecture.B09Unwind
open AdjacentSmoothTransport B09BottomDescent B09TritEscape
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

private theorem loop (h a : ℕ) (ha : 0<a) :
    P (8^h*a-7) ↔ P (9^h*a-7) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    rw [show 8^h*(9*a)=9*(8^h*a) by ring]
    have pos : 0<8^h*a := by positivity
    obtain ⟨t,ht⟩ : ∃ t, 8^h*a=t+1 := ⟨8^h*a-1,by omega⟩
    rw [ht,show 8*(t+1)-7=1+2^3*1*t by omega,
        nf inv 3 1 1 2 9 t (by decide +kernel),
        show 9*(t+1)-7=2+9*t by omega]

theorem fork {h t g w : ℕ}
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t)) :
    (P g ↔ P (18*(8^h*t)-5)) ∨ (P g ↔ P (2^(2*h+4)*t-1)) := by
  have ht : 0<t := by by_contra! he; rw [show t=0 by omega,mul_zero,mul_zero] at out;omega
  have ha : 0<8^h*t := by positivity
  obtain ⟨s,hs⟩ : ∃ s, w+1=3*s := ⟨(w+1)/3,by clear * - out;omega⟩
  have e : w=3*s-1 := by omega
  have l := B09TritEscape.left inv entry out
  rcases B09Transfer.fork inv (w:=s) (by omega) with f|f
  · left
    refine l.trans ?_
    rw [e,f]
    have r := loop inv h (27*t) (by positivity)
    rw [show 8^h*(27*t)=27*(8^h*t) by ring,
      show 9^h*(27*t)=27*(9^h*t) by ring,
      show 27*(9^h*t)-7=2^3*(s-1) by clear * - out hs;omega,
      shortcutLabel_two_pow_mul inv] at r
    rw [←r]
    exact (odd_label inv (x:=18*(8^h*t)-5) (y:=27*(8^h*t)-7) (by omega) (by omega)).symm
  · right
    refine l.trans ?_
    rw [e,f,shortcutLabel_two_pow_mul_sub_one inv,
      show 3^(2*h+4)*t=81*(9^h*t) by rw [pow_add,pow_mul];ring,
      ←out,show 8*w+5-1=2^2*(2*w+1) by omega,
      shortcutLabel_two_pow_mul inv]
    exact (odd_label inv (x:=2*w+1) (y:=9*s-1) (by omega) (by omega)).symm

theorem phase {g X : ℕ} (entry : 9*g+25=256*X) :
    ∃ y, g=8*y+7 ∧ (P y ↔ P X) ∧ (P (3*y) ↔ P (18*X-5)) := by
  have e : g%256=111 := by
    have h : 256 ∣ 9*g+25 := ⟨X,entry⟩
    have f : 9*g+25 ≡ 0 [MOD 256] := Nat.modEq_zero_iff_dvd.mpr h
    exact Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 256 9 by decide)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 25)
        (f.trans (by decide : 0 ≡ 9*111+25 [MOD 256])))
  obtain ⟨n,hn⟩ : ∃ n, g=111+256*n := ⟨g/256,by omega⟩
  refine ⟨13+32*n,by omega,?_,?_⟩
  · rw [show 13+32*n=13+2^4*2*n by omega,nf inv 4 13 2 8 18 n (by decide +kernel),
      show 8+18*n=2*X by omega,double_label inv]
  · rw [show 3*(13+32*n)=39+2^3*12*n by omega,
      nf inv 3 39 12 134 324 n (by decide +kernel),
      show 134+324*n=2*(18*X-5) by omega,double_label inv]

theorem strong {h t g w : ℕ}
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t)) :
    ∃ a, 0<a ∧ 8*a<3*g ∧ (P a ↔ P g) := by
  have ht : 0<t := by by_contra! he; rw [show t=0 by omega,mul_zero,mul_zero] at out;omega
  obtain ⟨y,hy,_,p⟩ := phase inv entry
  rcases fork inv entry out with l|r
  · exact ⟨3*y,by omega,by omega,p.trans l.symm⟩
  · have est : 4^h*t≤8^h*t :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    have pos : 0<4^h*t := by positivity
    have e : 8*w+5 = 3^(2*h+3+1+2*0)*t := by
      rw [out,show 2*h+3+1+2*0=2*h+4 by omega,pow_add,pow_mul];ring
    rw [B09Carried.half inv (d:=2*h+3) (e:=0) e,
      show 2^(2*h+3)*t=8*(4^h*t) by rw [pow_add,pow_mul];ring] at r
    exact ⟨_,by clear * - pos;omega,by clear * - entry est pos;omega,r.symm⟩
#print axioms strong

theorem reduce {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (large : 9≤h) (room : 162*(2^(2*h+3)*t)≤b9 j) :
    Q P (b9 j) ∨ ∃ y, 0<y ∧ g=8*y+7 ∧ y%32=13 ∧
      (Q P (b9 j) ↔ B09TwoReturns.R P y) := by
  have arm := B09Reentry.arm inv paid scale run entry large lo
  have tp : 0<t := by by_contra! he; rw [show t=0 by omega,mul_zero,mul_zero] at out;omega
  rcases fork inv entry out with l|r
  · right
    obtain ⟨y,hy,e,p⟩ := phase inv entry
    have hp : 16*t≤2^(2*h+3)*t :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (i:=4) (by decide : 0<2) (by omega))
    have one : P y ↔ P 1 := by
      rw [e,show 8^h*t=2^(3*h)*t by rw [pow_mul];rfl,shortcutLabel_two_pow_mul inv]
      exact interval inv paid tp (by clear * - tp hp room;omega)
    refine ⟨y,by clear * - hy entry;omega,hy,by clear * - hy entry;omega,?_⟩
    rw [B09TritEscape.first_arm inv scale run,arm,B09TwoReturns.R,one,p,l]
    exact iff_comm
  · left
    have e : 8*w+5 = 3^(2*h+3+1+2*0)*t := by
      rw [out,show 2*h+3+1+2*0=2*h+4 by omega,pow_add,pow_mul];ring
    have res : t%8=5 := by
      have a : 9^h%8=1 := by rw [Nat.pow_mod];simp
      have p := congrArg (fun n : ℕ => n%8) out
      change (8*w+5)%8=(81*(9^h*t))%8 at p
      rw [Nat.mul_mod 81, Nat.mul_mod (9^h),a,one_mul,show 81%8=1 by decide,one_mul] at p
      clear * - p;omega
    rw [B09TritEscape.first_arm inv scale run,arm,r,B09Carried.half inv (d:=2*h+3) (e:=0) e]
    exact B09Ray.ray inv paid res (by omega) room
#print axioms reduce

theorem rejoin {y : ℕ} (hy : y%4=1) :
    ∃ z, 4*z=3*y+1 ∧ (B09TwoReturns.R P y ↔ Q P z) := by
  obtain ⟨n,rfl⟩ : ∃ n, y=1+4*n := ⟨y/4,by omega⟩
  refine ⟨1+3*n,by omega,?_⟩
  unfold B09TwoReturns.R Q
  rw [show 1+4*n=1+2^2*1*n by omega,
      show 3*(1+2^2*1*n)=3+2^2*3*n by omega,
      nf inv 2 1 1 1 3 n (by decide +kernel),
      nf inv 2 3 3 8 27 n (by decide +kernel),
      show 9*(1+3*n)-1=8+27*n by omega]

theorem unwind {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (large : 9≤h) (room : 162*(2^(2*h+3)*t)≤b9 j) :
    Q P (b9 j) ∨ ∃ z, 0<z ∧ 32*z+13=3*g ∧ 3*z+2=8*(8^h*t) ∧
      (Q P (b9 j) ↔ Q P z) := by
  rcases reduce inv paid scale run entry out lo large room with l|⟨y,p,e,r,d⟩
  · exact Or.inl l
  obtain ⟨z,hz,f⟩ := rejoin inv (y:=y) (by omega)
  exact Or.inr ⟨z,by omega,by omega,by omega,d.trans f⟩
#print axioms unwind
end CollatzConjecture.B09Unwind
