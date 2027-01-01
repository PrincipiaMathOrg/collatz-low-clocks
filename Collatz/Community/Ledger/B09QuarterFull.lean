import Collatz.Community.Ledger.B09Reentry

/-! Every quarter output at depths 2 through 5, at arbitrary expansion length. -/
namespace CollatzConjecture.B09QuarterFull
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


private theorem address {B U : ℕ} (paid : Paid P B)
    (pos : 0<U) (price : 324*(2^15*U)≤B) :
    P (27*(2^15*U)-7) ↔ P (2^16*U-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, U=n+1 := ⟨U-1,by omega⟩
  have p := paid (9437140+2^7*73728*n) (by positivity)
    (by clear * - n;unfold Bottom;omega) (by clear * - price;omega)
  rw [show 9*(9437140+2^7*73728*n)-1=84934259+2^20*81*n by omega,
    nf inv 7 9437140 73728 221183 221184 n (by decide +kernel),
    nf inv 20 84934259 81 1594316 1594323 n (by decide +kernel)] at p
  have l := loop inv 5 (27*(n+1)) (by positivity)
  rw [show 27*(2^15*(n+1))-7=8^5*(27*(n+1))-7 by omega,l,
    show 9^5*(27*(n+1))-7=1594316+1594323*n by omega,
    show 2^16*(n+1)-1=65535+2^3*8192*n by omega,
    nf inv 3 65535 8192 221183 221184 n (by decide +kernel)]
  exact p.symm

theorem small {B h t w : ℕ} (paid : Paid P B)
    (out : 8*w+5=81*(9^h*t)) (large : 8≤h) (price : 324*(8^h*t)≤B) :
    P w ↔ P 1 := by
  have ht : 0<t := by by_contra! he; rw [show t=0 by omega,mul_zero,mul_zero] at out;omega
  have res : t%8=5 := by
    have a : 9^h%8=1 := by rw [Nat.pow_mod];simp
    have p := congrArg (fun n : ℕ => n%8) out
    change (8*w+5)%8=(81*(9^h*t))%8 at p
    rw [Nat.mul_mod 81, Nat.mul_mod (9^h),a,one_mul,show 81%8=1 by decide,one_mul] at p
    clear * - p;omega
  obtain ⟨s,hs⟩ : ∃ s, w+1=3*s := ⟨(w+1)/3,by clear * - out;omega⟩
  have e : w=3*s-1 := by omega
  have shift : 8^h*t=2^(3*h)*t := by rw [pow_mul];rfl
  have est : 162*(2^(3*h+1)*t)≤B := by
    rw [shift] at price
    rw [pow_succ', Nat.mul_assoc]
    clear * - price;omega
  rcases B09Transfer.fork inv (w:=s) (by omega) with f|f
  · rw [e,f]
    have r := loop inv h (27*t) (by positivity)
    rw [show 8^h*(27*t)=27*(8^h*t) by ring,
      show 9^h*(27*t)=27*(9^h*t) by ring,
      show 27*(9^h*t)-7=2^3*(s-1) by clear * - out hs;omega,
      shortcutLabel_two_pow_mul inv] at r
    have split : 8^h*t=2^15*(2^(3*h-15)*t) := by
      rw [shift, ←Nat.mul_assoc, ←pow_add,show 15+(3*h-15)=3*h by omega]
    rw [←r,split,address inv paid (by positivity) (by rw [←split];exact price),
      ←Nat.mul_assoc (2^16),←pow_add,show 16+(3*h-15)=3*h+1 by omega]
    exact B09Ray.ray inv paid res (by omega) est
  · refine Iff.trans ?_ (B09Ray.ray inv paid res (L:=2*h+4) (by omega)
      (le_trans (Nat.mul_le_mul_left 162 (Nat.mul_le_mul_right t
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))) est))
    rw [e,f,shortcutLabel_two_pow_mul_sub_one inv,
      show 3^(2*h+4)*t=81*(9^h*t) by rw [pow_add,pow_mul];ring,
      ←out,show 8*w+5-1=2^2*(2*w+1) by omega,
      shortcutLabel_two_pow_mul inv]
    exact (odd_label inv (x:=2*w+1) (y:=9*s-1) (by omega) (by omega)).symm

omit inv in
private theorem cost {j b q g h t : ℕ} (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^(h+1)*t))
    (low : 2≤b) (high : b≤5) : 324*(8^h*t)≤b9 j := by
  have a : 3^(b+1)≤23*2^b := by
    rcases show b=2 ∨ b=3 ∨ b=4 ∨ b=5 by omega with e|e|e|e <;> rw [e] <;> decide
  have f := Nat.mul_le_mul_right q a
  rw [Nat.mul_assoc 23,←scale] at f
  rw [pow_succ', Nat.mul_assoc] at entry
  unfold b9
  clear * - f run entry
  omega

theorem quarter {j b q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (low : 2≤b) (high : b≤5) (large : 9≤h) (div : 4 ∣ w) :
    Q P (b9 j) := by
  rw [B09TritEscape.first_arm inv scale run, B09TritEscape.left inv entry out,
    B09Reentry.arm inv paid scale run entry large low]
  obtain ⟨m,rfl⟩ : ∃ m, h=m+1 := ⟨h-1,by omega⟩
  have p := cost scale run entry low high
  rw [pow_succ', Nat.mul_assoc] at out
  obtain ⟨n,hn⟩ : ∃ n, w=32+36*n := ⟨w/36,by clear * - out div;omega⟩
  have qout : 8*(3+4*n)+5=81*(9^m*t) := by clear * - out hn;omega
  refine Iff.trans ?_ (small inv paid qout (by omega) p)
  rw [hn,show 32+36*n=2^2*(8+9*n) by omega,shortcutLabel_two_pow_mul inv,
      show 3+4*n=3+2^2*1*n by omega,nf inv 2 3 1 8 9 n (by decide +kernel)]
#print axioms small
#print axioms quarter
end CollatzConjecture.B09QuarterFull
