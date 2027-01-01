import Collatz.Community.Ledger.B09TwinContact
import Collatz.Community.Ledger.B09QuarterFull

/-! All depth three signed outputs, without a cutoff. -/
namespace CollatzConjecture.B09DepthThreeAll
open AdjacentSmoothTransport B09BottomDescent B09TritEscape
set_option autoImplicit false
set_option maxHeartbeats 420000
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

theorem odd_link {h t w : ℕ} (out : 8*w+5=81*(9^h*t))
    (odd : w%2=1) : P (27*(8^h*t)-7) ↔ P (32*(8^h*t)-7) := by
  have tp : 0<t := by by_contra! u;rw [show t=0 by clear * - u;omega,mul_zero,mul_zero] at out;clear * - out;omega
  have b := loop inv (h+1) (4*t) (by positivity)
  have c := loop inv h (27*t) (by positivity)
  rw [show 8^(h+1)*(4*t)=32*(8^h*t) by rw [pow_succ];ring,
    show 9^(h+1)*(4*t)=36*(9^h*t) by rw [pow_succ];ring] at b
  rw [show 8^h*(27*t)=27*(8^h*t) by ring,
    show 9^h*(27*t)=27*(9^h*t) by ring] at c
  obtain ⟨n,hn⟩ : ∃ n, 9^h*t=13+16*n := ⟨(9^h*t)/16,by clear * - odd out;omega⟩
  rw [c,b,hn,show 27*(13+16*n)-7=344+2^4*27*n by clear * - n;omega,
    show 36*(13+16*n)-7=461+2^6*9*n by clear * - n;omega,
    nf inv 4 344 27 65 81 n (by decide +kernel),
    nf inv 6 461 9 65 81 n (by decide +kernel)]

theorem close {j q h t g w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^3*q) (run : 3^4*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (large : 9≤h) : Q P (b9 j) := by
  by_cases four : 4 ∣ w
  · exact B09QuarterFull.quarter inv paid (b:=3) scale run entry out (by decide) (by decide) large four
  have e : 8*w+5 = 3^(2*h+4)*t := by rw [out,pow_add,pow_mul];ring
  have ray : P (2^(2*h+4)*t-1) ↔ P 1 := by
    have res : t%8=5 := by
      have a : 9^h%8=1 := by rw [Nat.pow_mod];simp
      have p := congrArg (fun n : ℕ => n%8) out
      change (8*w+5)%8=(81*(9^h*t))%8 at p
      rw [Nat.mul_mod 81,Nat.mul_mod (9^h),a,one_mul,Nat.mod_mod] at p
      clear * - p;omega
    have e' : 8*w+5 = 3^(2*h+3+1+2*0)*t := e
    rw [B09Carried.half inv (d:=2*h+3) (e:=0) e']
    exact B09Ray.ray inv paid res (by omega)
      (B09RankReturn.affordable (b:=3) scale run entry (by decide) large)
  rw [first_arm inv (b:=3) scale run]
  have arm := B09Reentry.arm inv paid (b:=3) scale run entry large (by decide)
  by_cases odd : w%2=1
  · rcases B09Unwind.fork inv entry out with l|r
    · have f := odd_label inv (x:=18*(8^h*t)-5) (y:=27*(8^h*t)-7)
        (by clear * - entry;omega) (by clear * - entry;omega)
      have eq : 2048*(8^h*t)=729*q+209 := by clear * - entry run;omega
      rw [l,f,odd_link inv out odd,B09TwinContact.twin inv paid scale eq,scale,
        shortcutLabel_two_pow_mul inv]
    · exact (r.trans ray).trans arm.symm
  have hit := B09TritEscape.hit inv e (k:=0) (u:=w+1) (by simp) (by clear * - odd four;omega)
  exact ((left inv entry out).trans (hit.trans ray)).trans arm.symm

#print axioms odd_link
#print axioms close
end CollatzConjecture.B09DepthThreeAll
