import Collatz.Ledger.PowerHartRay
import Collatz.Community.Ledger.PairedWalkDensity

/-! Relate the actual ternary-unit arms to the signed paired walk. -/
namespace CollatzConjecture.PowerMenu
open PowerHart
open PairedWalk (State lo hi Holds rad)
open PowerPairTransfer (Inv)
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 24000000

variable {P : ℕ → Prop} {s : State} {x y : Arm} {a b n : ℕ}

def shape (x y : Arm) : State := (y.i-x.i, offset x y (y.i-x.i))
def ordered (x y : Arm) (s : State) := x.i≤y.i ∧ shape x y=s
def either (x y : Arm) (s : State) := ordered x y s ∨ ordered y x s

theorem choose_shape (x y : Arm) : ∃ s, either x y s := by
  rcases le_total x.i y.i with e|e
  · exact ⟨shape x y,.inl ⟨e,rfl⟩⟩
  exact ⟨shape y x,.inr ⟨e,rfl⟩⟩

def asArm (x : Arm) : WalletPairedWords.Arm :=
  ⟨x.a,3^x.i,(show Odd (3:ℕ) by decide).pow⟩

theorem as_val (x : Arm) (n : ℕ) :
    WalletPairedWords.val (asArm x) n = x.val n := by
  simp [asArm,WalletPairedWords.val,Arm.val,add_comm]

theorem ordered.eq (a : ordered x y s) : y.i=x.i+s.1 := by
  obtain ⟨h,rfl⟩:=a
  simp only [shape]
  omega

theorem ordered.off (a : ordered x y s) : offset x y s.1=s.2 := by
  obtain ⟨_,rfl⟩:=a
  rfl

theorem ordered.holds (a : ordered x y s) : Holds s (asArm x) (asArm y) := by
  intro n
  rw [as_val,as_val,←a.off]
  simp only [Arm.val,offset,a.eq,pow_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  ring

theorem of_holds (a : Holds s (asArm x) (asArm y)) : ordered x y s := by
  have b:=a 0
  have c:=a 1
  simp only [as_val,Arm.val,mul_zero,mul_one,zero_add,Nat.cast_add,Nat.cast_pow,
    Nat.cast_ofNat] at b c
  have z : (3:ℤ)^y.i=3^(x.i+s.1) := by rw [pow_add];linear_combination c-b
  have e : y.i=x.i+s.1 := (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective z
  refine ⟨by omega,?_⟩
  unfold shape
  rw [show y.i-x.i=s.1 by omega]
  exact Prod.ext rfl (show offset x y s.1=s.2 by unfold offset;linarith only [b])

theorem ordered.rad (a : ordered x y s) : rad s=spread x y := by
  have e:=offset_size x y s.1 a.eq
  rw [a.off,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at e
  unfold PairedWalk.rad PairedWalk.mass spread
  rw [e,mul_div_cancel_left₀ _ (by positivity)]

theorem as_next (x : Arm) (a : ℕ) :
    WalletPairedWords.next (asArm x) a=asArm (x.child 0 a) := by
  have u:=x.equation 0 a
  have i : x.bit a=x.val a%2 := rfl
  have h : shortcutStep (x.val a)=x.step 0 a := by
    rcases x.bits a with e|e
    · simp only [Arm.rise,e,mul_zero,pow_zero,one_mul] at u
      rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr (i.symm.trans e))]
      omega
    · simp only [Arm.rise,e,zero_add,mul_one,pow_one] at u
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
      omega
  have j : WalletPairedWords.factor (x.val a)=3^(x.rise 0 a) := by
    rcases x.bits a with e|e
    · simp [WalletPairedWords.factor,Nat.even_iff,←i,e,Arm.rise]
    · simp [WalletPairedWords.factor,Nat.even_iff,←i,e,Arm.rise]
  simp only [WalletPairedWords.next,as_val,h,j]
  simp only [asArm,Arm.child,pow_add,Nat.mul_comm (3^x.i) (3^x.rise 0 a)]

theorem even_child (a : ordered x y s) (p : x.bit n=0) :
    ordered (x.child 0 n) (y.child 0 n) (lo s) := by
  have t:=PairedWalk.move_lo (i:=n) a.holds (by rw [as_val]; exact p)
  rw [as_next,as_next] at t
  exact of_holds t

theorem odd_child (a : ordered x y s) (p : x.bit n=1) :
    either (x.child 0 n) (y.child 0 n) (hi s) := by
  have t:=PairedWalk.move_hi (i:=n) a.holds (by rw [as_val]; exact p)
  rw [as_next,as_next] at t
  exact t.imp of_holds of_holds

theorem split (x : Arm) : ∃ a b, (a=0 ∧ b=1 ∨ a=1 ∧ b=0) ∧ x.bit a=0 ∧ x.bit b=1 := by
  have := x.fair
  rcases x.bits 0 with e|e
  · exact ⟨0,1,.inl ⟨rfl,rfl⟩,e,by omega⟩
  exact ⟨1,0,.inr ⟨rfl,rfl⟩,by omega,e⟩

theorem bill_children (inv : Inv P) (n : ℕ) (j : a=0 ∧ b=1 ∨ a=1 ∧ b=0) :
    bill P x y (n+1) ≤ 1+(bill P (x.child 0 a) (y.child 0 a) n+
      bill P (x.child 0 b) (y.child 0 b) n)/2 := by
  have t:=bill_succ x y inv (usual inv) (usual inv) n
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  linarith only [t]

#print axioms of_holds
#print axioms ordered.rad
#print axioms even_child
#print axioms odd_child
#print axioms bill_children
end
end CollatzConjecture.PowerMenu
