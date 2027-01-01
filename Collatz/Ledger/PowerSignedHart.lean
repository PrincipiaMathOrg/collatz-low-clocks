import Collatz.Ledger.PowerHartRay

/-!
# A comparison on one signed ternary progression

An odd letter at the lower arm increases the known divisibility of
its value plus one by a power of three. After enough such letters
the move z ↦ 9z+4 is available on the entire arm. This file measures
the displacement cost before following the distinguished branch.
-/
namespace CollatzConjecture.PowerSignedHart
open PowerHart
open PowerPairTransfer (Inv)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 18000000

variable {P : ℕ → Prop} {s j : ℕ} (x y : Arm)

def Step (P : ℕ → Prop) (s : ℕ) : Prop :=
  ∀ z, 3^s ∣ z+1 → (P z ↔ P (9*z+4))

def Ready (j : ℕ) := ∀ n, 3^j ∣ x.val n + 1

theorem start : Ready x 0 := fun n => by simp

theorem advance (r : ℕ) (o : x.bit r = 1) (h : Ready x j) :
    Ready (x.child 0 r) (j+1) := by
  intro n
  have e:=x.doubled 0 r n
  rw [show x.rise 0 r=1 by simp [Arm.rise,o],o,pow_one] at e
  have a : 2*((x.child 0 r).val n+1) = 3*(x.val (2*n+r)+1) := by omega
  have c : Nat.Coprime (3^(j+1)) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
  apply c.dvd_of_dvd_mul_left
  rw [a,pow_succ']
  exact Nat.mul_dvd_mul_left _ (h _)

def boost : Arm := ⟨x.i+2,9*x.a+4,by omega,by omega⟩

theorem value (n : ℕ) : (boost x).val n = 9*x.val n+4 := by
  simp only [boost,Arm.val,pow_add]
  ring

theorem move (a : Step P s) (h : Ready x s) (N : ℕ) :
    bill P x y N = bill P (boost x) y N := by
  have eq : loss P x y = loss P (boost x) y := by
    funext n
    simp only [loss,value,propext (a _ (h n))]
  simp only [bill,frac,eq]

theorem volume (h : x.i ≤ y.i) :
    vol x y = |(x.a:ℝ) - x.slope*y.origin| := by
  rw [vol,size,min_eq_left (x.slope_mono y h),PowerHart.dist,
    ←abs_of_pos x.slope_pos,←abs_mul,mul_sub]
  have e : x.slope*x.origin = x.a := by
    unfold Arm.origin
    exact mul_div_cancel₀ _ x.slope_pos.ne'
  rw [e,abs_of_pos x.slope_pos]

theorem volume_move (h : x.i+2 ≤ y.i) :
    vol (boost x) y ≤ 9*vol x y+4 := by
  have slope : (boost x).slope = 9*x.slope := by
    simp only [Arm.slope,boost,pow_add]
    ring
  rw [volume (boost x) y h,volume x y (by omega),slope]
  have e : ((boost x).a:ℝ) - 9*x.slope*y.origin =
      9*((x.a:ℝ)-x.slope*y.origin)+4 := by
    simp only [boost]
    push_cast
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ)<9 by norm_num),abs_of_pos (show (0:ℝ)<4 by norm_num)]

theorem spread_move (h : x.i+2 ≤ y.i) :
    spread (boost x) y ≤ 3*spread x y+2 := by
  have a:=volume_move x y h
  rw [←spread_sq,←spread_sq] at a
  nlinarith only [a,spread_nonneg x y,spread_nonneg (boost x) y]

theorem price_move (q : ℕ) (h : x.i+2 ≤ y.i) :
    price (boost x) y q ≤ price x y q-2*weight q+200*spread x y+200 := by
  have e : height (boost x) y=height x y-2 := by
    rw [height_eq (boost x) y h,height_eq x y (by omega)]
    simp only [boost]
    push_cast
    ring
  rw [price,price,e]
  linarith only [spread_move x y h]

theorem ordinary (q : ℕ) (h : x.i < y.i) :
    after x y q 0 0 ≤ price x y q+100-3*spread x y := by
  have e:=congrArg (fun t : ℝ => weight q*t) (height_change x y 0 (by omega))
  unfold after price
  push_cast at e
  linarith only [e,ordinary_spread x y h.le 0]

#print axioms advance
#print axioms move
#print axioms spread_move
#print axioms price_move
#print axioms ordinary
end
end CollatzConjecture.PowerSignedHart
