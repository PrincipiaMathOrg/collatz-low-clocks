import Collatz.Ledger.PowerMenuReset
import Collatz.Ledger.PowerMenuArms

/-!
# A selectable odd step

The transformed arm has constant term (3^(q+1) a + b)/2 on the
chosen input bit. Positive odd b coprime to three keeps the arm
inside the class needed for subsequent ordinary steps.
-/
namespace CollatzConjecture.PowerMenu
open PowerHart
open PairedWalk (State rad)
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 30000000

structure Move where
  q : ℕ
  b : ℕ
  odd : b%2=1
  unit : b%3≠0

def Legal (Q m : ℕ) (w : Move) :=
  Q ≤ w.q+m ∧ w.q ≤ Q+m ∧ w.b ≤ 3^Q

def Move.target (w : Move) (u : ℕ) := 3^(w.q+1)*u+w.b

variable {P : ℕ → Prop} {x y : Arm} {Q m i u : ℕ} {w : Move} {s v : State}

theorem Move.divides (w : Move) (o : u%2=1) :
    2*(w.target u/2)=w.target u := by
  have e : w.target u%2=0 := by
    unfold Move.target
    rw [Nat.add_mod,Nat.mul_mod,Arm.pow_odd,o,w.odd]
  omega

theorem Move.keep (w : Move) (o : u%2=1) : w.target u/2%3≠0 := by
  have a:=w.divides o
  set k:=w.target u/2
  change 2*k=3^(w.q+1)*u+w.b at a
  rw [pow_succ',Nat.mul_assoc 3 (3^w.q) u] at a
  have:=w.unit
  omega

def jump (x : Arm) (i : ℕ) (p : x.bit i=1) (w : Move) : Arm :=
  ⟨x.i+(w.q+1),w.target (x.val i)/2,by omega,w.keep p⟩

theorem jump_label (p : x.bit i=1) (inv : Inv P) (w : Move) (n : ℕ) :
    P ((jump x i p w).val n) ↔ P (w.target (x.val (2*n+i))) := by
  rw [←halves inv ((jump x i p w).val n)]
  have e := w.divides (u:=x.val i) p
  rw [x.shift]
  change P (2*(3^(x.i+(w.q+1))*n+w.target (x.val i)/2)) ↔ _
  rw [mul_add,e]
  unfold Move.target
  rw [pow_add]
  ring_nf

theorem jump_origin (p : x.bit i=1) (w : Move) :
    (jump x i p w).origin=(x.origin+i+w.b/(jump x i p w).slope)/2 := by
  have e : (2:ℝ)*((w.target (x.val i)/2:ℕ):ℝ)=
      3^(w.q+1)*(x.slope*i+x.a)+w.b := by
    unfold Arm.slope
    exact_mod_cast (w.divides (u:=x.val i) p)
  have a:=x.slope_pos
  have b : (0:ℝ)<3^(w.q+1) := by positivity
  have t : (jump x i p w).slope=x.slope*3^(w.q+1) := pow_add _ _ _
  unfold Arm.origin
  rw [t]
  change ((w.target (x.val i)/2:ℕ):ℝ)/(x.slope*3^(w.q+1))=_
  field_simp
  linear_combination e

theorem jump_vol (h : x.i≤y.i) (p : x.bit i=1) (w : Move) :
    vol (jump x i p w) (y.child 0 i) ≤
      (3^(w.q+1)*vol x y+w.b+1)/2 := by
  let u:=jump x i p w
  let v:=y.child 0 i
  let z:=size u v
  have a : (0:ℝ)≤z := (size_pos _ _).le
  have b : z≤u.slope := min_le_left _ _
  have c : z≤v.slope := min_le_right _ _
  have d : z*(w.b/u.slope) ≤ w.b := by
    rw [←mul_div_assoc,div_le_iff₀ u.slope_pos,mul_comm (w.b:ℝ)]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  have f:=y.error 0 i a c
  have l : z ≤ size x y*3^(w.q+1) := by
    rw [size,min_eq_left (x.slope_mono y h),←show u.slope=x.slope*3^(w.q+1) from pow_add _ _ _]
    exact b
  have e : |PowerHart.dist u v| ≤ (|PowerHart.dist x y| + w.b/u.slope + y.bit i/v.slope)/2 := by
    have e₁ : (0:ℝ)≤w.b/u.slope := div_nonneg (by positivity) u.slope_pos.le
    have e₂ : (0:ℝ)≤y.bit i/v.slope := div_nonneg (by positivity) v.slope_pos.le
    have hu : u.origin=(x.origin+i+w.b/u.slope)/2 := jump_origin p w
    have hv : v.origin=(y.origin+i+y.bit i/v.slope)/2 := y.origin_eq 0 i
    unfold PowerHart.dist
    rw [hu,hv]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (x.origin-y.origin)],
      by linarith [le_abs_self (x.origin-y.origin)]⟩
  have m₁:=mul_le_mul_of_nonneg_right l (abs_nonneg (PowerHart.dist x y))
  have m₂:=mul_le_mul_of_nonneg_left e a
  change z*(y.bit i/v.slope)≤1 at f
  change z*|PowerHart.dist u v|≤(3^(w.q+1)*(size x y*|PowerHart.dist x y|)+w.b+1)/2
  linarith only [d,f,m₁,m₂]

theorem either.rad_eq (j : either x y v) : rad v=spread x y := by
  rcases j with j|j
  · exact j.rad
  rw [j.rad]
  unfold spread vol PowerHart.dist size
  rw [min_comm,abs_sub_comm]

theorem jump_reset (a : Scale Q m) (o : ordered x y s) (g : Q≤ s.1) (p : x.bit i=1)
    (j : Legal Q m w) (v0 : either (jump x i p w) (y.child 0 i) v) : Reset Q m s v := by
  obtain ⟨q₀,q₁,b⟩:=j
  have m₀:=a.room
  have e : (jump x i p w).i=x.i+(w.q+1) := rfl
  have h:=o.eq
  have c : (y.child 0 i).i=y.i+y.bit i := by simp [Arm.child,Arm.rise]
  have y₀:=y.bits i
  have d : (y.child 0 i).i=(jump x i p w).i+v.1 ∨
      (jump x i p w).i=(y.child 0 i).i+v.1 := v0.imp ordered.eq ordered.eq
  refine ⟨g,by omega,by omega,?_⟩
  rw [v0.rad_eq,o.rad]
  have pw : w.q+1≤2*(2*Q) := by omega
  have k : (3:ℝ)^(w.q+1) ≤ (3^(2*Q))^2 := by
    rw [←pow_mul,mul_comm (2*Q)]
    exact pow_le_pow_right₀ (by norm_num) pw
  have u : (w.b:ℝ) ≤ (3^(2*Q))^2 := by
    have t : (w.b:ℝ)≤3^Q := by exact_mod_cast b
    rw [←pow_mul]
    exact t.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have t : (1:ℝ) ≤ (3^(2*Q))^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have z:=spread_nonneg x y
  apply le_of_sq_le_sq _ (by positivity)
  rw [spread_sq,mul_pow,add_sq,spread_sq]
  linarith only [jump_vol o.1 p w,u,t,
    mul_le_mul_of_nonneg_right k (vol_nonneg x y),
    mul_nonneg (sq_nonneg ((3:ℝ)^(2*Q))) z,
    mul_nonneg (sq_nonneg ((3:ℝ)^(2*Q))) (vol_nonneg x y)]

#print axioms jump_label
#print axioms jump_vol
#print axioms jump_reset
end
end CollatzConjecture.PowerMenu
