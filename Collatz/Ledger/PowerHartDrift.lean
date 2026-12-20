import Collatz.Ledger.PowerHartSplit
import Mathlib.Analysis.Real.Sqrt

/-!
# A two-arm potential with additive drift

The displacement is measured in units of the smaller slope. It does
not matter which arm is smaller after a step. Ordinary transitions have
no expected height drift at positive height and contract the square
root of the displacement up to an additive constant.
-/
namespace CollatzConjecture.PowerHart
noncomputable section
set_option maxRecDepth 58000
set_option maxHeartbeats 22000000

namespace Arm
variable (x : Arm)

def slope : ℝ := 3^x.i
def origin : ℝ := x.a/x.slope

theorem slope_pos : 0<x.slope := by unfold slope;positivity

theorem slope_mono (y : Arm) (e : x.i ≤ y.i) : x.slope ≤ y.slope :=
  pow_le_pow_right₀ (by norm_num) e

theorem scale (q r : ℕ) : (x.child q r).slope = x.slope*3^(x.rise q r) :=
  pow_add _ _ _

theorem bit_le (r : ℕ) : (x.bit r:ℝ) ≤ 1 := by
  rcases x.bits r with h|h <;> simp [h]

theorem origin_eq (q r : ℕ) :
    (x.child q r).origin=(x.origin+r+x.bit r/(x.child q r).slope)/2 := by
  have e : (2:ℝ)*(x.step q r:ℝ)=3^(x.rise q r)*(x.slope*r+x.a)+x.bit r := by
    unfold slope
    exact_mod_cast x.equation q r
  have p:=x.slope_pos
  have t : 0 < (3:ℝ)^(x.rise q r) := by positivity
  unfold origin
  rw [scale]
  change (x.step q r:ℝ)/(x.slope*3^x.rise q r)=_
  field_simp
  linear_combination e

theorem error (q r : ℕ) {m : ℝ} (h : 0 ≤ m) (l : m ≤ (x.child q r).slope) :
    m*(x.bit r/(x.child q r).slope) ≤ 1 := by
  rw [←mul_div_assoc,div_le_iff₀ (x.child q r).slope_pos,one_mul]
  exact (mul_le_of_le_one_right h (x.bit_le r)).trans l

end Arm
variable (x y : Arm)

def size : ℝ := min x.slope y.slope
def dist : ℝ := x.origin-y.origin
def vol : ℝ := size x y * |dist x y|
def spread : ℝ := Real.sqrt (vol x y)
def height : ℝ := |(y.i:ℝ)-x.i|
def weight (q : ℕ) : ℝ := 30000*3^(q+1)
def price (q : ℕ) : ℝ := weight q*height x y+100*spread x y

theorem size_pos : 0<size x y := lt_min x.slope_pos y.slope_pos
theorem vol_nonneg : 0≤vol x y := mul_nonneg (size_pos x y).le (abs_nonneg _)
theorem spread_nonneg : 0 ≤ spread x y := Real.sqrt_nonneg _
theorem spread_sq : spread x y^2=vol x y := Real.sq_sqrt (vol_nonneg x y)
theorem weight_pos (q : ℕ) : 0<weight q := by unfold weight;positivity
theorem price_nonneg (q : ℕ) : 0≤price x y q := by
  have:=spread_nonneg x y
  have:=weight_pos q
  unfold price height
  positivity

theorem price_swap (q : ℕ) : price x y q=price y x q := by
  unfold price height spread vol dist size
  rw [abs_sub_comm (y.i:ℝ),min_comm,abs_sub_comm x.origin]

theorem delta (q p r : ℕ) :
    |dist (x.child q r) (y.child p r)| ≤
      (|dist x y| + x.bit r/(x.child q r).slope + y.bit r/(y.child p r).slope)/2 := by
  have a : (0:ℝ) ≤ x.bit r/(x.child q r).slope :=
    div_nonneg (by positivity) (x.child q r).slope_pos.le
  have b : (0:ℝ) ≤ y.bit r/(y.child p r).slope :=
    div_nonneg (by positivity) (y.child p r).slope_pos.le
  unfold dist
  rw [x.origin_eq,y.origin_eq]
  exact abs_le.mpr ⟨by linarith [neg_le_abs (x.origin-y.origin)],
    by linarith [le_abs_self (x.origin-y.origin)]⟩

theorem vol_child (h : x.i ≤ y.i) (q p r : ℕ) :
    vol (x.child q r) (y.child p r) ≤ 3^(x.rise q r)/2*vol x y+1 := by
  let m:=size (x.child q r) (y.child p r)
  have mp : 0 ≤ m := (size_pos _ _).le
  have a : m ≤ (x.child q r).slope := min_le_left _ _
  have b : m ≤ (y.child p r).slope := min_le_right _ _
  have u:=x.error q r mp a
  have v:=y.error p r mp b
  have l : m ≤ size x y*3^(x.rise q r) := by
    rw [size,min_eq_left (x.slope_mono y h),←x.scale]
    exact a
  have d:=mul_le_mul_of_nonneg_right l (abs_nonneg (dist x y))
  have e:=mul_le_mul_of_nonneg_left (delta x y q p r) mp
  change m*|dist (x.child q r) (y.child p r)| ≤ _*(size x y*|dist x y|)+1
  linarith only [u,v,d,e]

theorem spread_child (h : x.i ≤ y.i) (q p r : ℕ)
    {c : ℝ} (a : 0 ≤ c) (b : 3^(x.rise q r)/2 ≤ c^2) :
    spread (x.child q r) (y.child p r) ≤ c*spread x y+1 := by
  have s:=spread_nonneg x y
  have d:=mul_le_mul_of_nonneg_right b (vol_nonneg x y)
  have e : spread (x.child q r) (y.child p r)^2 ≤ (c*spread x y+1)^2 := by
    rw [spread_sq,add_sq,mul_pow,spread_sq]
    linarith only [d,vol_child x y h q p r, mul_nonneg a s]
  nlinarith only [e,show 0 ≤ c*spread x y+1 by positivity]

theorem ordinary_spread (h : x.i ≤ y.i) (p : ℕ) :
    spread (x.child 0 0) (y.child p 0) + spread (x.child 0 1) (y.child p 1)
      ≤ 1.94*spread x y+2 := by
  have d (r : ℕ) : spread (x.child 0 r) (y.child p r) ≤
      (0.71+0.52*(x.bit r:ℝ))*spread x y+1 := by
    apply spread_child x y h 0 p r (by positivity)
    rcases x.bits r with a|a <;> norm_num [Arm.rise,a]
  have z : (x.bit 0:ℝ)+(x.bit 1:ℝ)=1 := by exact_mod_cast x.fair
  linarith only [d 0,d 1,congrArg (fun t=>t*spread x y) z]

theorem fast_spread (h : x.i ≤ y.i) (q p r : ℕ) :
    spread (x.child q r) (y.child p r) ≤ 3^(q+1)*spread x y+1 := by
  apply spread_child x y h q p r (by positivity)
  have l : x.rise q r ≤ q+1 := by
    rcases x.bits r with e|e <;> simp [Arm.rise,e]
  have a : (3:ℝ)^(x.rise q r) ≤ 3^(q+1) := pow_le_pow_right₀ (by norm_num) l
  have b : (1:ℝ) ≤ 3^(q+1) := one_le_pow₀ (by norm_num)
  nlinarith

theorem height_eq (h : x.i ≤ y.i) : height x y = (y.i:ℝ)-x.i :=
  abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))

theorem height_change (q : ℕ) (h : x.i+q+1 ≤ y.i) :
    height (x.child q 0) (y.child 0 0) + height (x.child q 1) (y.child 0 1)
      = 2*height x y-q := by
  have l (r : ℕ) : (x.child q r).i ≤ (y.child 0 r).i := by
    change x.i+x.rise q r ≤ y.i+y.rise 0 r
    rcases x.bits r with e|e <;> simp only [Arm.rise,e,mul_zero,mul_one] <;> omega
  rw [height_eq _ _ (l 0),height_eq _ _ (l 1),height_eq x y (by omega)]
  have a : (x.rise q 0:ℝ)+x.rise q 1=q+1 := by exact_mod_cast x.rises q
  have b : (y.rise 0 0:ℝ)+y.rise 0 1=1 := by exact_mod_cast y.rises 0
  simp only [Arm.child,Nat.cast_add]
  linarith only [a,b]

theorem height_upper (r : ℕ) :
    height (x.child 0 r) (y.child 0 r) ≤ height x y+1 := by
  have m (z : Arm) : (z.rise 0 r:ℝ) ≤ 1 := by simpa [Arm.rise] using z.bit_le r
  have u : (0:ℝ) ≤ x.rise 0 r := by positivity
  have v : (0:ℝ) ≤ y.rise 0 r := by positivity
  simp only [height,Arm.child,Nat.cast_add]
  apply abs_le.mpr
  constructor <;> linarith only [m x,m y,u,v,le_abs_self ((y.i:ℝ)-x.i),
    neg_le_abs ((y.i:ℝ)-x.i)]

#print axioms vol_child
#print axioms ordinary_spread
#print axioms fast_spread
#print axioms height_change
#print axioms height_upper
end
end CollatzConjecture.PowerHart
