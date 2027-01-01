import Mathlib.Tactic.LinearCombination
import Collatz.Community.Ledger.Row314Exact29PhysicalSigns

namespace CollatzConjecture.Row314Exact29ShapeRoutes

open Row314SmallerTransfers (Meets)
open Row314Exact29PhysicalSigns (caseAt head source)
open Row314CrestSignatureModel (minus)
set_option maxHeartbeats 1500000

structure Aff where
  a : ℕ
  b : ℕ
  deriving Inhabited, DecidableEq

def Aff.val (f : Aff) (n : ℕ) := f.a+f.b*n
def Aff.pair (f : Aff) := (f.a,f.b)
def Aff.expanded (f : Aff) : Aff := ⟨3*f.a+2,3*f.b⟩

theorem Aff.expand_val (f : Aff) (n : ℕ) : f.expanded.val n=3*f.val n+2 := by
  simp only [Aff.expanded,Aff.val]
  ring

structure Shape where
  num : ℕ
  den : ℕ
  shift : ℤ
  deriving Inhabited, DecidableEq

/-- The exact ticket equation uses the two positive heads plus one. -/
def Shape.rel (s : Shape) (x y : ℕ) : Prop :=
  (s.den : ℤ)*((y : ℤ)+1)=(s.num : ℤ)*((x : ℤ)+1)+s.shift

def Shape.matches (s : Shape) (x y : Aff) : Prop :=
  0<s.den ∧ s.rel x.a y.a ∧ s.den*y.b=s.num*x.b

instance (s : Shape) (x y : Aff) : Decidable (s.matches x y) := by
  unfold Shape.matches Shape.rel
  infer_instance

theorem Shape.unique (s : Shape) (x y : Aff) (ok : s.matches x y) (n z : ℕ)
    (hz : s.rel (x.val n) z) : z=y.val n := by
  obtain ⟨hd,h0,h1⟩:=ok
  have h1z : (s.den : ℤ)*y.b=(s.num : ℤ)*x.b := by exact_mod_cast h1
  have hboth : s.rel (x.val n) (y.val n) := by
    unfold Shape.rel at h0 ⊢
    simp only [Aff.val,Nat.cast_add,Nat.cast_mul]
    linear_combination h0 + (n : ℤ) * h1z
  have hn : (s.den : ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have diff := mul_left_cancel₀ hn (hz.trans hboth.symm)
  omega

def port (upper : Bool) (t : ℕ) : ℕ := if upper then 9*source t-1 else source t
def base (upper : Bool) : Aff := if upper then ⟨359285647304261825,1168651117953810432⟩
  else ⟨39920627478251314,129850124217090048⟩

theorem base_val (upper : Bool) (t : ℕ) : (base upper).val t=port upper t := by
  cases upper <;> simp [base,port,Aff.val,source] <;> omega

theorem pull {x y : ℕ} (a b : ℕ) (hit : Meets (shortcutStep^[a] x) (shortcutStep^[b] y)) : Meets x y := by
  obtain ⟨i,j,eqn⟩ := hit
  exact ⟨i+a,j+b,by simpa only [Function.iterate_add_apply] using eqn⟩

def clockSlot (upper : Bool) (k : ℕ) := (if upper then 6 else 0)+(k-40)

private theorem slot_bound (upper : Bool) (k : ℕ) (hi : k≤45) : clockSlot upper k < 12 := by
  cases upper <;>simp [clockSlot] <;>omega

theorem head_eq (upper : Bool) (t k : ℕ) (lo : 40≤k) (hi : k≤45) :
    head t ⟨clockSlot upper k,slot_bound _ _ hi⟩ = shortcutStep^[k] (port upper t) := by
  have k6 : k-40 < 6 := by omega
  have he : 40+clockSlot upper k%6=k := by cases upper <;> simp [clockSlot] <;> omega
  unfold head
  rw [he]
  have other : ¬ 6+(k-40)<6 := by omega
  cases upper <;> simp [port,clockSlot,k6,other]

inductive Mode where | direct | expanded | contracted
  deriving Inhabited, DecidableEq

structure Route where
  k : ℕ
  phase : ℕ
  upper : Bool
  shape : Shape
  x : Aff
  y : Aff
  extra : ℕ
  lastX : Aff
  lastY : Aff
  mode : Mode
  deriving Inhabited

def Route.finish (r : Route) := r.k+r.extra

def Route.endValid (r : Route) : Prop :=
  match r.mode with
  | .direct => r.lastX=r.lastY
  | .expanded => 40≤r.finish ∧ r.finish≤45 ∧ r.lastY=r.lastX.expanded
  | .contracted => 40≤r.finish ∧ r.finish≤45 ∧ r.lastX=r.lastY.expanded

def Route.valid (r : Route) : Prop :=
  r.shape.matches r.x r.y ∧
  Row314AffineWordReplay.run r.k ((base r.upper).val r.phase) (16*(base r.upper).b) = some r.x.pair ∧
  Row314AffineWordReplay.run r.extra r.x.a r.x.b=some r.lastX.pair ∧
  Row314AffineWordReplay.run r.extra r.y.a r.y.b=some r.lastY.pair ∧ r.endValid

instance (r : Route) : Decidable r.endValid := by
  unfold Route.endValid; split <;> infer_instance

instance (r : Route) : Decidable r.valid := by unfold Route.valid;infer_instance

/-- The sign asserted for this route in the actual case bit order. -/
def Route.accepts (r : Route) (j : Fin 104) : Prop :=
  (caseAt j).1=r.phase ∧ match r.mode with
  | .direct => True
  | .expanded => (caseAt j).2.testBit (clockSlot r.upper r.finish)=true
  | .contracted => (caseAt j).2.testBit (clockSlot r.upper r.finish)=false

instance (r : Route) (j : Fin 104) : Decidable (r.accepts j) := by
  unfold Route.accepts;cases r.mode <;> infer_instance

def RealCase (t : ℕ) (j : Fin 104) : Prop :=
  (caseAt j).1=t%16 ∧ ∀ i : Fin 12, (caseAt j).2.testBit i.val=minus (head t i+1)

theorem Route.sound (r : Route) (valid : r.valid) (t : ℕ) (j : Fin 104) (actual : RealCase t j)
    (fits : r.accepts j) (z : ℕ) (sh : r.shape.rel (shortcutStep^[r.k] (port r.upper t)) z) :
    Meets (shortcutStep^[r.k] (port r.upper t)) z := by
  obtain ⟨hshape,hx,hstepX,hstepY,hend⟩ := valid
  obtain ⟨hphase,hbits⟩ := actual
  obtain ⟨hother,hmode⟩ := fits
  let n := t/16
  have form : t=r.phase+16*n := by have := Nat.mod_add_div t 16; dsimp [n];omega
  have hstart : port r.upper t = (base r.upper).val r.phase+16*(base r.upper).b*n := by
    rw [←base_val,form]
    simp only [Aff.val]
    ring
  have e : shortcutStep^[r.k] (port r.upper t)=r.x.val n := by
    rw [hstart]
    exact Row314AffineWordReplay.sound _ _ _ _ _ hx n
  have sy := r.shape.unique r.x r.y hshape n z (e ▸ sh)
  have ex : shortcutStep^[r.extra] (shortcutStep^[r.k] (port r.upper t))=r.lastX.val n := by
    rw [e];exact Row314AffineWordReplay.sound _ _ _ _ _ hstepX n
  have ey : shortcutStep^[r.extra] z=r.lastY.val n := by
    rw [sy];exact Row314AffineWordReplay.sound _ _ _ _ _ hstepY n
  apply pull r.extra r.extra
  rw [ex,ey]
  have finishX : shortcutStep^[r.finish] (port r.upper t)=r.lastX.val n := by
    rw [Route.finish,Nat.add_comm r.k r.extra,Function.iterate_add_apply]
    exact ex
  have bit (lo : 40≤r.finish) (hi : r.finish≤45) :
      (caseAt j).2.testBit (clockSlot r.upper r.finish)=minus (r.lastX.val n+1) := by
    have h:=hbits ⟨clockSlot r.upper r.finish,slot_bound _ _ hi⟩
    rw [head_eq r.upper t r.finish lo hi,finishX] at h
    exact h
  unfold Route.endValid at hend
  cases hm : r.mode with
  | direct =>
    rw [hm] at hend
    exact ⟨0,0,by simpa only [Function.iterate_zero_apply] using congrArg (fun f : Aff => f.val n) hend⟩
  | expanded =>
    rw [hm] at hend hmode
    obtain ⟨lo,hi,hy⟩:=hend
    rw [hy,Aff.expand_val]
    exact Row314CrestSignatureModel.expanded _ ((bit lo hi).symm.trans hmode)
  | contracted =>
    rw [hm] at hend hmode
    obtain ⟨lo,hi,hx⟩:=hend
    apply Row314CrestSignatureModel.contracted _ _ _ ((bit lo hi).symm.trans hmode)
    rw [hx,Aff.expand_val]

end CollatzConjecture.Row314Exact29ShapeRoutes
