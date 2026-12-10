import Collatz.Community.Ledger.OriginalPositiveCenterReverse
import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier

/-! # Transport of the positive-center reverse certificate

The induction removes the last actual step of the child’s route until
its projected target has integral denominator. Any remaining prefix is
then transported on the same ternary address to a positive integer.
-/
namespace CollatzConjecture.OriginalPositiveCenterReverse

open TriplingPhysicalBitHorizonWords (Route odds offset route_iff)
open private route_append odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-- The only orbit input required after reaching an integral leaf. -/
def LeafCost (s a : Bool) : Prop := ∀ {n o v : ℕ} {w : List Bool}, Leaf s a n o →
  0<v → v%9=1 → v<base s+2 → Route w v n →
  v=base s ∧ 2^(cut s)*3^(odds w+o)≤2^w.length*3^(degree a)

private theorem short_bound {s a : Bool} {d n o c y z : ℕ}
    (test : Short s a d n o) (ad : c%9=1)
    (target : 2^d*c=n+3^(degree a+2)*z)
    (source : y=base s+2^(cut s)*3^(o+2)*z) : y≤c := by
  have multiple : 3^(degree a+2)*z=9*(3^(degree a)*z) := by rw [pow_add];ring
  have phase : n%9=2^d%9 := calc
    _ = (n+3^(degree a+2)*z)%9 := by rw [multiple,Nat.add_mul_mod_self_left]
    _ = (2^d*c)%9 := congrArg (·%9) target.symm
    _ = _ := by rw [Nat.mul_mod,ad,Nat.mul_one,Nat.mod_mod]
  obtain ⟨size,gain⟩:=test phase
  have step := Nat.mul_le_mul_right (9*z) gain
  apply Nat.le_of_mul_le_mul_left (c:=2^d) _ (by positivity)
  rw [target,source]
  calc 2^d*(base s+2^(cut s)*3^(o+2)*z)
        = 2^d*base s+2^(d+cut s)*3^o*(9*z) := by rw [pow_add,pow_add];ring
       _ ≤ n+3^(degree a)*(9*z) := Nat.add_le_add size step
       _ = _ := by rw [pow_add];ring

private theorem terminal_bound {s a : Bool} {n spent c x y z : ℕ} {w : List Bool}
    (cost : LeafCost s a) (leaf : Leaf s a n spent) (budget : 3^spent*n≤ initial s a)
    (path : Route w c x) (cp : 0<c) (ad : c%9=1) (cheap : c<y)
    (target : x=n+3^(degree a+odds w+2)*z)
    (source : y=base s+2^(cut s)*3^(odds w+spent+2)*z) : False := by
  have np:=leaf_positive leaf
  have scale : 2^(cut s)*(3^spent*n)≤(base s+2)*3^(degree a) :=
    (Nat.mul_le_mul_left _ budget).trans (initial_scale s a)
  have size : n≤x := by omega
  have phase : x ≡ n [MOD 3^(odds w+2)] := by
    rw [target,show 3^(degree a+odds w+2)*z=3^(odds w+2)*(3^(degree a)*z) by
      rw [show degree a+odds w+2=odds w+2+degree a by omega,pow_add];ring]
    exact Nat.modEq_iff_dvd.mpr (by simp)
  obtain ⟨v,vp,atCenter,residue,cross⟩:=OriginalGradeTwoInverseBarrier.pull np size phase cp path (le_refl _)
  have ratio : n*y≤(base s+2)*x := by
    have lin:=Nat.mul_le_mul_right (3^(odds w)*9*z) scale
    have constant : n*base s≤(base s+2)*n := by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ (by omega)
    rw [source,target]
    calc n*(base s+2^(cut s)*3^(odds w+spent+2)*z)
          =n*base s+(2^(cut s)*(3^spent*n))*(3^(odds w)*9*z) := by rw [pow_add,pow_add];ring
         _≤(base s+2)*n+((base s+2)*3^(degree a))*(3^(odds w)*9*z) := Nat.add_le_add constant lin
         _=_ := by rw [pow_add,pow_add];ring
  have bound : v<base s+2 := Nat.lt_of_mul_lt_mul_left
    (show x*v<x*(base s+2) by rw [Nat.mul_comm x (base s+2)];exact (cross.trans_lt (Nat.mul_lt_mul_of_pos_left cheap np)).trans_le ratio)
  have r9 : c%9=v%9 := residue
  obtain ⟨center,pay⟩:=cost leaf vp (r9 ▸ ad) bound atCenter
  have hx:=(route_iff w c x).mp path
  have hn:=(route_iff w v n).mp atCenter
  have scal : 3^(odds w)*c+offset w=3^(odds w)*(v+2^w.length*3^(degree a+2)*z)+offset w := calc
    _=2^w.length*x := hx.symm
    _=2^w.length*n+2^w.length*3^(degree a+odds w+2)*z := by rw [target];ring
    _=_ := by rw [hn,pow_add,pow_add,pow_add];ring
  have cform := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(odds w)) (Nat.add_right_cancel scal)
  have step := Nat.mul_le_mul_right (9*z) pay
  have bound' : y≤c := calc
    y=base s+(2^(cut s)*3^(odds w+spent))*(9*z) := by rw [source,pow_add];ring
    _≤v+(2^w.length*3^(degree a))*(9*z) := Nat.add_le_add center.ge step
    _=c := by rw [cform,pow_add];ring
  omega

/-- Any admitted child arriving with a matching ternary perturbation must
cost at least the parent. The remaining binary denominator bounds the
reverse induction; the actual prefix may have arbitrary length. -/
theorem reduce {s a : Bool} (cost : LeafCost s a) {d n spent c x y z : ℕ} {w : List Bool}
    (checked : inspect s a d n spent=true) (budget : 3^spent*n≤ initial s a)
    (path : Route w c x) (cp : 0<c) (ad : c%9=1) (cheap : c<y)
    (target : 2^d*x=n+3^(degree a+odds w+2)*z)
    (source : y=base s+2^(cut s)*3^(odds w+spent+2)*z) : False := by
  induction d generalizing n spent w x with
  | zero =>
    simp only [pow_zero,one_mul] at target
    exact terminal_bound cost (leaf_of_check checked) budget path cp ad cheap target source
  | succ d ih =>
    obtain ⟨short,even,odd⟩:=unpack checked
    rcases w.eq_nil_or_concat' with rfl|⟨w,b,rfl⟩
    · change c=x at path
      subst x
      simp only [odds,Nat.zero_add,Nat.add_zero] at source target
      exact cheap.not_ge (short_bound short ad target source)
    · obtain ⟨p,path',tail⟩:=(route_append w [b] c x).mp path
      cases b with
      | false =>
        obtain ⟨q,e,rfl⟩:=tail
        simp only [odds_append,odds,Nat.add_zero] at target source
        refine ih (w:=w) even budget path' ?_ source
        calc 2^d*p=2^(d+1)*q := by rw [e,pow_succ];ring
             _=_ := target
      | true =>
        obtain ⟨q,e,rfl⟩:=tail
        rw [odds_append,show odds [true]=1 by rfl] at target source
        have lin : 3*(2^d*p)+2^d=n+3*(3^(degree a+odds w+2)*z) := calc
          _=2^d*(3*p+1) := by ring
          _=2^(d+1)*q := by rw [e,pow_succ];ring
          _=n+3^(degree a+(odds w+1)+2)*z := target
          _=_ := by rw [show degree a+(odds w+1)+2=degree a+odds w+2+1 by omega,pow_succ];ring
        have phase : n%3=2^d%3 := by omega
        obtain ⟨safe,step⟩:=odd phase
        let q' := (n-2^d)/3
        have split : n=3*q'+2^d := by dsimp [q'];omega
        have left : 3*q'≤n := (Nat.le_add_right (3*q') (2^d)).trans_eq split.symm
        have cap : 3^(spent+1)*q'≤ initial s a := calc
          _=3^spent*(3*q') := by rw [pow_succ];ring
          _≤3^spent*n := Nat.mul_le_mul_left _ left
          _≤_ := budget
        refine ih (w:=w) step cap path' ?_ (by simpa only [show odds w+1+spent+2=odds w+(spent+1)+2 by omega] using source)
        change 2^d*p=q'+3^(degree a+odds w+2)*z
        omega

end CollatzConjecture.OriginalPositiveCenterReverse
