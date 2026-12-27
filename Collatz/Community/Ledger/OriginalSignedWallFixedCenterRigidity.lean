import Collatz.Community.Ledger.OriginalSignedWallShadowArithmetic
import Collatz.Community.Ledger.OriginalSignedWallFixedCenterCycle
import Collatz.Community.Ledger.OriginalSignedWallMatchingPaths

/-! # Every smaller same-center match is a stationary crossed child

Fourteen spare binary digits determine the signed numerator at an ordinary
integer hit. Exact binary valuations give the clock displacement and the
signed cycle gives the ternary displacement. Together they force the whole
child's centered mass from a match on just one of its arms.
-/
namespace CollatzConjecture.OriginalSignedWallFixedCenterRigidity

open Function
open OriginalSignedWallFixedCenterCycle (den start mag center count bit)
open OriginalSignedWallIteration (A Q centered Run grade)
open OriginalSignedWallMatchingPaths (arm)
local notation "T" => shortcutStep

/-- The ordinary value above the signed numerator, with the original
upper arm's extra factor nine included in the odd count. -/
theorem position {X d w i : ℕ} (a : Bool) (positive : 0<X)
    (mass : centered X=2^d*w) (room : i≤d) :
    den*T^[i] (arm a X)+center a i=2^(d-i)*(3^(count a i+2*bit a)*w) := by
  have initial : den*arm a X+center a 0=2^d*(3^(2*bit a)*w) := by
    cases a with
    | false =>
      change centered X=2^d*(1*w)
      simpa only [Nat.one_mul] using mass
    | true =>
      change den*(9*X-1)+(9*1747985061190+den)=2^d*(9*w)
      calc _ = den*(9*X-1+1)+9*1747985061190 := by ring
           _ = 9*centered X := by rw [show 9*X-1+1=9*X by omega];unfold centered den;ring
           _ = _ := by rw [mass];ring
  have path:=OriginalSignedWallShadowArithmetic.word (center a) (count a)
    (by decide : den%2=1)
    (fun k=>(OriginalSignedWallFixedCenterCycle.center_large a k).trans (Nat.le_mul_of_pos_left _ (by decide : 0<3)))
    (show count a 0=0 by rfl)
    (fun k=>(OriginalSignedWallFixedCenterCycle.center_succ a k).trans rfl)
    (OriginalSignedWallFixedCenterCycle.count_succ a) initial room
  simpa only [pow_add,Nat.mul_assoc] using path

/-- The signed displacement encodes both ordinary clocks and both exact
dyadic depths. Its sign gives which of the two original parents is the
repeated child. -/
structure Alignment (a b : Bool) (X Y d e i j : ℕ) (h : ℤ) : Prop where
  same : center a i=center b j
  clocks : (j:ℤ)-i=38*h
  depths : (e:ℤ)-d=38*h
  crossed : h%2=(if a=b then (0:ℤ) else 1)
  odds : ((count b j+2*bit b:ℕ):ℤ)-((count a i+2*bit a:ℕ):ℤ)=24*h
  forward : 0≤h → Run h.toNat X Y
  backward : h≤0 → Run (-h).toNat Y X

/-- A match on either arm, at any independently chosen pair of clocks
inside the guarded windows, identifies the center and both possible
directions of the stationary return. -/
theorem alignment {X Y d e w v i j : ℕ} {a b : Bool} (xp : 0<X) (yp : 0<Y)
    (mx : centered X=2^d*w) (my : centered Y=2^e*v) (ow : Odd w) (ov : Odd v)
    (hi : i+14≤d) (hj : j+14≤e) (met : T^[i] (arm a X)=T^[j] (arm b Y)) :
    ∃ h : ℤ, Alignment a b X Y d e i j h := by
  have left:=position a xp mx (by omega : i≤d)
  have right:=position b yp my (by omega : j≤e)
  have lzero : den*T^[i] (arm a X)+center a i ≡ 0 [MOD 2^14] :=
    Nat.modEq_zero_iff_dvd.mpr (left ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 14≤d-i)) _)
  have rzero : den*T^[j] (arm b Y)+center b j ≡ 0 [MOD 2^14] :=
    Nat.modEq_zero_iff_dvd.mpr (right ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 14≤e-j)) _)
  rw [met] at lzero
  have same:=OriginalSignedWallFixedCenterCycle.read_center
    (Nat.ModEq.add_left_cancel' _ (lzero.trans rzero.symm))
  have masses := left.symm.trans ((show den*T^[i] (arm a X)+center a i=
    den*T^[j] (arm b Y)+center b j by rw [met,same]).trans right)
  obtain ⟨depth,oddMass⟩:=OriginalSignedWallShadowArithmetic.strip ow ov masses
  obtain ⟨h,clock,parity,gain⟩:=OriginalSignedWallFixedCenterCycle.phase_gain same
  refine ⟨h,same,clock,by omega,parity,gain,?_,?_⟩
  · intro nonneg
    apply OriginalSignedWallIteration.run_iff.mpr
    exact (OriginalSignedWallShadowArithmetic.forward mx my (by omega) (by omega)
      (by omega : j=i+38*h.toNat) depth
      (by omega : count b j+2*bit b=(count a i+2*bit a)+24*h.toNat) oddMass).2
  · intro nonpos
    apply OriginalSignedWallIteration.run_iff.mpr
    exact (OriginalSignedWallShadowArithmetic.forward my mx (by omega) (by omega)
      (by omega : i=j+38*(-h).toNat) depth.symm
      (by omega : count a i+2*bit a=(count b j+2*bit b)+24*(-h).toNat) oddMass.symm).2

/-- A strictly smaller ordinary match is exactly a positive iterate of
the stationary rule. Odd numbers of repetitions reverse the arm order. -/
theorem strict_child {X Y d e w v i j : ℕ} {a b : Bool} (xp : 0<X) (yp : 0<Y) (less : Y<X)
    (mx : centered X=2^d*w) (my : centered Y=2^e*v) (ow : Odd w) (ov : Odd v)
    (hi : i+14≤d) (hj : j+14≤e) (met : T^[i] (arm a X)=T^[j] (arm b Y)) :
    ∃ h : ℕ, 0<h ∧ center a i=center b j ∧ j=i+38*h ∧ e=d+38*h ∧
      h%2=(if a=b then 0 else 1) ∧ Run h X Y ∧ Q^h*centered Y=A^h*centered X := by
  obtain ⟨h,aligned⟩:=alignment xp yp mx my ow ov hi hj met
  have hp : 0<h := by
    by_contra! other
    exact (not_le_of_gt less) (aligned.backward other).le
  have run:=aligned.forward hp.le
  have clock:=aligned.clocks
  have depth:=aligned.depths
  have side:=aligned.crossed
  refine ⟨h.toNat,by omega,aligned.same,by omega,by omega,?_,run,run.balance⟩
  by_cases eqn : a=b <;> simp only [eqn,ite_true,ite_false] at side ⊢ <;> omega

/-- There are no guarded ordinary matches with a smaller input once the
original ternary grade falls below the cost of one stationary return. -/
theorem no_smaller_hit {X Y d e w v i j : ℕ} {a b : Bool} (xp : 0<X) (yp : 0<Y)
    (stopped : grade X<24) (less : Y<X) (mx : centered X=2^d*w) (my : centered Y=2^e*v)
    (ow : Odd w) (ov : Odd v) (hi : i+14≤d) (hj : j+14≤e) :
    T^[i] (arm a X) ≠ T^[j] (arm b Y) := by
  intro met
  obtain ⟨h,pos,_,_,_,_,run,_⟩:=strict_child xp yp less mx my ow ov hi hj met
  have used:=run.grade_balance
  omega

/-- On one original parent, a guarded ordinary equality fixes both the
arm and its clock. -/
theorem same_parent {X d w i j : ℕ} {a b : Bool} (xp : 0<X) (mass : centered X=2^d*w)
    (ow : Odd w) (hi : i+14≤d) (hj : j+14≤d)
    (met : T^[i] (arm a X)=T^[j] (arm b X)) : a=b ∧ i=j := by
  obtain ⟨h,aligned⟩:=alignment xp xp mass mass ow ow hi hj met
  have depth:=aligned.depths
  have clock:=aligned.clocks
  have parity:=aligned.crossed
  have zero : h=0 := by omega
  refine ⟨?_,by omega⟩
  by_contra! diff
  rw [ite_eq_right diff,zero] at parity
  norm_num at parity

/-- The lower and upper arms of a single parent have disjoint ordinary
values throughout their two guarded windows. -/
theorem apart {X d w i j : ℕ} (xp : 0<X) (mass : centered X=2^d*w) (ow : Odd w)
    (hi : i+14≤d) (hj : j+14≤d) : T^[i] X ≠ T^[j] (9*X-1) := by
  intro met
  exact Bool.noConfusion (same_parent (a:=false) (b:=true) xp mass ow hi hj met).1

#print axioms position
#print axioms strict_child
#print axioms no_smaller_hit
#print axioms same_parent
#print axioms apart
end CollatzConjecture.OriginalSignedWallFixedCenterRigidity
