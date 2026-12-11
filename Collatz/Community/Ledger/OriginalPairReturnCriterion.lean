import Collatz.Community.Ledger.OriginalMeetingClockDichotomy

/-!
# Which ordinary prefixes can force a meeting or reproduce the original pair?

Fix independent clocks i,j and the parity address of an original B and 9B−1.
Within that address the two endpoints are affine functions of a common integer.
Two distinct inputs satisfying one of the three endpoint equations force all
inputs in the address to satisfy it. In that case the clocks are equal and the
two odd slopes satisfy the exact identity for that equation.
-/
namespace CollatzConjecture.OriginalPairReturnCriterion

open Function
open private slopes from Collatz.Community.Ledger.OriginalMeetingClockDichotomy

inductive Shape | meeting | forward | reversed deriving DecidableEq, Repr

def Shape.left : Shape → ℕ | .meeting => 1 | .forward => 9 | .reversed => 1
def Shape.right : Shape → ℕ | .meeting => 1 | .forward => 1 | .reversed => 9
def Shape.addLeft : Shape → ℕ | .meeting => 0 | .forward => 0 | .reversed => 1
def Shape.addRight : Shape → ℕ | .meeting => 0 | .forward => 1 | .reversed => 0

/-- The forward and reversed equations are 9x=y+1 and x+1=9y. -/
def Holds (s : Shape) (x y : ℕ) := s.left*x+s.addLeft=s.right*y+s.addRight

/-- The two independent prefix clocks at any physical parent in the class. -/
def Hit (s : Shape) (B i j : ℕ) :=
  Holds s (shortcutStep^[i] B) (shortcutStep^[j] (9*B-1))

def input (B i j t : ℕ) := B+2^(max i j)*t

private theorem lift_arm (x i m k t : ℕ) (im : i ≤ m) :
    shortcutStep^[i] (x+2^m*(k*t))=shortcutStep^[i] x+
      (2^(m-i)*(k*shortcutSlope i x))*t := by
  have off : 2^m*(k*t)=2^i*(2^(m-i)*(k*t)) := by
    rw [←Nat.mul_assoc (2^i) (2^(m-i)) (k*t),←pow_add,Nat.add_sub_of_le im]
  rw [off,shortcutIterate_add_pow];ring

private theorem linear (s : Shape) {B i j : ℕ} (pos : 0<B) (t : ℕ) :
    let x:=shortcutStep^[i] B
    let y:=shortcutStep^[j] (9*B-1)
    let a:=2^(max i j-i)*(s.left*shortcutSlope i B)
    let b:=2^(max i j-j)*(s.right*9*shortcutSlope j (9*B-1))
    Hit s (input B i j t) i j ↔
      (s.left*x+s.addLeft)+a*t=(s.right*y+s.addRight)+b*t := by
  dsimp only [Hit,Holds,input]
  have upper : 9*(B+2^(max i j)*t)-1=(9*B-1)+2^(max i j)*(9*t) := by
    rw [Nat.mul_add,show 9*(2^(max i j)*t)=2^(max i j)*(9*t) by ring]
    omega
  rw [upper,show B+2^(max i j)*t=B+2^(max i j)*(1*t) by rw [Nat.one_mul],
    lift_arm _ i (max i j) 1 t (le_max_left ..),lift_arm _ j (max i j) 9 t (le_max_right ..)]
  have l : s.left*(shortcutStep^[i] B+(2^(max i j-i)*(1*shortcutSlope i B))*t)+s.addLeft=
      (s.left*shortcutStep^[i] B+s.addLeft)+(2^(max i j-i)*(s.left*shortcutSlope i B))*t := by ring
  rw [l]
  have right : s.right*(shortcutStep^[j] (9*B-1)+(2^(max i j-j)*(9*shortcutSlope j (9*B-1)))*t)+s.addRight=
      (s.right*shortcutStep^[j] (9*B-1)+s.addRight)+
        (2^(max i j-j)*(s.right*9*shortcutSlope j (9*B-1)))*t := by ring
  rw [right]

private theorem determine {l r a b u v : ℕ} (distinct : u<v)
    (atU : l+a*u=r+b*u) (atV : l+a*v=r+b*v) : l=r ∧ a=b := by
  obtain ⟨d,e⟩:=Nat.exists_eq_add_of_le distinct.le
  have dp : 0<d := by omega
  rw [e,Nat.mul_add,Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,atU] at atV
  have equal := Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel atV)
  subst b
  exact ⟨Nat.add_right_cancel atU,rfl⟩

private theorem clock_from_odd {i j a b : ℕ} (aodd : Odd a) (bodd : Odd b)
    (eqn : 2^(max i j-i)*a=2^(max i j-j)*b) : i=j := by
  have incompatible {u v p q : ℕ} (lt : u<v) (odd : Odd q) (h : 2^(v-u)*p=q) : False := by
    have form : v-u=(v-u-1)+1 := by omega
    have even : Even q := by
      refine ⟨2^(v-u-1)*p,?_⟩
      calc q=2^(v-u)*p := h.symm
           _=(2^(v-u-1)*p)+(2^(v-u-1)*p) := by
             conv_lhs => rw [form,pow_succ]
             ring
    exact (Nat.not_even_iff_odd.mpr odd) even
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [max_eq_right lt.le,Nat.sub_self,pow_zero,Nat.one_mul] at eqn
    exact (incompatible lt bodd eqn).elim
  · exact eq
  · rw [max_eq_left gt.le,Nat.sub_self,pow_zero,Nat.one_mul] at eqn
    exact (incompatible gt aodd eqn.symm).elim

/-- A pair of successful representatives already proves a whole affine family.
The alternative is at most one successful representative in that address.
This covers direct meetings and both orientations of the smaller parent pair. -/
theorem two_force {s : Shape} {B i j u v : ℕ} (pos : 0<B) (distinct : u<v)
    (first : Hit s (input B i j u) i j) (second : Hit s (input B i j v) i j) :
    i=j ∧ s.left*shortcutSlope i B=s.right*9*shortcutSlope j (9*B-1) ∧
      ∀ t, Hit s (input B i j t) i j := by
  obtain ⟨same,coef⟩:=determine distinct ((linear s pos u).mp first) ((linear s pos v).mp second)
  have left : Odd (s.left*shortcutSlope i B) := (show Odd s.left by cases s <;> decide).mul (slopes ..).1
  have right : Odd (s.right*9*shortcutSlope j (9*B-1)) :=
    ((show Odd s.right by cases s <;> decide).mul (by decide : Odd (9:ℕ))).mul (slopes ..).1
  have clock:=clock_from_odd left right coef
  refine ⟨clock,?_,fun t => (linear s pos t).mpr (by rw [same,coef])⟩
  subst j
  simpa only [max_self,Nat.sub_self,pow_zero,Nat.one_mul] using coef

/-- Checking two equally spaced representatives is an exact criterion at
any chosen clock pair, including the constant terms of both actual paths. -/
theorem class_iff (s : Shape) {B i j : ℕ} (pos : 0<B) :
    (∀ t, Hit s (input B i j t) i j) ↔
      Hit s B i j ∧ i=j ∧ s.left*shortcutSlope i B=s.right*9*shortcutSlope j (9*B-1) := by
  constructor
  · intro all
    obtain ⟨clk,coef,_⟩:=two_force pos (by decide : 0<1) (all 0) (all 1)
    exact ⟨by simpa [input] using all 0,clk,coef⟩
  · rintro ⟨base,rfl,coef⟩ t
    apply (linear s pos t).mpr
    simp only [max_self,Nat.sub_self,pow_zero,Nat.one_mul,coef]
    exact congrArg (·+((s.right*9*shortcutSlope i (9*B-1))*t)) base

theorem isolated_of_unequal {s : Shape} {B i j : ℕ} (pos : 0<B) (unequal : i≠j) {u v : ℕ}
    (a : Hit s (input B i j u) i j) (b : Hit s (input B i j v) i j) : u=v := by
  rcases lt_trichotomy u v with lo|eq|hi
  · exact (unequal (two_force pos lo a b).1).elim
  · exact eq
  · exact (unequal (two_force pos hi b a).1).elim

#print axioms two_force
#print axioms class_iff
end CollatzConjecture.OriginalPairReturnCriterion
