import Collatz.Ledger.PowerPairedPropSmall

/-!
# Two ordinary trajectories at each return to 2 modulo 9

No tripling facts are needed between successive clocks. Only a
terminal payment or a proof read at a chosen intermediate point is used.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)

set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedUnit (one_mod edge)
open PowerPairedLists (Chosen)
variable {d a₀ : Bool}

def scale (d : Bool) : ℕ := if d then 1 else 0
def endpoint (a₀ : Bool) (v : ℕ) := if a₀ then v else 9*v+2

/-- d records the parity of the binary valuation of t.
    a₀ is true exactly when an extra factor of 3 is needed. -/
structure Block (t b v l u h z : ℕ) (d a₀ : Bool) : Prop where
  odd : u%2=1
  start : t=if d then 2*4^l*u else 4^l*u
  top : 3*(3^l*u)=2*b+1
  low : b+1=2^h*z
  out : 3^(h+scale a₀)*z=4*v+1

theorem Block.pos (c : Block t b v l u h z d a₀) : 0<b ∧ 0<v := by
  have j:=c.top
  have y:=c.out
  have p:=c.low
  have k : 0<z := by
    by_contra! h₀
    rw [show z=0 by omega,mul_zero] at p
    omega
  have r:=Nat.mul_le_mul_right z (Nat.pow_le_pow_right
    (by decide : 0<3) (Nat.le_add_right h (scale a₀)))
  have s:=Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by decide : 2≤3) h)
  omega

theorem Block.mod (c : Block t b v l u h z d a₀) :
    b%3=1 ∧ 4*b<6*t+1 := by
  have j:=c.top
  have p:=small_power l u
  rw [c.start]
  split
  · rw [mul_assoc 2]; omega
  omega

theorem block (p : 0<t) : ∃ b v l u h z d a₀, Block t b v l u h z d a₀ := by
  obtain ⟨l,u,o,g⟩:=norm p
  have n:=odd_three o l
  obtain ⟨d,c⟩ : ∃ d : Bool, t=if d then 2*4^l*u else 4^l*u := by
    rcases g with e|e
    · exact ⟨false,e⟩
    exact ⟨true,e⟩
  let b:=3*(3^l*u)/2
  obtain ⟨h,z,w,k⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : b+1≠0)
  have t₀:=odd_three (Nat.odd_iff.mp w) h
  have a : 3*(3^l*u)=2*b+1 := by unfold b; omega
  by_cases e : 3^h*z%4=1
  · exact ⟨b,3^h*z/4,l,u,h,z,d,false,o,c,a,k,by change 3^h*z=_; omega⟩
  refine ⟨b,3*(3^h*z)/4,l,u,h,z,d,true,o,c,a,k,?_⟩
  change 3^(h+1)*z=_
  rw [pow_succ',mul_assoc]
  omega

theorem nine (t : ℕ) : shortcutStep (6*t+1)=9*t+2 := by
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem nine_fold (l u : ℕ) :
    shortcutStep^[2*l] (9*(4^l*u)+2)=9*(3^l*u)+2 := by
  rw [← nine,← Function.iterate_succ_apply,Function.iterate_succ_apply',fold,nine]

theorem Block.folded (c : Block t b v l u h z d a₀) :
    shortcutStep^[2*l] (9*t+2) =
      if d then 18*(3^l*u)+2 else 9*(3^l*u)+2 := by
  rw [c.start]
  split
  · rw [show 2*4^l*u=4^l*(2*u) by ring,nine_fold]
    ring
  exact nine_fold l u

theorem Block.down (c : Block t b v l u h z d a₀) :
    3*(3^l*u)+1=2^(h+1)*z := by
  rw [pow_succ',mul_assoc,← c.low,c.top]
  omega

theorem Block.lower (c : Block t b v l u h z d a₀) :
    shortcutStep^[h+2] b=v := by
  have x:=c.out
  cases a₀ with
  | false => exact (hinge c.low (v:=v) x).1
  | true =>
    have e:=c.low
    have g : 0<z := by
      by_contra! p
      rw [show z=0 by omega,mul_zero] at e
      omega
    have y:=TriplingSparseWitness.tower h z g
    rw [← e,Nat.add_sub_cancel] at y
    change 3^(h+1)*z=4*v+1 at x
    rw [pow_succ',mul_assoc] at x
    rw [show h+2=2+h by omega,Function.iterate_add_apply,y,
      Function.iterate_succ_apply,Function.iterate_one]
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Block.upper (c : Block t b v l u h z d a₀) :
    shortcutStep^[h+3] (3*(3^l*u))=endpoint a₀ v := by
  have x:=c.out
  cases a₀ with
  | true => exact (hinge c.down (v:=v) x).1
  | false =>
    rw [c.top,Function.iterate_succ_apply',(hinge c.low (v:=v) x).2,nine]
    rfl

theorem Block.normal (c : Block t b v l u h z d a₀) :
    shortcutStep^[h+3] (9*(3^l*u)+2)=9*v+2 := by
  have y:=c.out
  cases a₀ with
  | true =>
    have e:=(hinge c.down (v:=v) y).2
    rw [show 2*(3*(3^l*u))+1=6*(3^l*u)+1 by omega] at e
    rw [← nine,← Function.iterate_succ_apply,Function.iterate_succ_apply',e,nine]
  | false =>
    have z₀ : 0<3*z := by
      have x:=c.low
      by_contra! g
      rw [show z=0 by omega,mul_zero] at x
      omega
    have p:=TriplingSparseWitness.tower (h+1) (3*z) z₀
    rw [mul_left_comm (2^(h+1)) 3 z,← c.down,
        show 3*(3*(3^l*u)+1)-1=9*(3^l*u)+2 by omega,
        show 3^(h+1)*(3*z)=9*(3^h*z) by ring] at p
    change 3^h*z=4*v+1 at y
    rw [y] at p
    rw [show h+3=2+(h+1) by omega,Function.iterate_add_apply,p,
      Function.iterate_succ_apply,Function.iterate_one]
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Block.double (c : Block t b v l u h z d a₀) :
    shortcutStep^[h+4] (18*(3^l*u)+2)=endpoint a₀ v := by
  have g:=odd_three c.odd l
  have y : shortcutStep^[2] (18*(3^l*u)+2)=shortcutStep (3*(3^l*u)) := by
    rw [Function.iterate_succ_apply,Function.iterate_one]
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega
  rw [show h+4=h+2+2 by omega,Function.iterate_add_apply,y,
    ← Function.iterate_succ_apply,c.upper]

def length (l h : ℕ) (d : Bool) := h+3+scale d+2*l

theorem Block.clock (c : Block t b v l u h z d a₀) :
    shortcutStep^[length l h d] (9*t+2)=endpoint (d && a₀) v := by
  rw [length,Function.iterate_add_apply,c.folded]
  cases d with
  | false => exact c.normal
  | true => exact c.double

#print axioms Block.pos
#print axioms Block.mod
#print axioms block
#print axioms nine
#print axioms nine_fold
#print axioms Block.folded
#print axioms Block.down
#print axioms Block.lower
#print axioms Block.upper
#print axioms Block.normal
#print axioms Block.double
#print axioms Block.clock
end CollatzConjecture.PowerPairedPropagation
