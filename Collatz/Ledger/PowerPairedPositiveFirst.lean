import Collatz.Ledger.PowerPairedPositiveFork

/-!
# The least base of a rejected positive multiple of three

Compare this base at the first pure column. A tie remembers the
power as well as the base.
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
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


structure FirstPositive (s : Data) (v j : ℕ) : Prop where
  odd : v%2=1
  unit : v%3≠0
  bad : ¬s.P (3^j*v)
  before : ∀ i, i<j → s.P (3^i*v)
  lower : ∀ r i, r%2=1 → r<v → s.P (3^i*r)

theorem first_positive (d : U s) : ∃ v j, FirstPositive s v j := by
  classical
  have a : ∃ r, r%2=1 ∧ ∃ i : ℕ, ¬s.P (3^i*r) := by
    have b:=d.anchor.price.shape.bits
    exact ⟨s.m,by omega,0,by simpa using d.frame.first.missing⟩
  let v := Nat.find a
  obtain ⟨o,c⟩ : v%2=1 ∧ ∃ i : ℕ, ¬s.P (3^i*v) := Nat.find_spec a
  let j := Nat.find c
  have f : ¬s.P (3^j*v) := Nat.find_spec c
  have l : ∀ r i, r%2=1 → r<v → s.P (3^i*r) := by
    intro r i h g
    by_contra no
    exact Nat.find_min a g ⟨h,i,no⟩
  refine ⟨v,j,o,?_,f,?_,l⟩
  · intro e
    obtain ⟨u,h⟩:=Nat.dvd_of_mod_eq_zero e
    have z:=l u (j+1) (by omega) (by omega)
    rw [pow_succ,mul_assoc,←h] at z
    exact f z
  intro i h
  by_contra no
  exact Nat.find_min c h no

theorem FirstPositive.price (g : FirstPositive s v j)
    (o : r%2=1) (f : ¬s.P (3^n*r)) : v≤r ∧ (v=r → j≤n) := by
  refine ⟨le_of_not_gt (fun l => f (g.lower _ n o l)),?_⟩
  rintro rfl
  exact le_of_not_gt (fun l => f (g.before _ l))

theorem FirstPositive.grade (g : FirstPositive s v j) (d : U s) (z : 0<y)
    (no : ¬s.P y) (e : y=2^h*3^n*r) : v≤r ∧ (v=r → j≤n) := by
  have p : r≠0 := by intro l;rw [l,mul_zero] at e;omega
  obtain ⟨k,u,o,c⟩:=Nat.exists_eq_two_pow_mul_odd p
  have b : ¬s.P (3^n*u) := by
    rw [e,c,show 2^h*3^n*(2^k*u)=2^(h+k)*(3^n*u) by rw [pow_add];ring,
      zero_line d.frame.inv] at no
    exact no
  have g₀:=g.price (Nat.odd_iff.mp o) b
  have l : u≤r := by rw [c];exact Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨g₀.1.trans l,fun h₀ => g₀.2 (by omega)⟩

theorem FirstPositive.tall (g : FirstPositive s v j) (d : U s)
    (a : 2^40*v≤ s.m) : 26≤j := by
  have o:=g.odd
  have p : 0<v := by omega
  by_contra! l
  have c : 3^j<2^40 :=
    (Nat.pow_le_pow_right (by decide : 0<3) (by omega : j≤25)).trans_lt (by decide)
  exact g.bad (d.frame.first.earlier _ (by positivity) ((Nat.mul_lt_mul_of_pos_right c p).trans_le a))

theorem FirstPositive.stop (g : FirstPositive s v (j+1)) (d : U s) :
    Break s (3^j*v) ∧ ¬Grant s (3^j*v) := by
  have b : Break s (3^j*v) :=
    ⟨odd_three g.odd j,g.before _ (by omega),by rw [←mul_assoc,←pow_succ']; exact g.bad⟩
  exact ⟨b,b.block d⟩

theorem FirstColumn.positive_or_signed (f : FirstColumn s t k) :
    (∃ i, k ≤ i ∧ i ≤ k+2 ∧ ¬s.P (3^i*toll t)) ∨
    (t%4=2 ∧ ¬s.P (3^k*toll t-5)) := by
  have h:=loss_fork inv f.high
  have e:=f.scale
  rcases h with ⟨_,h⟩|⟨_,h⟩|⟨a,h|h⟩
  · exact .inl ⟨k+2,by omega,by omega,by rw [show 3^(k+2)*toll t=9*(3^k*toll t) by ring,←e];exact h⟩
  · exact .inl ⟨k+1,by omega,by omega,by rw [pow_succ',mul_assoc,←e];exact h⟩
  · right
    refine ⟨a,?_⟩
    have ii : Inv s.P := inv
    rw [←e,show 4*t+1-5=2*(2*(t-1)) by omega,halves ii,halves ii]
    exact h
  exact .inl ⟨k,le_rfl,by omega,by rw [←e];exact h⟩

theorem FirstColumn.before_three (f : FirstColumn s t k) (d : U s)
    (m : FirstFive s r n) (g : FirstPositive s v j) :
    (v≤toll t ∧ (v=toll t → j≤k+2)) ∨ (r≤toll t ∧ (r=toll t → n+2≤k)) := by
  rcases f.positive_or_signed with ⟨i,_,p,b⟩|⟨a,b⟩
  · have z:=g.price (toll_odd t) b
    exact .inl ⟨z.1,fun e => (z.2 e).trans p⟩
  have e:=f.scale
  have z:=m.price d (i:=0) (j:=k) (v:=toll t) (by omega) b (by norm_num;omega)
  exact .inr ⟨z.1,fun e₀ => by have := z.2 e₀;omega⟩

#print axioms first_positive
#print axioms FirstPositive.price
#print axioms FirstPositive.grade
#print axioms FirstPositive.tall
#print axioms FirstPositive.stop
#print axioms FirstColumn.positive_or_signed
#print axioms FirstColumn.before_three
end CollatzConjecture.PowerPairedPropagation
