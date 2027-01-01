import Collatz.Ledger.PowerPairedPositiveSource

/-!
# Directly cheaper failed triplings on three source families

The intermediate integer v is concrete. A missing payment at v
already gives a cheaper trit. When v is paid, use its own ladder.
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


theorem Loss.even_child (f : Loss s.P v) (z : v%2=0) :
    ∃ x, Break s x ∧ x≤4*v+1 ∧ 8*weight x≤9*v+4 := by
  obtain ⟨l,u,o,e⟩:=norm f.pos
  obtain ⟨i,x,c,b,h,_,w⟩:=f.direct o e
  have g:=trit_le e c
  have a : 4*(3^l*u)≤3*v := by
    rcases e with e|e
    · have p : l≠0:=by intro r;rw [r,pow_zero,one_mul] at e;omega
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p
      rw [pow_succ',mul_assoc] at e
      rw [pow_succ',mul_assoc]
      have :=small_power n u
      omega
    rw [mul_assoc] at e
    have :=small_power l u
    omega
  exact ⟨x,b,by omega,by omega⟩

theorem weight_one (r : v%4=1) : 4*weight v≤3*v+1 := by
  obtain ⟨o,l,e⟩:=weight_spec v
  have h : 2≤l:=by
    by_contra! b
    interval_cases l <;> norm_num at e <;> omega
  have z:=Nat.mul_le_mul_right (weight v) (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [←e] at z
  exact z

theorem Loss.one_child (f : Loss s.P v) (z : v%4=1) :
    ∃ x, Break s x ∧ x≤4*v+1 ∧ 4*weight x≤3*v+1 := by
  rcases f.single (by omega) with b|⟨_,b⟩
  · exact ⟨_,b,by omega,weight_one z⟩
  exact ⟨_,b,le_rfl,by rw [weight_four];exact weight_one z⟩

def Cheaper (s : Data) (a x : ℕ) : Prop :=
  Break s x ∧ ¬Grant s x ∧ 32*weight x≤27*weight a+7 ∧ weight x<weight a

def Direct (s : Data) (a v : ℕ) : Prop :=
  Loss s.P v ∧ ∃ x, Cheaper s a x ∧ x≤4*v+1

theorem missing_discount (d : U s) (p : 0<v) (z : ¬s.P v)
    (h : 32*(v+1)≤27*weight a+7) :
    ∃ x, Cheaper s a x := by
  obtain ⟨_,x,_,f,_,_,m⟩:=trit_min d
  have :=m _ 0 0 (v+1) p z (by simp)
  exact ⟨x,f,f.block d,by omega,by omega⟩

theorem Break.v_one (b : Break s a) (e : 3*a=8*v+1) :
    0<v ∧ weight a=4*v+1 ∧ ¬s.P (6*v+1) ∧ (s.P (a-1) → s.P v) := by
  have i : Inv s.P := inv
  refine ⟨by omega,weight_eq (k:=1) (by omega) (by norm_num;omega),?_,?_⟩
  · intro h
    exact b.high ((turn i (y:=2*(6*v+1)) (by omega) (by omega)).mpr
      ((halves i _).mpr h))
  intro h
  have y:=(half i (n:=(a-1)/2) (by omega)).mp h
  exact (halves i _).mp ((turn i (by omega) (by omega)).mp y)

theorem Break.v_three (b : Break s a) (d : U s) (e : a=4*v+1) (o : 3*a%16=3) :
    0<v ∧ weight a=3*v+1 ∧ ¬s.P (6*v+1) ∧ (s.P (a-1) → s.P v) := by
  have i : Inv s.P := inv
  have u:=(b.cost d).1
  have m:=PowerTriplingBand.large i d.frame.first
  refine ⟨by omega,weight_eq (k:=2) (by omega) (by norm_num;omega),?_,?_⟩
  · intro h
    apply b.high
    apply (pure_three i o).mp
    rwa [show 3*a-1=2*(6*v+1) by omega,halves i]
  rw [show a-1=2*(2*v) by omega,halves i,halves i]
  exact id

theorem Break.v_eleven (b : Break s a) (e : 9*a=16*v+1) :
    0<v ∧ 4*weight a=3*a+1 ∧ ¬s.P (6*v+1) ∧ (s.P (a-5) → s.P v) := by
  have i : Inv s.P := inv
  have w : weight a=(3*a+1)/4:=weight_eq (k:=2) (by omega) (by norm_num;omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · intro h
    apply b.high
    apply (PowerTriplingBand.step i (by omega)).mpr
    unfold PowerTriplingBand.next
    rwa [show (9*(3*a)+5)/8=6*v+1 by omega]
  intro h
  have z : s.P (3*a-1) := by
    rcases pure_eleven i (a:=a) (v:=(3*a+5)/16) (by omega) (by omega) with q|q
    · exact q.mpr h
    exact q.mpr b.low
  have y:=(half i (n:=(3*a-1)/2) (by omega)).mp z
  exact (halves i _).mp ((halves i _).mp ((turn i (by omega) (by omega)).mp y))

theorem direct_one (d : U s) (f : Loss s.P v) (e : weight a=4*v+1) :
    Direct s a v := by
  have :=f.pos
  obtain ⟨x,b,c,w⟩:=f.actual
  exact ⟨f,x,⟨b,b.block d,by omega,by omega⟩,c⟩

theorem direct_three (d : U s) (f : Loss s.P v) (e : weight a=3*v+1) :
    Direct s a v := by
  have :=f.pos
  obtain ⟨x,b,c,w⟩:=f.actual
  exact ⟨f,x,⟨b,b.block d,by omega,by omega⟩,c⟩

theorem direct_eleven (d : U s) (f : Loss s.P v) (e : 4*v+1=3*weight a)
    (z : v%4≠3) : Direct s a v := by
  have :=f.pos
  by_cases g : v%2=0
  · obtain ⟨x,b,c,w⟩:=f.even_child g
    exact ⟨f,x,⟨b,b.block d,by omega,by omega⟩,c⟩
  obtain ⟨x,b,c,w⟩:=f.one_child (by omega)
  exact ⟨f,x,⟨b,b.block d,by omega,by omega⟩,c⟩

#print axioms Loss.even_child
#print axioms weight_one
#print axioms Loss.one_child
#print axioms missing_discount
#print axioms Break.v_one
#print axioms Break.v_three
#print axioms Break.v_eleven
#print axioms direct_one
#print axioms direct_three
#print axioms direct_eleven
end CollatzConjecture.PowerPairedPropagation
