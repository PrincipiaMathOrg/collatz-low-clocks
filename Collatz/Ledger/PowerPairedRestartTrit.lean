import Collatz.Ledger.PowerPairedRestartMinimum

/-!
# Actual trit failures on the extended comparison

A successful ladder itself supplies a failed trit at the companion
4r+1. It is unnecessary to assume boundedness of any orbit.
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


def WithOdd (r x : ℕ) : Prop := x%2=1 ∧ ∃ k : ℕ, 3*r+1=2^k*x

theorem with_odd (r : ℕ) : ∃ x, WithOdd r x := by
  obtain ⟨k,x,b,c⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : 3*r+1≠0)
  exact ⟨x,Nat.odd_iff.mp b,k,c⟩

noncomputable def weight (r : ℕ) := Classical.choose (with_odd r)

theorem weight_spec (r : ℕ) : WithOdd r (weight r) := Classical.choose_spec (with_odd r)

theorem weight_eq (o : x%2=1) (g : 3*r+1=2^k*x) : weight r=x := by
  obtain ⟨p,_,h⟩:=weight_spec r
  exact (strip_two p o (h.symm.trans g)).2

theorem weight_four (t : ℕ) : weight (4*t+1)=weight t := by
  obtain ⟨o,k,g⟩:=weight_spec t
  exact weight_eq (k:=2+k) o (by rw [pow_add,mul_assoc,← g];norm_num;omega)

theorem weight_le (o : r%2=1) : 2*weight r≤3*r+1 := by
  obtain ⟨p,k,e⟩:=weight_spec r
  have g : 1≤k:=by
    by_contra! k₀
    rw [show k=0 by omega,pow_zero,one_mul] at e
    omega
  have w:=Nat.mul_le_mul_right (weight r) (Nat.pow_le_pow_right (by decide : 0<2) g)
  rwa [pow_one,← e] at w

theorem weight_label (i : Inv P) (o : r%2=1) : P r ↔ P (weight r) := by
  obtain ⟨_,k,e⟩:=weight_spec r
  rw [PowerRayTernary.oddStep i o,add_comm 1,e,zero_line i]

theorem missing_four (f : Missing s.P r) : Break s (4*r+1) := by
  have i : Inv s.P:=inv
  have p : s.P (4*r+1):=by
    have a:=(weight_label i f.odd).mp f.start
    rwa [weight_label i (by omega : (4*r+1)%2=1),weight_four]
  refine ⟨by omega,p,?_⟩
  rcases PowerSixTriple.triple i (by omega : (6*r+1)%2=1) with g|g
  · rw [show (6*r+1)/2=3*r by omega] at g
    exact False.elim (f.middle (g.mpr f.last))
  rw [show 2*(6*r+1)+1=3*(4*r+1) by omega] at g
  exact fun w => f.middle (g.mpr w)

/-- The final lifted trit is licensed by its lower label
    alone, so the two upper labels cannot both be present. -/
theorem Loss.force (f : Loss s.P t) (o : u%2=1)
    (e : t=4^l*u ∨ t=2*4^l*u) :
    (∃ i, i≤l ∧ Break s (3^i*u)) ∨
      (t=4^l*u ∧ Missing s.P (3^l*u) ∧ Break s (4*(3^l*u)+1)) := by
  by_cases g : ∃ i, i≤l ∧ Break s (3^i*u)
  · exact .inl g
  have h:=lift_all (l:=l) (f.input inv e) o (fun i j b => g ⟨i,j,b⟩)
  have z₀:=h (l+1) le_rfl
  rw [pow_succ',mul_assoc] at z₀
  rcases e with rfl|rfl
  · have w : Missing s.P (3^l*u):=⟨odd_three o l,h l (by omega),f.one inv,z₀⟩
    exact .inr ⟨rfl,w,missing_four w⟩
  exact False.elim (f.two inv o z₀)

theorem Loss.direct (f : Loss s.P t) (o : u%2=1)
    (e : t=4^l*u ∨ t=2*4^l*u) :
    ∃ i a, i≤l ∧ Break s a ∧ (a=3^i*u ∨ (i=l ∧ a=4*(3^i*u)+1)) ∧
      weight a=weight (3^i*u) ∧ 2*weight a≤3*(3^l*u)+1 := by
  rcases f.force o e with ⟨i,h,g⟩|⟨_,_,g⟩
  · have c:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<3) h)
    have z₀:=weight_le g.odd
    exact ⟨i,_,h,g,.inl rfl,rfl,by omega⟩
  refine ⟨l,_,le_rfl,g,.inr ⟨rfl,rfl⟩,weight_four _,?_⟩
  rw [weight_four]
  exact weight_le (odd_three o l)

theorem Loss.actual (f : Loss s.P t) :
    ∃ a, Break s a ∧ a≤4*t+1 ∧ 2*weight a≤3*t+1 := by
  obtain ⟨l,u,o,e⟩:=norm f.pos
  obtain ⟨i,a,g,c,j₀,_,r₀⟩:=f.direct o e
  have y:=trit_le e g
  have z₀:=trit_le e le_rfl
  exact ⟨a,c,by omega,by omega⟩

theorem Loss.single (f : Loss s.P t) (o : t%2=1) :
    (Break s t ∨ (Missing s.P t ∧ Break s (4*t+1))) := by
  rcases f.force (l:=0) o (.inl (by simp)) with ⟨i,h,b⟩|⟨_,g,b⟩
  · exact .inl (by simpa [show i=0 by omega] using b)
  exact .inr (by simpa using And.intro g b)

theorem Restart.extended (r : Restart s a v) (d : U s)
    (h : s.m=3*a) (g : s.m%8=7) :
    toll v<toll a ∧ ∃ x, Break s x ∧ a≤x ∧ x≤4*v+1 ∧ 2*weight x≤3*v+1 := by
  obtain ⟨x,b,e,w⟩:=r.loss.actual
  have q:=(b.cost d).1
  exact ⟨(r.first d h (by omega)).2.2,x,b,by omega,e,w⟩

theorem Lowest.bound (f : Lowest s t) (d : U s) (g : Break s a) :
    toll t≤weight a := by
  obtain ⟨_,_,e⟩:=weight_spec a
  exact f.trit d g e

theorem Lowest.rung (f : Lowest s t) (d : U s) (b : Loss s.P v)
    (o : u%2=1) (e : v=4^l*u ∨ v=2*4^l*u) :
    ∃ i, i≤l ∧ toll t≤weight (3^i*u) ∧ 2*toll t≤3*(3^l*u)+1 := by
  obtain ⟨i,a,h,g,_,c,y⟩:=b.direct o e
  have r₀:=f.bound d g
  exact ⟨i,h,by omega,by omega⟩

#print axioms with_odd
#print axioms weight_spec
#print axioms weight_eq
#print axioms weight_four
#print axioms weight_le
#print axioms weight_label
#print axioms missing_four
#print axioms Loss.force
#print axioms Loss.direct
#print axioms Loss.actual
#print axioms Loss.single
#print axioms Restart.extended
#print axioms Lowest.bound
#print axioms Lowest.rung
end CollatzConjecture.PowerPairedPropagation
