import Collatz.Ledger.PowerPairedDiscountChild

/-!
# The surviving expansion ends at a seven

The low side of the dichotomy comes either from a direct ladder
or from an explicitly rejected number small enough to reprice.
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


def SmallStep (s : Data) (a : ℕ) : Prop :=
  (∃ v, Direct s a v) ∨
  (∃ y, 0<y ∧ ¬s.P y ∧ 32*(y+1)≤27*weight a+7) ∨
  (∃ v r x, Loss s.P v ∧ Break s v ∧ 3*v=8*r+1 ∧ Loss s.P r ∧
    Cheaper s a x ∧ x≤4*r+1)

structure Expansion (s : Data) (a v : ℕ) : Prop where
  shape : 3*a%128=123
  eqn : 9*a=16*v+1
  price : 4*v+1=3*weight a
  arms : Missing s.P v
  endpt : Break s (3*weight a)
  denied : ¬Grant s (3*weight a)
  bits : 3*(3*weight a)%8=7
  cost : 8*weight (3*weight a)=9*weight a+1

theorem SmallStep.discount (g : SmallStep s a) (d : U s) :
    ∃ x, Cheaper s a x := by
  rcases g with ⟨v,_,x,b,_⟩|⟨y,p,h,w⟩|⟨v,r,x,_,_,_,_,b,_⟩
  · exact ⟨x,b⟩
  · exact missing_discount d p h w
  exact ⟨x,b⟩

theorem Break.seven_failure (b : Break s a) (e : a=8*r-1) (h : 0<r) :
    weight a=12*r-1 ∧ ¬s.P (3*r-1) := by
  have i : Inv s.P := inv
  refine ⟨weight_eq (k:=1) (by omega) (by norm_num;omega),?_⟩
  intro z
  apply b.high
  apply from_five i (by omega) b.low
  rwa [show 3*a-5=2*(2*(2*(3*r-1))) by omega,halves i,halves i,halves i]

theorem spill_break (d : U s) (f : Loss s.P v) (b : Break s v)
    (e : 4*v+1=3*weight a) (o : v%4=3) : SmallStep s a := by
  by_cases p : v%8=7
  · let r:=(v+1)/8
    have g : v=8*r-1 := by unfold r;omega
    have h : 0<r:=by omega
    have q:=(b.seven_failure g h).2
    exact .inr (.inl ⟨_,by omega,q,by omega⟩)
  obtain ⟨r,u⟩ : ∃ r, 3*v=8*r+1:=⟨(3*v-1)/8,by omega⟩
  obtain ⟨h,_,m,_⟩:=b.v_one u
  by_cases c : s.P r
  · have z : Loss s.P r := ⟨h,c,m⟩
    obtain ⟨x,y,j,k⟩:=z.actual
    exact .inr (.inr ⟨v,r,x,f,b,u,z,⟨y,y.block d,by omega,by omega⟩,j⟩)
  exact .inr (.inl ⟨_,h,c,by omega⟩)

theorem spill_missing (d : U s) (f : Missing s.P v) (w : Break s (4*v+1))
    (e : 4*v+1=3*weight a) (u : 9*a=16*v+1) (o : v%4=3) :
    Expansion s a v := by
  have l:=(exit_prices (paid_three_exit (P:=s.P) inv f.last f.middle)).1
  rw [e] at w
  refine ⟨by omega,u,e,f,w,w.block d,by omega,?_⟩
  have z : weight (3*weight a)=(9*weight a+1)/8 :=
    weight_eq (k:=3) (by omega) (by norm_num;omega)
  omega

theorem eleven_choice (d : U s) (f : Loss s.P v)
    (e : 4*v+1=3*weight a) (u : 9*a=16*v+1) :
    SmallStep s a ∨ Expansion s a v := by
  by_cases z : v%4=3
  · rcases f.single (by omega) with b|⟨m,w⟩
    · exact .inl (spill_break d f b e z)
    exact .inr (spill_missing d m w e u z)
  exact .inl (.inl ⟨v,direct_eleven d f e z⟩)

theorem Break.step_or_expand (b : Break s a) (d : U s) :
    SmallStep s a ∨ 3*a%8=7 ∨ ∃ v, Expansion s a v := by
  have g:=b.odd
  by_cases p : 3*a%8=7
  · exact .inr (.inl p)
  rcases (show 3*a%8=5 ∨ 3*a%8=1 ∨ 3*a%16=3 ∨ 3*a%16=11 by omega)
      with p|p|p|p
  · obtain ⟨r,e,h⟩ : ∃ r, a=8*r-1 ∧ 0<r:=⟨(a+1)/8,by omega⟩
    obtain ⟨w,z⟩:=b.seven_failure e h
    exact .inl (.inr (.inl ⟨_,by omega,z,by omega⟩))
  · obtain ⟨v,e⟩ : ∃ v, 3*a=8*v+1:=⟨(3*a-1)/8,by omega⟩
    obtain ⟨h,w,n,_⟩:=b.v_one e
    by_cases y : s.P v
    · exact .inl (.inl ⟨v,direct_one d ⟨h,y,n⟩ w⟩)
    exact .inl (.inr (.inl ⟨v,h,y,by omega⟩))
  · obtain ⟨v,e⟩ : ∃ v, a=4*v+1:=⟨(a-1)/4,by omega⟩
    obtain ⟨h,w,n,_⟩:=b.v_three d e p
    by_cases y : s.P v
    · exact .inl (.inl ⟨v,direct_three d ⟨h,y,n⟩ w⟩)
    exact .inl (.inr (.inl ⟨v,h,y,by omega⟩))
  obtain ⟨v,e⟩ : ∃ v, 9*a=16*v+1:=⟨(9*a-1)/16,by omega⟩
  obtain ⟨h,w,n,_⟩:=b.v_eleven e
  by_cases y : s.P v
  · exact (eleven_choice d ⟨h,y,n⟩ (a:=a) (by omega) e).imp_right
      (fun j => .inr ⟨v,j⟩)
  exact .inl (.inr (.inl ⟨v,h,y,by omega⟩))

theorem Break.discount (b : Break s a) (d : U s)
    (o : 3*a%8≠7) (l : 3*a%128≠123) : ∃ x, Cheaper s a x := by
  rcases b.step_or_expand d with h|h|⟨v,w⟩
  · exact h.discount d
  · exact False.elim (o h)
  exact False.elim (l w.shape)

#print axioms SmallStep.discount
#print axioms Break.seven_failure
#print axioms spill_break
#print axioms spill_missing
#print axioms eleven_choice
#print axioms Break.step_or_expand
#print axioms Break.discount
end CollatzConjecture.PowerPairedPropagation
