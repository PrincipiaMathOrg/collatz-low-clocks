import Collatz.Community.Routes.TriplingDescent

/-! The thirteen arithmetic rows of the upper-first, shallow-depth tripling branch.
The progression parameter is unbounded. The remaining-cover hypotheses stay in the
row obligations. Only the definitions of the open route are used. -/
namespace CollatzConjecture.TriplingUpperFirstShallowFrontier
open Routes.TriplingDescent

structure Row where
  d : ℕ
  D : ℕ
  g : ℕ
  firstOdd : ℕ
  deriving DecidableEq

/-- The secondary width on each row is its upper clock `g`. The last entry is
 the first admitted odd value of the lower difference cofactor, modulo 18. -/
def row : Fin 13 → Row := ![
  ⟨1,3,2,5⟩, ⟨1,3,3,7⟩, ⟨1,4,2,1⟩, ⟨1,4,3,5⟩,
  ⟨2,4,2,15⟩, ⟨2,4,3,3⟩, ⟨2,5,2,1⟩, ⟨3,5,2,17⟩,
  ⟨3,6,2,13⟩, ⟨4,6,2,3⟩, ⟨4,7,2,7⟩, ⟨4,7,3,17⟩, ⟨4,7,4,13⟩]

def Row.head (r : Row) : ℕ := 1+2*(r.D%2)

def Row.parent (r : Row) (k : ℕ) : ℕ :=
  2^r.d*(r.head+2^r.g*r.firstOdd) + (18*2^r.d*2^r.g)*k

private theorem catalogue : ∀ (d : Fin 5) (D : Fin 8) (g : Fin 6) (v : Fin 4),
    1≤d.val → (D.val=d.val+2 ∨ D.val=d.val+3) → 2≤g.val →
    (3^D.val*v.val)%2^(g.val+1)=1 → ∃ i : Fin 13,
      (row i).d=d.val ∧ (row i).D=D.val ∧ (row i).g=g.val ∧ (row i).head=v.val := by
  decide +kernel

private theorem admission_table : ∀ (i : Fin 13) (v : Fin 18), v.val%2=1 →
    (2^(row i).d*((row i).head+2^(row i).g*v.val))%9=1 → v.val=(row i).firstOdd := by
  decide +kernel

/-- Classify the *supplied* physical witnesses, keeping both occurrences of the clock. -/
theorem witness_row {b d u g v s a z : ℕ}
    (pr : TriplingFiniteUpperParameters b d u g v) (hd : 1≤d ∧ d≤4)
    (ref : 3^(triplingFiniteUpperPhase d u)*(u%4)=1+2^a*z) (before : g<a) (width : s=g) :
    ∃ i : Fin 13, (row i).d=d ∧ (row i).D=triplingFiniteUpperPhase d u ∧
      (row i).g=g ∧ s=(row i).g ∧ (row i).head=u%4 := by
  let D:=triplingFiniteUpperPhase d u
  have ph : D=d+2 ∨ D=d+3 := by unfold D triplingFiniteUpperPhase; split <;> simp_all
  have rlt:=Nat.mod_lt u (by decide : 0<4)
  have residue (j : ℕ) (hj : j≤a) (pos : 1<2^j) : (3^D*(u%4))%2^j=1 := by
    obtain ⟨k,hk⟩:=Nat.pow_dvd_pow 2 hj
    rw [show 3^D*(u%4)=1+2^a*z from ref,hk,Nat.mul_assoc,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pos]
  have glt : g<6 := by
    by_contra! h
    have finite : ∀ (D : Fin 8) (r : Fin 4), 3≤D.val → (3^D.val*r.val)%64≠1 := by decide
    exact finite ⟨D,by omega⟩ ⟨u%4,rlt⟩ (show 3≤D by omega) (residue 6 (by omega) (by decide))
  obtain ⟨i,id,iD,ig,ir⟩:=catalogue ⟨d,by omega⟩ ⟨D,by omega⟩ ⟨g,glt⟩ ⟨u%4,rlt⟩
    hd.1 ph pr.halving_ge (residue (g+1) (by omega) (Nat.one_lt_pow (by omega) (by decide)))
  exact ⟨i,id,iD,ig,width.trans ig.symm,ir⟩

/-- Every point in the branch has an explicit binary progression and an odd
 lower difference cofactor, even before imposing parent admission modulo nine. -/
theorem branch_frontier {b : ℕ} (branch : JointBranch 0 1 b) :
    ∃ (i : Fin 13) (t : ℕ), Odd t ∧ b=2^(row i).d*((row i).head+2^(row i).g*t) := by
  obtain ⟨d,u,g,v,s,t,a,z,pr,_,splitu,odd,_,ref,_,order,depth⟩:=branch
  have upper : g<a ∧ s=g := by simpa using order
  have shallow : 1≤d ∧ d≤4 := by simpa using depth
  obtain ⟨i,id,_,ig,is',ih⟩:=witness_row pr shallow ref upper.1 upper.2
  exact ⟨i,t,odd,by rw [id,←is',ih,←splitu,←pr.base]⟩

/-- On the admitted branch these are the thirteen explicit progressions
 `row i |>.parent k`, with lower difference cofactor `(row i).firstOdd+18*k`. -/
theorem admitted_frontier {b : ℕ} (admitted : b%9=1) (branch : JointBranch 0 1 b) :
    ∃ (i : Fin 13) (k : ℕ), b=(row i).parent k := by
  obtain ⟨i,t,ot,h⟩:=branch_frontier branch
  let r:=row i
  have sum : t=t%18+18*(t/18) := (Nat.mod_add_div ..).symm
  have eq : b=2^r.d*(r.head+2^r.g*(t%18))+9*(2*2^r.d*2^r.g*(t/18)) := by
    calc
      b = 2^r.d*(r.head+2^r.g*t) := h
      _ = 2^r.d*(r.head+2^r.g*(t%18+18*(t/18))) := by conv_lhs => rw [sum]
      _ = _ := by ring
  have rem : (2^r.d*(r.head+2^r.g*(t%18)))%9=1 := by omega
  have odd : (t%18)%2=1 := by rw [Nat.mod_mod_of_dvd t (by decide : 2∣18)]; exact Nat.odd_iff.mp ot
  have first := admission_table i ⟨t%18,Nat.mod_lt _ (by decide)⟩ odd rem
  refine ⟨i,t/18,?_⟩
  change t%18=r.firstOdd at first
  rw [first] at eq
  change b=2^r.d*(r.head+2^r.g*r.firstOdd)+(18*2^r.d*2^r.g)*(t/18)
  rw [eq];ring

/-- A row comparison retains the route's exact invariant, rank and remaining predicates. -/
def RowStep (i : Fin 13) : Prop := ∀ k : ℕ, let b:=(row i).parent k
  ¬TriplingShallowAdaptiveCovered b → TriplingJointReturnRemaining b →
  TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
  (ReachesOne b ↔ ReachesOne (9*b-1))

/-- The thirteen row obligations suffice for the open shallow upper-first branch. -/
theorem branchStep_of_rows (rows : ∀ i : Fin 13, RowStep i) : BranchStep 0 1 := by
  intro b _ admitted uncovered remaining branch below
  obtain ⟨i,k,rfl⟩:=admitted_frontier admitted branch
  exact rows i k uncovered remaining below

#print axioms witness_row
#print axioms branch_frontier
#print axioms admitted_frontier
#print axioms branchStep_of_rows
end CollatzConjecture.TriplingUpperFirstShallowFrontier
