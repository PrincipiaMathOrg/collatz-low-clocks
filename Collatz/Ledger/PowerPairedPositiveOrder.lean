import Collatz.Ledger.PowerPairedPositiveFirst

/-!
# Only a positive tripling or a signed panel can be first

This removes the former pure alternative from the final disjunction.
The same column is retained to pay neighbours at the surviving case.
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


structure WithPositive (s : Data) (r n : ℕ) : Prop extends FiveRow s.P (3^n*r) where
  multiples : ∀ i, i≤n+1 → s.P (3^i*r)

structure PositiveRow (s : Data) (v j : ℕ) : Prop where
  small : 2^40*v≤ s.m
  tall : 26≤j
  stop : Break s (3^(j-1)*v)
  denied : ¬Grant s (3^(j-1)*v)
  pure : ∀ i, 1 ≤ i → i+2≤j → s.P (3^i*v-1)
  panels : ∀ i, 1 ≤ i → i+2≤j → FivePanel s.P (3^i*v)

theorem FirstFive.with_positive (m : FirstFive s r n) (d : U s)
    (f : FirstColumn s t k) (g : FirstPositive s v j)
    (p : r<v ∨ (r=v ∧ n+1<j)) :
    (r<toll t ∨ (r=toll t ∧ n≤k)) ∧ WithPositive s r n := by
  have w:=f.before_three d m g
  have q : r<toll t ∨ (r=toll t ∧ n≤k) := by omega
  refine ⟨q,m.row d f q,?_⟩
  intro i h
  rcases p with l|⟨rfl,u⟩
  · exact g.lower _ _ m.odd l
  exact g.before _ (by omega)

theorem FirstPositive.with_signed (g : FirstPositive s v j) (d : U s)
    (f : FirstColumn s t k) (m : FirstFive s r n)
    (p : v<r ∨ (v=r ∧ j≤n+1)) :
    (v<toll t ∨ (v=toll t ∧ j≤k+2)) ∧ PositiveRow s v j := by
  have w:=f.before_three d m g
  have q : v<toll t ∨ (v=toll t ∧ j≤k+2) := by omega
  have l : 2^40*v≤ s.m :=
    (Nat.mul_le_mul_left _ (show v≤r by omega)).trans m.small
  have h:=g.tall d l
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  obtain ⟨a,b⟩:=g.stop d
  refine ⟨q,l,h,by simpa using a,by simpa using b,?_,?_⟩
  · intro z hi e
    have o:=g.odd
    exact f.line d (by omega) (by omega) hi
  intro z hi e
  rcases p with lt|⟨rfl,r₀⟩
  · exact m.lower _ _ g.odd lt hi
  exact m.before z hi (by omega)

theorem signed_or_positive (d : U s) (h : Reverse s q) :
    ∃ t k r n v j, FirstColumn s t k ∧ FirstFive s r n ∧ r≤q ∧
      FirstPositive s v j ∧
      (((r<v ∨ (r=v ∧ n+1<j)) ∧
        (r<toll t ∨ (r=toll t ∧ n≤k)) ∧ WithPositive s r n) ∨
       ((v<r ∨ (v=r ∧ j≤n+1)) ∧
        (v<toll t ∨ (v=toll t ∧ j≤k+2)) ∧ PositiveRow s v j)) := by
  obtain ⟨t,k,r,n,f,m,c⟩:=joint_minima d h
  obtain ⟨v,j,g⟩:=first_positive d
  refine ⟨t,k,r,n,v,j,f,m,c,g,?_⟩
  by_cases p : r<v ∨ (r=v ∧ n+1<j)
  · exact .inl ⟨p,m.with_positive d f g p⟩
  have a : v<r ∨ (v=r ∧ j≤n+1) := by omega
  exact .inr ⟨a,g.with_signed d f m a⟩

theorem PositiveRow.neighbours (f : PositiveRow s v j) (g : FirstPositive s v j) :
    s.P (3^j*v-10) ∧ s.P (3^j*v-7) ∧ s.P (3^j*v-5) ∧ s.P (3^j*v+1) ∧
    s.P (3^(j-1)*v-2) ∧ s.P (3^(j-2)*v-1) := by
  have h:=f.tall
  have p:=f.panels (j-2) (by omega) (by omega)
  unfold FivePanel at p
  have a : 9*(3^(j-2)*v)=3^j*v := by
    rw [←mul_assoc,show (9:ℕ)=3^2 by decide,←pow_add,show 2+(j-2)=j by omega]
  rw [a] at p
  have z:=odd_three g.odd (j-1)
  have b : 3*(3^(j-1)*v)=3^j*v := by
    rw [←mul_assoc,←pow_succ',show j-1+1=j by omega]
  have i : Inv s.P:=inv
  refine ⟨p.1,p.2.1,p.2.2,?_,?_,f.pure _ (by omega) (by omega)⟩
  · apply (half i (n:=(3^j*v+1)/2) (by omega)).mpr
    exact (turn i z (by omega)).mp (g.before (j-1) (by omega))
  have c : 3*(3^(j-2)*v)=3^(j-1)*v := by
    rw [←mul_assoc,←pow_succ',show j-2+1=j-1 by omega]
  rw [←c]
  exact (five_clock i (odd_three g.odd (j-2))).mpr (by rw [a];exact p.2.2)

#print axioms FirstFive.with_positive
#print axioms FirstPositive.with_signed
#print axioms signed_or_positive
#print axioms PositiveRow.neighbours
end CollatzConjecture.PowerPairedPropagation
