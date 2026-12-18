import Collatz.Ledger.PowerSquareWindow

/-!
# Only the smaller direction needs a short position

The same physical labels and prices from PowerTwinBoundary apply.
For the smaller threshold, use either the last six positions with
an extra restriction at the first one, or five reverse heights.
-/
namespace CollatzConjecture.PowerSquareFirst
open PowerDirectedPrice (Arms oriented)
open PowerTwinPrice (Reach Label Site Corner Buy start corner site closed)
open PowerShiftWindow (Free)
open PowerPhaseBoundary (Demand)
open PowerSixBand (First)
open Row314CriticalTransfer (Active)
open PowerTradedRank (rank)
open Row314TowerZero (minus_line)
set_option maxHeartbeats 5300000
set_option maxRecDepth 65000

variable {d b a y x z h t k l j : ℕ}

structure Limit (d b a x z h t k l : ℕ) : Prop where
  price : ∀ m, First (Label d b a x z) m → 9*(min x z) ≤ 40*m
  up : x<z → h ≤ k+5 ∧ (k=0 → h ≤ 4) ∧ Free h t 6
  down : z<x → l ≤ 5 ∧ ¬3^4 ∣ z

theorem limit (g : Corner d b a y x z) (f : Site d b a y x z h t k l j)
    (no : ¬Buy d b a x z t k j) : Limit d b a x z h t k l := by
  obtain ⟨m,u,r,v,w,n,c,e,_,_,_,_,_,q,_,_,p,b₀⟩:=f.filters
  have a₀:=square d b a x z
  have i:=q.inv
  have o : Label d b a x z 1 := .one
  refine ⟨fun _ y => bound i y a₀,?_,?_⟩
  · intro lt
    rw [min_eq_left lt.le] at a₀
    have t₀ : 0<t := by have := p.odd;omega
    have w₀ : ¬Label d b a x z (3^k*t-1) := fun h => no (.inr (.inl (.inl h)))
    have b₁ : h ≤ k+5 := by
      by_contra! e₀
      exact w₀ (tower i o a₀ p.base t₀ (by omega) p.valid)
    refine ⟨b₁,?_,forward_free i o a₀ p.base t₀ g.up.1.2.2⟩
    intro h₀
    by_contra! u₀
    have eq:=p.base
    rw [show h=5 by omega] at eq
    have y:=f.paid
    rw [h₀,pow_zero,one_mul] at y w₀
    exact w₀ (five i o a₀ eq p.odd y)
  intro lt
  rw [min_eq_right lt.le] at a₀
  have u₀ : ¬Label d b a x z j := fun h => no (.inr (.inr h))
  exact ⟨reverse_limit i o a₀ b₀.base b₀.odd f.legs.down_in u₀,
    valuation q.ordinary g.down.1 (bound i q.ordinary a₀) a₀⟩

theorem at_active (g : Active rank d) :
    ∃ b a y x z h t k l j, Site d b a y x z h t k l j ∧
      Limit d b a x z h t k l ∧ ¬Buy d b a x z t k j := by
  obtain ⟨b,s,_⟩:=PowerTradedStage.source g
  obtain ⟨a,y,e,p⟩:=oriented s
  obtain ⟨x,z,t⟩:=corner (e.positive g.1.1) (start p)
  obtain ⟨h,v,k,l,j,f,no⟩:=site s e t
  exact ⟨b,a,y,x,z,h,v,k,l,j,f,limit t f no,no⟩

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h t k l j, Demand d → Site d b a y x z h t k l j →
      Limit d b a x z h t k l → Buy d b a x z t k j := by
  constructor
  · exact fun ok _ _ _ _ _ _ _ _ _ _ _ f s _ => PowerTwinPrice.joint_iff.mp ok
      _ _ _ _ _ _ _ _ _ _ _ f s
  intro solve
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d a _
  obtain ⟨b,s,y,x,z,h,t,k,l,j,g,q,v⟩:=at_active (PowerPhaseBoundary.exact_demand.mpr a)
  exact (v (solve d b s y x z h t k l j a g q)).elim

#print axioms limit
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerSquareFirst
