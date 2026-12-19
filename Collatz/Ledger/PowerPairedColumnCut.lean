import Collatz.Ledger.PowerPairedColumn

/-!
# Purchases on the common strict label

Use the same paired join at every level. The last comparison is
ordinary, so the largest call is priced at (X-4)/12.
-/
namespace CollatzConjecture.PowerPairedColumn
open PowerPairedLists (Prices Chosen Cross Goal)
open PowerPairedThird (Tree inv early minfail)
open PowerShortWitness (Missing)
open PowerAdjacentRules (Slot)
open PowerLeftRay (iterate)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65000
variable {d b a x z y m w u c e f j k D X s n p q : ℕ} {t : Slot → ℕ}

/-- Meet a column with any successful input and any target. -/
theorem purchase (hi : 1 < m) (out : Goal x z m y t w u c e f n)
    (pay : Tree d b a x z m t w u c e f s)
    (left : shortcutStep^[p] s=shortcutStep^[q] X)
    (right : ∃ l r, shortcutStep^[l] n=shortcutStep^[r] (X-1))
    (h : Exit D) (r : X=2*4^k*D) (v : X%3=1)
    (lt : X < 12*w+4) (fee : D ≤ PowerPairedUnit.edge m w) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have i := minfail hi no
  have h₀:=(iterate inv p s).mp pay
  rw [left] at h₀
  have h₁:=buy inv i early h r v ((iterate inv q X).mpr h₀) lt fee
  obtain ⟨l,r,h₂⟩:=right
  apply no
  refine ⟨n,out,(iterate inv l n).mpr ?_⟩
  rw [h₂]
  exact (iterate inv r (X-1)).mp h₁

theorem cross (hi : 1 < m) (o : w%2=1) (r : Chosen w u c e f (32*j+23))
    (s : 2*(32*j+23)<3*w) (h : Deep j) : Cross d b a y x z m t w u c e f := by
  by_contra no
  have g : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  exact close inv (minfail hi no) early g s h
    ⟨by omega,.start r,fun n => no ⟨_,.inr (.inr ⟨_,r,rfl⟩),n⟩,.last r⟩

theorem first (hi : 1 < m) (r : w=32*j+23) (h : Deep j) :
    Cross d b a y x z m t w u c e f :=
  cross hi (by omega) (.inl r.symm) (by omega) h

/-- At the 81 | w+7 residual the second price is always available. -/
theorem second (hi : 1 < m) (g : Prices m x t w u c e f) (v : (w+7)%81=0)
    (r : c=32*j+23) (h : Deep j) : Cross d b a y x z m t w u c e f := by
  by_cases room : 3*w≤2*c
  · exact PowerPairedStripe.cross hi g v room
  exact cross hi g.odd (.inr (.inr (.inl r.symm))) (by omega) h

/-- Exact a=11 example. The class projects to 2,472 entries of P052. -/
theorem family (hi : 1 < m) (r : w=131072*n+86167) :
    Cross d b a y x z m t w u c e f := by
  refine first hi (j:=4096*n+2692) (by omega)
    ⟨6,108*n+71,by norm_num;omega,by norm_num;omega⟩

#print axioms purchase
#print axioms cross
#print axioms first
#print axioms second
#print axioms family
end CollatzConjecture.PowerPairedColumn
