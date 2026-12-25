import Collatz.Community.Ledger.Row314FundedBasin
import Collatz.Community.Ledger.Row314OrbitRank
import Collatz.Community.Ledger.Row314MinimumRank

namespace CollatzConjecture.Row314BasinPrice
open Row314CriticalTransfer (Active Valid Inv Distinct)
open Row314CommonRank (Below)
open Row314OrbitRank (Origin Agree single)
open Row314UnitSingle (Root Early)
open Row314FundedBasin (Path)
open Row314MinimumRank (Paid)
open TriplingReceiverUnionGraph (Edge)
open private price from Collatz.Community.Ledger.Row314FundedBasin
open Relation
open ThreeLowPairRank (Q)

set_option maxHeartbeats 27000000
set_option maxRecDepth 42000

variable {V W : ℕ → ℕ} {n m b c k x : ℕ} {P : ℕ → Prop}

def Escape (V : ℕ → ℕ) (k n : ℕ) := ∃ z, Early n z ∧ Path V k n z

def Uses (V : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop) :=
  ∀ c, 0<c → c%9=1 → V c<k → Q P c

theorem semantics (r : Root n) :
    Escape V k n ↔ (∀ P, Row314CriticalTransfer.Inv P → Uses V k P → Agree P n → (P n ↔ P 1)) := by
  constructor
  · rintro ⟨z,⟨p,u,l⟩,h⟩ F i all a
    exact (Row314FundedBasin.label i all h).trans (a z p u l)
  intro solve
  by_contra no
  let E := Edge (price V k) 0 (fun _ => True)
  let A := EqvGen E n
  have move {x y : ℕ} (edge : E x y) : A x ↔ A y := by
    have j := EqvGen.rel _ _ edge
    exact ⟨fun p => EqvGen.trans _ _ _ p j,fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ j)⟩
  have inv : Inv A := fun _ => move (.inl rfl)
  have all : Uses V k A := by
    intro c p u l
    exact move (.inr ⟨trivial,p,u,by simpa [price,p.ne'] using l,rfl⟩)
  have none : ∀ z, Early n z → ¬A z := fun z e g => no ⟨z,e,g⟩
  have one := none 1 ⟨by decide,by decide,r.1⟩
  have agree : Agree A n := fun z p u l => iff_of_false (none z ⟨p,u,l⟩) one
  exact one ((solve A inv all agree).mp (EqvGen.refl _))

theorem escape_iff (q : Origin V b n) :
    Escape V k n ↔ V b < k := by
  rw [semantics q.root]
  constructor
  · intro sol
    obtain ⟨P,i,l,_,f⟩ := q.obstruction
    exact lt_of_not_ge (fun hi => f.differs (sol P i (fun d p u e =>
      l d p u (e.trans_le hi)) f.prior))
  intro ok P i uses a
  obtain ⟨d,h,t⟩ := q.link single
  have left : Below V P b := fun x p u e => uses x p u (e.trans ok)
  have right : Below (Row314OrbitRank.rank single) P d := by
    apply (Row314OrbitRank.below_iff single i d).mpr
    rw [(Row314OrbitRank.at_root q.root h).1]
    exact a
  have gate := uses b t.first.1 t.first.2 ok
  exact (Row314OrbitRank.pinned i q.root h right).mp ((t.agreement i left right).mp gate)

def Without (V : ℕ → ℕ) (b x : ℕ) := if x=b then V b+1 else V x

theorem necessary (s : Distinct V) (q : Origin V b n) :
    ¬ Escape (Without V b) (V b+1) n := by
  obtain ⟨P,i,l,_,f⟩ := q.obstruction
  have use : Uses (Without V b) (V b+1) P := by
    intro c p u e
    have ne : c≠b := by intro eq;subst c;simp [Without] at e
    rw [Without,if_neg ne] at e
    rcases (Nat.lt_succ_iff.mp e).eq_or_lt with eq|lt
    · by_contra no
      have a : Active V c := ⟨⟨p,u⟩,P,i,fun x q v t => l x q v (t.trans_eq eq),no⟩
      exact ne (s a (show Active V b by obtain ⟨_,g,_⟩ := q;exact g.active) eq)
    exact l c p u lt
  exact fun yes => f.differs ((semantics q.root).mp yes P i use f.prior)

theorem first (s : Distinct V) (q : Origin V b n) :
    Escape V (V b+1) n ∧ ¬Escape V (V b) n ∧ ¬Escape (Without V b) (V b+1) n :=
  ⟨(escape_iff q).mpr (Nat.lt_succ_self _),fun e => (lt_irrefl _ ((escape_iff q).mp e)),necessary s q⟩

theorem pinned (s : Distinct V) (r : Root n) (a : Active V b) :
    Origin V b n ↔ Escape V (V b+1) n ∧ ¬Escape V (V b) n := by
  constructor
  · exact fun q => ⟨(first s q).1,(first s q).2.1⟩
  rintro ⟨go,no⟩
  obtain ⟨c,q,_⟩ := Row314OrbitRank.represented s r
  have high := (escape_iff q).mp go
  have lo : ¬V c < V b := fun l => no ((escape_iff q).mpr l)
  have ac : Active V c := by obtain ⟨_,g,_⟩ := q;exact g.active
  have eq : c=b := s ac a (by omega)
  exact eq ▸ q

/-- A replacement order changes the first exit cost by exactly the
comparison of the two assigned gates, even for unrelated price scales. -/
theorem transfer (q : Origin V b n) (t : Origin W c n) :
    (∀ i, Escape V i n → Escape W i n) ↔ W c ≤ V b := by
  constructor
  · intro h
    exact Nat.lt_succ_iff.mp ((escape_iff t).mp
      (h (V b+1) ((escape_iff q).mpr (Nat.lt_succ_self _))))
  exact fun le _ go => (escape_iff t).mpr (le.trans_lt ((escape_iff q).mp go))

/-- The path in an elimination proof may depend on the issuing unit. -/
theorem deletion (v : Valid b) :
    Paid V b ↔ ∀ n, Origin V b n → Escape V (V b) n := by
  rw [Row314MinimumRank.paid_iff v]
  constructor
  · intro no n q
    obtain ⟨_,g,_⟩ := q
    exact (no g.active).elim
  intro h a
  obtain ⟨n,q,_⟩ := Row314OrbitRank.assigned a
  exact lt_irrefl _ ((escape_iff q).mp (h n q))

#print axioms semantics
#print axioms escape_iff
#print axioms necessary
#print axioms first
#print axioms pinned
#print axioms transfer
#print axioms deletion
end CollatzConjecture.Row314BasinPrice
