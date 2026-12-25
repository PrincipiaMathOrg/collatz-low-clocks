import Collatz.Community.Ledger.Row314OrbitRank
import Collatz.Community.Ledger.Row314MinimumRank
import Collatz.Community.Ledger.Row314FundedBasin

namespace CollatzConjecture.Row314BasinMinimum
open Row314CommonRank (Below)
open Row314CriticalTransfer (Valid Inv Active)
open Row314OrbitRank (Origin Agree single)
open Row314MinimumRank (Paid)
open Row314FundedBasin (Path)
open private price from Collatz.Community.Ledger.Row314FundedBasin
open TriplingReceiverUnionGraph (Edge)
open Relation
open ThreeLowPairRank (Q)
set_option maxHeartbeats 34000000
set_option maxRecDepth 48000

variable {V : ℕ → ℕ} {b n m x y z : ℕ} {P : ℕ → Prop}

def Along (V : ℕ → ℕ) (b x y : ℕ) : Prop :=
  ∀ P, Row314CriticalTransfer.Inv P → Below V P b → (P x ↔ P y)

theorem same (V : ℕ → ℕ) (b x : ℕ) : Along V b x x := fun _ _ _ => Iff.rfl

theorem Along.rev (e : Along V b x y) : Along V b y x :=
  fun _ i l => (e _ i l).symm

theorem Along.chain (e : Along V b x y) (f : Along V b y z) : Along V b x z :=
  fun _ i l => (e _ i l).trans (f _ i l)

theorem inv (V : ℕ → ℕ) (b x : ℕ) : Inv (Along V b x) := by
  intro i
  exact ⟨fun e P p l => (e P p l).trans (p i),fun e P p l => (e P p l).trans (p i).symm⟩

theorem below (V : ℕ → ℕ) (b x : ℕ) : Below V (Along V b x) b := by
  intro d p u lt
  exact ⟨fun e P i l => (e P i l).trans (l d p u lt),
    fun e P i l => (e P i l).trans (l d p u lt).symm⟩

theorem path_iff : Path V (V b) x y ↔ Along V b x y := by
  refine ⟨fun h _ i l => Row314FundedBasin.label i l h,?_⟩
  intro h
  let E := Edge (price V (V b)) 0 (fun _ => True)
  have move {a c : ℕ} (edge : E a c) : EqvGen E x a ↔ EqvGen E x c := by
    have go := EqvGen.rel _ _ edge
    exact ⟨fun p => EqvGen.trans _ _ _ p go,fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ go)⟩
  apply (h (EqvGen E x) (fun j => move (Or.inl rfl)) ?_).mp (EqvGen.refl _)
  intro c p u lt
  exact move (Or.inr ⟨trivial,p,u,by simpa [price,p.ne'] using lt,rfl⟩)

def Accessible (V : ℕ → ℕ) (b x z : ℕ) := 0<z ∧ z%3≠0 ∧ Along V b x z

theorem exists_small (V : ℕ → ℕ) (b : ℕ) (p : 0<x) :
    ∃ z, Accessible V b x z := by
  obtain ⟨z,a,u,_,e⟩ := Row314UnitCore.lift_to_unit (inv V b x) p
  exact ⟨z,a,u,e.mp (same V b x)⟩

noncomputable def least (V : ℕ → ℕ) (b x : ℕ) : ℕ := by
  classical
  exact if p : 0<x then Nat.find (exists_small V b p) else 0

theorem least_spec (V : ℕ → ℕ) (b : ℕ) (p : 0<x) :
    Accessible V b x (least V b x) := by
  classical
  rw [least,dif_pos p]
  exact Nat.find_spec _

theorem least_le (p : 0<x) (a : Accessible V b x z) : least V b x ≤ z := by
  classical
  rw [least,dif_pos p]
  exact Nat.find_min' _ a

theorem compare (p : 0<x) (r : 0<y) (e : Along V b x y) :
    least V b x ≤ least V b y := by
  obtain ⟨s,t,k⟩ := least_spec V b r
  exact least_le p ⟨s,t,e.chain k⟩

theorem eq_iff (p : 0<x) (r : 0<y) :
    least V b x=least V b y ↔ Along V b x y := by
  constructor
  · intro h
    have a := (least_spec V b p).2.2
    rw [h] at a
    exact a.chain (least_spec V b r).2.2.rev
  exact fun e => le_antisymm (compare p r e) (compare r p e.rev)

theorem paid (v : Valid b) :
    Paid V b ↔ least V b b=least V b (9*b-1) :=
  (eq_iff (V:=V) (b:=b) v.1 (by have := v.1; omega : 0 < 9*b-1)).symm

theorem active (v : Valid b) :
    Active V b ↔ least V b b ≠ least V b (9*b-1) := by
  exact ⟨fun a eq => (Row314MinimumRank.paid_iff v).mp ((paid v).mpr eq) a,
    fun ne => Classical.byContradiction (fun h => ne ((paid v).mp ((Row314MinimumRank.paid_iff v).mpr h)))⟩

theorem linked (q : Origin V b n) (i : Inv P) (l : Below V P b) (a : Agree P n) :
    Q P b ↔ (P n ↔ P 1) := by
  obtain ⟨d,p,h⟩ := q.link single
  have right : Below (Row314OrbitRank.rank single) P d := by
    apply (Row314OrbitRank.below_iff single i d).mpr
    rw [(Row314OrbitRank.at_root q.root p).1]
    exact a
  exact (h.agreement i l right).trans (Row314OrbitRank.pinned i q.root p right)

theorem origin_active (q : Origin V b n) : Active V b := by
  obtain ⟨_,h,_⟩ := q
  exact h.active

theorem root_value (q : Origin V b n) : least V b n=n := by
  have v := q.root
  have pos : 0<n := by have := v.1;omega
  obtain ⟨P,i,l,_,f⟩ := q.obstruction
  refine le_antisymm (least_le pos ⟨pos,v.2.1,same V b n⟩) ?_
  by_contra! lt
  obtain ⟨p,u,h⟩ := least_spec V b pos
  exact f.differs ((h P i l).trans (f.prior _ p u lt))

theorem zero_prior (V : ℕ → ℕ) (b : ℕ) (p : 0<x) (h : 1<n) (unit : n%3≠0) (lt : n<least V b x) :
    Agree (Along V b x) n ∧ (Along V b x n ↔ Along V b x 1) := by
  have small : ∀ z, 0<z → z%3≠0 → z≤n → ¬Along V b x z := by
    intro z s u e l
    exact lt.not_ge ((least_le p ⟨s,u,l⟩).trans e)
  have no := small 1 (by decide) (by decide) h.le
  constructor
  · exact fun z s u e => iff_of_false (small z s u e.le) no
  exact iff_of_false (small n (by omega) unit le_rfl) no

theorem max_eq (q : Origin V b n) :
    max (least V b b) (least V b (9*b-1))=n := by
  have a := origin_active q
  have p := a.1.1
  have r : 0<9*b-1 := by omega
  have ne := (active a.1).mp a
  have no : ¬Along V b b (9*b-1) := fun e => ne ((eq_iff p r).mpr e)
  refine le_antisymm (max_le ?_ ?_) ?_
  · by_contra! ht
    obtain ⟨s,t⟩ := zero_prior V b p q.root.1 q.root.2.1 ht
    exact no (((linked q (inv V b b) (below V b b) s).mpr t).mp (same V b b))
  · by_contra! ht
    obtain ⟨s,t⟩ := zero_prior V b r q.root.1 q.root.2.1 ht
    exact no (((linked q (inv V b (9*b-1)) (below V b (9*b-1)) s).mpr t).mpr (same V b (9*b-1))).rev
  by_contra! ht
  obtain ⟨P,i,l,bad,f⟩ := q.obstruction
  obtain ⟨u,v,w⟩ := least_spec V b p
  obtain ⟨u',v',w'⟩ := least_spec V b r
  have left := (w P i l).trans (f.prior _ u v ((le_max_left _ _).trans_lt ht))
  have right := (w' P i l).trans (f.prior _ u' v' ((le_max_right _ _).trans_lt ht))
  exact bad (left.trans right.symm)

theorem origin_iff (v : Valid b) :
    Origin V b n ↔ least V b b ≠ least V b (9*b-1) ∧
      max (least V b b) (least V b (9*b-1))=n := by
  constructor
  · exact fun q => ⟨(active v).mp (origin_active q),max_eq q⟩
  rintro ⟨ne,h⟩
  obtain ⟨m,q,_⟩ := Row314OrbitRank.assigned ((active v).mpr ne)
  have eq : m=n := (max_eq q).symm.trans h
  exact eq ▸ q

#print axioms path_iff
#print axioms least_spec
#print axioms least_le
#print axioms eq_iff
#print axioms paid
#print axioms active
#print axioms linked
#print axioms root_value
#print axioms max_eq
#print axioms origin_iff
end CollatzConjecture.Row314BasinMinimum
