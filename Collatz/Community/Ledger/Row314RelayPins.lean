import Collatz.Community.Ledger.Row314RelayBeam

/-!
Any list of directed positions on the 20 gate may be used, including
progressions with varying trit valuation. Buyers use the natural order on
their positions. Other comparisons use the first finite sufficient receipt.
-/
namespace CollatzConjecture.Row314RelayPins
open Row314CriticalTransfer (Inv Valid)
open Row314RelayArrows (Plan Arrow All Prior Active Below Cover)
open Row314RelayLattice (AtE right)
open Row314RelayBeam (One price physical)
open Row314RelayCenters (Ask)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

def paidAt (S : Plan) (b : ℕ) (s : Bool) := ∃ u, S u s ∧ b=price u
def Given (S : Plan) (P : ℕ → Prop) := ∀ u s, S u s → One P s u
def Earlier (S : Plan) (P : ℕ → Prop) (u : ℕ) :=
  ∀ v r, S v r → v< u → One P r v
structure Enough (S : Plan) : Prop where
  canon : ∀ u s, S u s → u%4≠0
  same : ∀ u s r, S u s → S u r → s=r
  full : ∀ P : ℕ → Prop, Inv P → Given S P → ∀ v, AtE P v

variable {S : Plan} {P : ℕ → Prop} {u v b : ℕ} {s r : Bool}

theorem subset (a : Enough S) (h : paidAt S b s) : Ask b := by
  obtain ⟨u,q,rfl⟩:=h
  refine ⟨u,a.canon _ _ q,?_⟩
  unfold price Row314RelayPositive.B Row314RelayLattice.E
  omega

theorem law (i : Inv P) : All (paidAt S) P ↔ Given S P := by
  constructor
  · intro h u s p
    exact (physical i s u).mp (h _ _ ⟨u,p,rfl⟩)
  rintro h b s ⟨u,p,rfl⟩
  exact (physical i s u).mpr (h u s p)

theorem cover (a : Enough S) : Cover (paidAt S) where
  valid := by
    rintro _ _ ⟨u,p,rfl⟩
    unfold price
    constructor <;> omega
  unique := by
    rintro b s r ⟨u,h,e⟩ ⟨v,g,f⟩
    have l : u=v := by unfold price at e f;omega
    subst v
    exact a.same _ _ _ h g
  total := by
    intro P i h b e
    apply Row314RelayCenters.cover.total b e P i
    rintro _ ⟨u,_,rfl⟩
    exact (right i u).mpr (a.full P i ((law i).mp h) u)

theorem prior (i : Inv P) :
    Prior (paidAt S) P (price u) ↔ Earlier S P u := by
  constructor
  · intro h v r g m
    apply (physical i r v).mp
    exact h _ _ ⟨v,g,rfl⟩ (by unfold price;omega)
  rintro h b s ⟨v,g,rfl⟩ l
  exact (physical i s v).mpr (h v s g (by unfold price at l;omega))

theorem budget (a : Enough S) (i : Inv P) (h : S u s) :
    Below (paidAt S) P (price u) s ↔ Earlier S P u :=
  (Row314RelayArrows.budget (cover a) i ⟨u,h,rfl⟩).trans (prior i)

def Remaining (S : Plan) (P : ℕ → Prop) :=
  ∀ u s, S u s → Active (paidAt S) (price u) s →
    Earlier S P u → One P s u

theorem open_steps_iff (a : Enough S) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining S ReachesOne := by
  rw [Row314RelayArrows.open_steps_iff (cover a)]
  have i:=OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  constructor
  · intro h u s _ e f
    exact (physical i s u).mp (h _ _ e ((prior i).mpr f))
  intro h b s e f
  obtain ⟨u,g,rfl⟩:=Row314RelayArrows.selected (cover a) e
  exact (physical i s u).mpr (h u s g e ((prior i).mp f))

#print axioms subset
#print axioms law
#print axioms cover
#print axioms prior
#print axioms budget
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayPins
