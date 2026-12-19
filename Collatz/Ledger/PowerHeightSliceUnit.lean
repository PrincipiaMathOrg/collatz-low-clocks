import Collatz.Ledger.PowerHeightUnit
import Collatz.Ledger.PowerHeightSlice

/-!
# One required upper comparison per surviving odd ternary unit

The inner induction still has all earlier calls at the same buyer.
Any occurrence of the same unit gives the same upper argument even
if the original buyers and their demand conditions differ.
-/
namespace CollatzConjecture.PowerHeightSliceUnit
open PowerHeightBand (Live index)
open PowerHeightUnit (Address Task Work upper)
open PowerHeightSlice (buyer)
open PowerHeightSliceTable (Source)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 84000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 8200

variable {t i j u n : ℕ}

def At (P : ℕ → Prop) :=
  ∀ n, Demand (buyer n) → Below rank P (buyer n) → Work (buyer n) (Source n) P

def Called (i u : ℕ) :=
  ∃ n t, Demand (buyer n) ∧ Live (buyer n) (Source n) t ∧ Address t i u

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ At ReachesOne := by
  rw [PowerHeightSlice.open_steps_iff]
  exact forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    (PowerHeightUnit.work_iff invariant).symm

theorem required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ i u, Called i u → Task ReachesOne i u := by
  constructor
  · intro ok i u h
    obtain ⟨n,t,act,live,a⟩:=h
    apply (PowerHeightUnit.normalize_unit invariant a).mp
    exact PowerHeightSlice.required_iff.mp ok _ ⟨n,t,act,live,rfl⟩
  intro h
  apply open_steps_iff.mpr
  intro n a _ t i u l p _
  exact h _ _ ⟨n,t,a,l,p⟩

theorem unique (a : Called i u) (b : Called j u) : i=j := by
  obtain ⟨n,t,_,_,x⟩:=a
  obtain ⟨m,v,_,_,y⟩:=b
  exact (PowerHeightUnit.unique x y).1

theorem profile (h : Called i u) :
    0 < i ∧ i < 64 ∧ 0 < u ∧ u%2=1 ∧ u%3≠0 ∧ (2^i*u)%729=262 := by
  obtain ⟨n,t,_,live,a⟩:=h
  obtain ⟨hi,p,o,r,e⟩:=a
  have b:=(PowerHeightSlice.bounds live.1).2.1
  have pos : 0 < i := by
    by_contra! z
    rw [show i=0 by omega,pow_zero,one_mul] at e
    unfold index at b
    unfold PowerHeightBand.col at e
    omega
  refine ⟨pos,hi,p,o,r,?_⟩
  rw [←e]
  unfold PowerHeightBand.col
  omega

#print axioms open_steps_iff
#print axioms required_iff
#print axioms unique
#print axioms profile
end CollatzConjecture.PowerHeightSliceUnit
