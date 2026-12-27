import Collatz.Ledger.PowerHitSum

/-!
# Which indices miss the paid interval at their actual buyer?

On x=991+1458t either arm may use its own clock. For each t the
conclusion is simultaneous for all buyers B with x < 2^176 B.
The interval alone confers agreement only when the other hypotheses
of the rank comparison are supplied.
-/
namespace CollatzConjecture.PowerHitBuyer
open PowerHeightNineReverse (unit)
open PowerHitMoment (Quick)
open PowerHarmonic (Thin thin_iff)
open PowerHeightNine (Close)
open PowerHeightBand (Hit)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open PowerPairTransfer (Inv)
open Row314CommonRank (Below)
open PowerNineTwo (Received)
open PowerNinePrimitive (Residual)
open PowerBoundaryReciprocal (reciprocal)
open ThreeHeightSixGateCertificates (Form value)
set_option maxHeartbeats 78000000
set_option maxRecDepth 72000
set_option exponentiation.threshold 12000

def Both (t : ℕ) := Quick (2^4880) (unit t) ∧ Quick (2^4880) (9*unit t)
def Late (t : ℕ) := ∃ B, unit t < 2^176*B ∧ ¬Close B t
def Unpaid (t : ℕ) := ∃ n, Received n t ∧ ¬Close (buyer n) t

variable {B t : ℕ} {P p : ℕ → Prop}

theorem outside : Thin (fun t => ¬Both t) := by
  have h:=PowerHitSum.thin (2^4880)
  have a:=h.pull (f:=⟨991,1458⟩) (by decide)
  have b:=h.pull (f:=⟨8919,13122⟩) (by decide)
  apply (a.union b).mono
  intro i g
  by_cases l : Quick (2^4880) (unit i)
  · right
    change ¬Quick (2^4880) (8919+13122*i)
    rw [show 8919+13122*i=9*unit i by unfold unit;omega]
    exact fun r => g ⟨l,r⟩
  exact .inl l

theorem reach {x : ℕ} (a : Quick (2^4880) x) (b : x < 2^180*B) : Hit B x := by
  obtain ⟨i,y,e,p,r,_⟩:=a
  refine ⟨i,y,e,p,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 180)
  rw [←Nat.mul_assoc,←pow_add]
  exact r.trans b.le

theorem within (h : Both t) (band : unit t < 2^176*B) : Close B t := by
  have m : 2^180*B=16*(2^176*B) := by
    rw [show 180=4+176 by decide,pow_add,Nat.mul_assoc]
    rfl
  exact ⟨reach (x:=unit t) h.1 (by rw [m];omega),reach (x:=9*unit t) h.2 (by rw [m];omega)⟩

theorem late : Thin Late := by
  apply outside.mono
  rintro i ⟨b,p,q⟩ a
  exact q (within a p)

theorem unpaid : Thin Unpaid := by
  apply late.mono
  rintro i ⟨n,h,g⟩
  exact ⟨buyer n,(PowerNineTwo.bounds h).2.1,g⟩

theorem residual :
    Summable (reciprocal (fun i => ∃ n, Residual n i)) := by
  apply thin_iff.mp
  apply unpaid.mono
  rintro i ⟨n,h,g,_⟩
  exact ⟨n,h,g⟩

theorem lower_failure (inv : Inv P) (want : Demand B) (band : unit t < 2^176*B)
    (inTime : Both t) (bad : ¬(P (unit t) ↔ P (9*unit t))) :
    ¬Below rank P B := by
  intro ok
  exact bad (PowerHeightNine.paid inv want ok (within inTime band))

theorem retain : Summable (reciprocal p) ↔
    Summable (reciprocal (fun i => p i ∧ Both i)) := by
  rw [←thin_iff,←thin_iff]
  constructor
  · intro h
    exact h.mono (fun i e => e.1)
  intro s
  apply (outside.union s).mono
  intro i h
  by_cases e : Both i
  · exact .inr ⟨h,e⟩
  exact .inl e

#print axioms outside
#print axioms reach
#print axioms within
#print axioms late
#print axioms unpaid
#print axioms residual
#print axioms lower_failure
#print axioms retain
end CollatzConjecture.PowerHitBuyer
