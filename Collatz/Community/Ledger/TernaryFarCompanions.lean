import Collatz.Community.Ledger.TernaryBothEvenFrontier
import Collatz.Community.Ledger.OriginalFarSiblingWindow

namespace CollatzConjecture.TernaryFarCompanions
open Finset Function TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open AllDyadicPhysicalGates (gate)
open OriginalFarSiblingWindow (filtered refines siblings)
open TernaryReversal33Frontier (frontierOf)
open FundedParentGeometry (outer)
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1600

def frontier := filtered TernaryBothEvenFrontier.frontier

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0 < n → n%9=1 → Q P n) ↔
    (∀ B,Bottom B → TriplingAgreementBelowWith W P B → ∀ w∈frontier B,Q P w) := by
  constructor
  · intro all B bot below w mem
    exact (TernaryBothEvenFrontier.criterion inv).mp all B bot below w ((refines _).1 B mem)
  · intro all
    apply (TernaryBothEvenFrontier.criterion inv).mpr
    intro B bot below w mem
    exact (refines _).2 inv below mem (all B bot below w)


/-- Every entry is a different physical gate because the base exponent is fixed. -/
def Seven (F : Menu) (B : ℕ) : Prop :=
  ∃ p, 769 ≤ p ∧ B ≤ gate p ∧ gate p < 2*B+1430 ∧ ∀ i : ℕ, 3 ≤ i → i ≤ 9 →
    gate (p+i)∈filtered F B ∧ gate (p+i)%3456=2026 ∧
    8*B ≤ gate (p+i) ∧ gate (p+i) < 1024*B+1462890 ∧
    B < 45*2^(p+i) ∧ B < 54*2^(p+i)-332

theorem at_least_seven {F : Menu} {B : ℕ} (seven : Seven F B) :
    7 ≤ (filtered F B).card := by
  obtain ⟨p,early,_,_,each⟩:=seven
  have h : (range 7).card ≤ (filtered F B).card := by
    apply card_le_card_of_injOn (fun j => gate (p+(3+j)))
    · intro j mem
      have lim:=mem_range.mp mem
      exact (each (3+j) (by omega) (by omega)).1
    · intro j _ k _ eq
      have recovered:=congrArg (fun w : ℕ => ((w+1430)/243).log2) eq
      change ((gate (p+(3+j))+1430)/243).log2=((gate (p+(3+k))+1430)/243).log2 at recovered
      rw [OriginalGate54Payment.gate_index (by omega : 24 ≤ p+(3+j)),
        OriginalGate54Payment.gate_index (by omega : 24 ≤ p+(3+k))] at recovered
      omega
  simpa using h

theorem original {g : ℕ→Bool} (t : ℕ) (nonempty : (frontierOf g (outer t)).Nonempty) :
    Seven (frontierOf g) (outer t) := by
  obtain ⟨bot,fee,_⟩:=FundedParentCosts.costs t
  exact siblings (TernaryReversal33Strict.growth t).1 bot fee nonempty
    (fun j lim=>(FundedParentGeometry.inside t j lim).2.1)

theorem scaled {g : ℕ→Bool} (t : ℕ) (nonempty : (frontierOf g (TernaryEvenDonorWall.B t)).Nonempty) :
    Seven (frontierOf g) (TernaryEvenDonorWall.B t) := by
  obtain ⟨bot,fee⟩:=TernaryEvenDonorStrict.bottom t
  exact siblings (TernaryEvenDonorStrict.growth t).1 bot fee nonempty
    (fun j lim=>(TernaryEvenDonorWall.inside t j lim).2.1)

theorem remains (u : ℕ) : Seven TernaryBothEvenFrontier.frontier (outer (81*u)) := by
  obtain ⟨w,mem,_⟩:=TernaryBothEvenFrontier.remaining u
  exact original _ ⟨w,mem⟩

private theorem cleaned_empty {F : Menu} {b : ℕ} (empty : F b=∅) : filtered F b=∅ := by
  simp [filtered,empty]

theorem first (u : ℕ) : let b:=outer (TernaryReversal33Address.idx u)
    Seven (frontierOf (fun _=>false)) b ∧ filtered TernaryReversal33Frontier.frontier b=∅ := by
  obtain ⟨⟨w,mem,_⟩,empty⟩:=TernaryReversal33Strict.strict u
  refine ⟨original _ ⟨w,?_⟩,cleaned_empty empty⟩
  simpa [frontierOf] using mem

theorem second (u : ℕ) : let b:=outer (TernaryReversal36Address.idx u)
    Seven TernaryPureOriginalUnion.prior b ∧ filtered TernaryPureOriginalUnion.frontier b=∅ := by
  obtain ⟨⟨w,mem,_⟩,empty⟩:=TernaryPureOriginalUnion.strict u
  exact ⟨original _ ⟨w,mem⟩,cleaned_empty empty⟩

theorem third (u : ℕ) : let b:=TernaryEvenDonorWall.B (TernaryEvenDonorWall.idx u)
    Seven TernaryPureOriginalUnion.frontier b ∧ filtered TernaryEvenDonorStrict.frontier b=∅ := by
  obtain ⟨⟨w,mem,_⟩,empty⟩:=TernaryEvenDonorStrict.strict u
  exact ⟨scaled _ ⟨w,mem⟩,cleaned_empty empty⟩

theorem fourth (u : ℕ) : let b:=TernaryEvenDonorWall.B (TernaryBothEvenFrontier.idx u)
    Seven TernaryEvenDonorStrict.frontier b ∧ frontier b=∅ := by
  obtain ⟨⟨w,mem,_⟩,empty⟩:=TernaryBothEvenFrontier.strict u
  exact ⟨scaled _ ⟨w,mem⟩,cleaned_empty empty⟩

#print axioms criterion
#print axioms remains
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
end CollatzConjecture.TernaryFarCompanions
