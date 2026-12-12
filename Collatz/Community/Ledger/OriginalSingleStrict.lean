import Collatz.Community.Ledger.OriginalSinglePurchase
namespace CollatzConjecture.OriginalSingleStrict
open Finset
open MixedNamedEvenHelper (a B)
set_option maxRecDepth 32000

def parameter (u : ℕ) := 15139+59049*(5191+22528*u)

theorem old_false (s : ℕ) (phase : s%22528=2) :
    OriginalPaidCallers.bought (B (9*s))=false ∧ MixedAllElevenPurchase.covered (B (9*s))=false := by
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4≤a (9*s) by unfold a;omega)
  have addr : B (9*s)+12=2^(a (9*s)) := by unfold B;omega
  constructor
  · unfold OriginalPaidCallers.bought
    simp only [addr,Nat.log2_two_pow]
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨_,p|p⟩:=of_decide_eq_true hit <;> unfold a at p <;> omega
  unfold MixedAllElevenPurchase.covered
  simp only [addr,Nat.log2_two_pow,show (a (9*s)-770)/54=s by unfold a;omega,phase]
  apply Bool.eq_false_iff.mpr
  intro hit
  have no : 2∉MixedAllElevenRows.book := by decide +kernel
  exact no (of_decide_eq_true hit).2.2.2

theorem emptied (u : ℕ) :
    let b:=B (9*parameter u)
    (MixedCurrentParentUnion.frontier b).Nonempty ∧ OriginalSinglePurchase.frontier b=∅ := by
  let s:=parameter u
  have rem : s%22528=2 := by unfold s parameter;omega
  let t:=(9*s-7)/11
  have eq : 9*s=7+11*t := by unfold t;omega
  have late : 20≤t := by unfold t s parameter;omega
  have addr : B (9*s)=CommonRankMixedCentre.B t := by rw [eq,MixedForwardWall.shape]
  have exactOff:=MixedForwardWall.rejected t late
  rw [←addr] at exactOff
  obtain ⟨invOff,sixOff⟩:=MixedCurrentStrict.unrelated s
  obtain ⟨oldOff,tableOff⟩:=old_false s rem
  have earlier : MixedCurrentParentUnion.root (B (9*s))=false := by
    simp only [MixedCurrentParentUnion.root,TernaryDonorGuard.root,MixedPredecessorGuard.root,
      exactOff,invOff,sixOff,oldOff,tableOff,Bool.false_or]
  have fresh:=OriginalSinglePurchase.recognized s (OriginalSingleBook.recognized (5191+22528*u))
  change (MixedCurrentParentUnion.frontier (B (9*s))).Nonempty ∧ OriginalSinglePurchase.frontier (B (9*s))=∅
  constructor
  · simp only [MixedCurrentParentUnion.frontier,BoundedRepresentativePurchase.guarded,earlier,Bool.false_eq_true,ite_false]
    rw [eq];exact ⟨_,MixedCurrentStrict.physical t late⟩
  simp [OriginalSinglePurchase.frontier,BoundedRepresentativePurchase.guarded,OriginalSinglePurchase.root,fresh]

#print axioms old_false
#print axioms emptied
end CollatzConjecture.OriginalSingleStrict
