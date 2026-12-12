import Collatz.Community.Ledger.Zero81NestedCriterion
namespace CollatzConjecture.Zero81RecoveredFamily
open Zero81HeightThreeCells Zero81NestedBook Zero81EncodedWords
open TriplingNineStackedThree
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
def sample : Record := records[1]'(by decide +kernel)
theorem member : sample∈records := List.getElem_mem ..
theorem phase : sample.1.k=5442019255 ∧ sample.1.stride=10460353203 ∧
    sample.1.first=541170234 ∧ sample.1.period=1162261467 := by decide +kernel
theorem all_digits : ∀ j : Fin 27,j.val∈kept sample := by decide +kernel

theorem caller_eq (n : ℕ) : B sample.1 n=244+576*(5442019255+10460353203*n) := by
  rw [Zero81HeightThreeCells.physical,phase.1,phase.2.1]

theorem full (n : ℕ) : Zero81NestedCriterion.Removed (244+576*(5442019255+10460353203*n)) := by
  let j : Fin 27 := ⟨n%27,Nat.mod_lt _ (by decide)⟩
  rw [←caller_eq]
  refine Or.inr ⟨sample,member,j.val,all_digits j,n/27,?_⟩
  exact congrArg (B sample.1) (Nat.mod_add_div n 27).symm

theorem paid {P : ℕ→Prop} (inv : ∀ x,P x↔P (shortcutStep x)) (n : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+576*(5442019255+10460353203*n))) :
    P (244+576*(5442019255+10460353203*n))↔P (9*(244+576*(5442019255+10460353203*n))-1) := by
  let j : Fin 27 := ⟨n%27,Nat.mod_lt _ (by decide)⟩
  have e : B sample.1 (j.val+27*(n/27))=244+576*(5442019255+10460353203*n) :=
    (congrArg (B sample.1) (Nat.mod_add_div n 27)).trans (caller_eq n)
  rw [←e] at below ⊢
  exact Zero81NestedCriterion.paid inv member j.val (all_digits j) _ below

theorem named (u : ℕ) : ∃ n, 2^(770+54*(541170234+1162261467*u))=
    244+576*(5442019255+10460353203*n)+12 := by
  have m : sample.1∈Zero81ClassBook.rows := by
    rw [←source];exact List.mem_map.mpr ⟨sample,member,rfl⟩
  have ok:=List.all_eq_true.mp Zero81ClassBook.verified sample.1 m
  obtain ⟨n,e⟩:=power ok u
  rw [phase.2.2.1,phase.2.2.2,caller_eq] at e
  exact ⟨n,e⟩
#print axioms full
#print axioms paid
#print axioms named
end CollatzConjecture.Zero81RecoveredFamily
