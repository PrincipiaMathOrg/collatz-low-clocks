import Collatz.Community.Ledger.Zero81NestedBook
import Collatz.Community.Ledger.Zero81NestedRank
namespace CollatzConjecture.Zero81NestedCriterion
open Zero81HeightThreeCells Zero81EncodedWords TriplingNineStackedThree
open Zero81NestedBook (records)
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
theorem previous_digit (w : Cell) (j : ℕ) (lt : j<27) (old : previous w j=true) : j∈Zero81ExtendedDigits.accepted w := by
  have rg:=List.mem_range.mpr lt
  simp only [previous,Bool.or_eq_true_iff] at old
  simp only [Zero81ExtendedDigits.accepted,List.mem_append]
  rcases old with (s|m)|f
  · exact Or.inl (Or.inl (List.mem_filter.mpr ⟨rg,s⟩))
  · exact Or.inl (Or.inr (List.mem_filter.mpr ⟨rg,m⟩))
  · exact Or.inr (List.mem_filter.mpr ⟨rg,f⟩)

theorem paid {P : ℕ→Prop} (inv : ∀ x,P x↔P (shortcutStep x)) {r : Record} (mem : r∈records)
    (j : ℕ) (hit : j∈kept r) (n : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B r.1 (j+27*n))) :
    P (B r.1 (j+27*n))↔P (9*B r.1 (j+27*n)-1) := by
  obtain ⟨rg,passed⟩:=List.mem_filter.mp hit
  have m : r.1∈Zero81ClassBook.rows := by
    rw [←Zero81NestedBook.source];exact List.mem_map.mpr ⟨r,mem,rfl⟩
  rcases Bool.or_eq_true_iff.mp passed with old|word
  · exact Zero81ExtendedDigits.useDigit inv r.1 m j n (previous_digit _ _ (List.mem_range.mp rg) old) below
  · obtain ⟨c,found,tag⟩:=List.any_eq_true.mp word
    have rowOK:=List.all_eq_true.mp Zero81NestedBook.verified r mem
    have codeOK:=List.all_eq_true.mp rowOK c found
    have proof:=(checked codeOK).2
    have eq:=beq_iff_eq.mp tag
    rw [←eq] at below ⊢
    exact Zero81NestedRank.paid (List.all_eq_true.mp Zero81ClassBook.verified r.1 m) proof inv n below

def Removed (b : ℕ) : Prop := Zero81RankPurchases.Removed b ∨ ∃ r∈records,∃ j∈kept r,∃ n,b=B r.1 (j+27*n)
theorem row {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ k, ¬2^8∣56+72*k → ¬Zero81RankPurchases.Removed (244+288*k) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) ↔
    (∀ k, ¬2^8∣56+72*k → ¬Removed (244+288*k) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) := by
  constructor
  · intro prev k h no;exact prev k h (fun old=>no (Or.inl old))
  · intro narrow k h no below
    by_cases cut : Removed (244+288*k)
    · rcases cut with old|⟨r,mem,j,hit,n,e⟩
      · exact (no old).elim
      · rw [e] at below ⊢;exact paid inv mem j hit n below
    · exact narrow k h cut below
#print axioms paid
#print axioms row
end CollatzConjecture.Zero81NestedCriterion
