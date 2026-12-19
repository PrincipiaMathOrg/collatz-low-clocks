import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace CollatzConjecture.OriginalFiniteCutCount
open Finset
variable {α ι : Type*} [DecidableEq α]

/-- If every cut separating two marked vertices crosses one indexed edge, the number
of marked vertices is at most one plus the edge count. Other vertices may be present. -/
theorem bound (A : Finset α) (E : Finset ι) (l r : ι→α)
    (crossing : ∀ S : Finset α, (∃ a∈A,a∈S) → (∃ b∈A,b∉S) →
      ∃ e∈E,(l e∈S ∧ r e∉S) ∨ (r e∈S ∧ l e∉S)) : A.card≤E.card+1 := by
  classical
  let used (S : Finset α) := E.filter (fun e=>l e∈S ∧ r e∈S)
  have cap (S) : (used S).card≤E.card := card_le_card (filter_subset ..)
  have grow (S : Finset α) (e : ι) (inside : e∈E) (tip : α)
      (ends : l e∈insert tip S ∧ r e∈insert tip S)
      (fresh : ¬(l e∈S ∧ r e∈S)) : (used S).card<(used (insert tip S)).card := by
    apply card_lt_card
    have sub : used S ⊆ used (insert tip S) := by
      intro j old
      obtain ⟨jE,jl,jr⟩:=mem_filter.mp old
      exact mem_filter.mpr ⟨jE,mem_insert_of_mem jl,mem_insert_of_mem jr⟩
    exact (Finset.ssubset_iff_of_subset sub).mpr ⟨e,mem_filter.mpr ⟨inside,ends⟩,fun h=>fresh (mem_filter.mp h).2⟩
  have loop (fuel : ℕ) : ∀ S : Finset α, E.card-(used S).card=fuel →
      (∃ a∈A,a∈S) → S.card≤(used S).card+1 → A.card≤E.card+1 := by
    induction fuel using Nat.strong_induction_on with
    | ind fuel ih =>
      intro S measure active price
      by_cases covered : A⊆S
      · exact (card_le_card covered).trans (price.trans (Nat.add_le_add_right (cap S) 1))
      obtain ⟨b,bA,miss⟩:=Finset.not_subset.mp covered
      obtain ⟨e,eE,edge⟩:=crossing S active ⟨b,bA,miss⟩
      have more (tip : α) (newtip : tip∉S)
          (ends : l e∈insert tip S ∧ r e∈insert tip S) (fresh : ¬(l e∈S ∧ r e∈S)) : A.card≤E.card+1 := by
        have lt:=grow S e eE tip ends fresh
        have room:=cap (insert tip S)
        have decrease : E.card-(used (insert tip S)).card<fuel := by omega
        apply ih _ decrease (insert tip S) rfl
        · obtain ⟨i,iA,iS⟩:=active
          exact ⟨i,iA,mem_insert_of_mem iS⟩
        · rw [card_insert_of_notMem newtip];omega
      rcases edge with ⟨left,right⟩|⟨right,left⟩
      · exact more (r e) right ⟨mem_insert_of_mem left,mem_insert_self ..⟩ (fun h=>right h.2)
      · exact more (l e) left ⟨mem_insert_self ..,mem_insert_of_mem right⟩ (fun h=>left h.1)
  by_cases empty : A=∅
  · simp [empty]
  obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  apply loop _ {a} rfl ⟨a,ha,by simp⟩
  simp
#print axioms bound
end CollatzConjecture.OriginalFiniteCutCount
