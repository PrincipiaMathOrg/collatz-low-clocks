import Collatz.Community.Ledger.Row314BoardT31Exact
import Collatz.Community.Ledger.Row314BoardGate22Remaining

namespace CollatzConjecture.Row314BoardPrefix21Exact

open Row314BoardMarkedOrigin (issuer stock)
open Row314BoardPrefixRepresentatives (input buyer markedIndex shieldIndex)
open Row314BoardOriginalRemaining (Required Family)
open Row314CrossedFloorBatchCriterion (Remaining)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent)

private theorem binary_required (P : ℕ → Prop) (j : ℕ) (binary : j%2=0 ∨ j%4=3)
    (gates : ∀ t, t%2=1 ∨ t%4=0 → Required P (input (shieldIndex t))) : Required P (input j) := by
  by_cases sh : Shield (buyer j)
  · obtain ⟨t,rfl⟩ := Row314BoardPrefixRepresentatives.shield_index sh
    exact gates t (by unfold shieldIndex at binary; omega)
  · intro _ cb _ _ _
    have addr : parent (2*input j)=buyer j := by unfold parent input buyer; omega
    rcases cb with ⟨res,_⟩ | hm
    · rcases res.1 with ⟨_,shield⟩ | ⟨odd,_⟩
      · change Shield (parent (2*input j)) at shield
        exact (sh (addr ▸ shield)).elim
      · omega
    · rw [addr] at hm
      obtain ⟨s,eqn⟩ := Row314BoardAxisMark.required_parameter j _ hm
      change j=6368461+10077696*s at eqn
      omega

/-- B22 and all later resolved tiles remove t=2 modulo 4 from the putative
Shield family. The other three residue classes retain the original buyer. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔
    (∀ i : Fin 34, i.val < 19 → i.val ≠ 15 → Family P i) ∧
    (∀ s, ¬Row314PaidCrossed.PaidCrossed stock (issuer s) → ¬Row314BatchPointed.Extra (issuer s) →
      Required P (input (markedIndex s))) ∧
    (∀ t, t%2=1 ∨ t%4=0 → Required P (input (shieldIndex t))) := by
  constructor
  · intro original
    obtain ⟨early,marks,gates⟩ := (Row314BoardOriginalMark.remaining_iff inv).mp original
    exact ⟨early,marks,fun t _ => gates t⟩
  · rintro ⟨early,marks,gates⟩
    apply (Row314BoardGate22Remaining.remaining_iff inv).mpr
    intro i which
    rcases which with ⟨lt,ne⟩ | ternary
    · by_cases small : i.val < 19
      · exact early i small ne
      have split : i=19 ∨ i=20 := by
        by_cases case19 : i.val=19
        · exact Or.inl (Fin.ext case19)
        · exact Or.inr (Fin.ext (by change i.val=20; omega))
      rcases split with rfl | rfl
      · intro k
        change Required P (355491+1048576*k)
        have addr : 355491+1048576*k=input (2*k) := by unfold input; omega
        rw [addr]
        exact binary_required P _ (Or.inl (by omega)) gates
      · intro k
        change Required P (1928355+2097152*k)
        have addr : 1928355+2097152*k=input (3+4*k) := by unfold input; omega
        rw [addr]
        exact binary_required P _ (Or.inr (by omega)) gates
    · have eq : i=28 := Fin.ext ternary
      subst i
      exact (Row314BoardT31Exact.family_iff P).mpr marks

#print axioms remaining_iff
end CollatzConjecture.Row314BoardPrefix21Exact
