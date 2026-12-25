import Collatz.Community.Ledger.Row314BoardOriginalMark

namespace CollatzConjecture.Row314BoardT31Exact
open Row314BoardMarkedOrigin (issuer stock)
open Row314BoardPrefixRepresentatives (input buyer markedIndex shieldIndex)
open Row314BoardOriginalRemaining (Required Family)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Mark)
open Row314CommonRank (parent)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev prefixIndex (k : ℕ) := 781+864*k
abbrev markedParameter (s : ℕ) := 7370+11664*s

theorem off_shield (k : ℕ) : ¬Shield (buyer (prefixIndex k)) := by
  intro h
  obtain ⟨t,eqn⟩ := Row314BoardPrefixRepresentatives.shield_index h
  unfold prefixIndex shieldIndex at eqn
  omega

theorem mark_iff (k : ℕ) : Mark Extra (buyer (prefixIndex k)) ↔
    ∃ s, k = markedParameter s ∧ ¬Row314PaidCrossed.PaidCrossed stock (issuer s) ∧
      ¬Row314BatchPointed.Extra (issuer s) := by
  constructor
  · intro mark
    obtain ⟨s,where_⟩ := Row314BoardAxisMark.required_parameter _ Extra mark
    refine ⟨s,by change 781+864*k=6368461+10077696*s at where_; unfold markedParameter; omega, ?_⟩
    rw [where_] at mark
    exact (Row314BoardOriginalMark.mark_iff s).mp mark
  · rintro ⟨s,rfl,live⟩
    have eqn : prefixIndex (markedParameter s) = markedIndex s := by
      unfold prefixIndex markedParameter markedIndex
      omega
    rw [eqn]
    exact (Row314BoardOriginalMark.mark_iff s).mpr live

/-- Exact residual comparisons of the original ternary tile, with its original weight. -/
theorem family_iff (P : ℕ → Prop) : Family P 28 ↔
    ∀ s, ¬Row314PaidCrossed.PaidCrossed stock (issuer s) → ¬Row314BatchPointed.Extra (issuer s) →
      Required P (input (markedIndex s)) := by
  constructor
  · intro family s _ _
    have exact_u : 409824419+452984832*markedParameter s=input (markedIndex s) := by
      unfold input markedIndex markedParameter
      omega
    have paid := family (markedParameter s)
    change Required P (409824419+452984832*markedParameter s) at paid
    exact exact_u ▸ paid
  · intro paid k
    change Required P (409824419+452984832*k)
    have exact_u : 409824419+452984832*k = input (prefixIndex k) := by unfold input prefixIndex; omega
    rw [exact_u]
    by_cases mark : Mark Extra (buyer (prefixIndex k))
    · obtain ⟨s,rfl,live,active⟩ := (mark_iff k).mp mark
      have eqn : prefixIndex (markedParameter s) = markedIndex s := by
        unfold prefixIndex markedParameter markedIndex
        omega
      rw [eqn]
      exact paid s live active
    · intro _ cb _ _ _
      have address : parent (2*input (prefixIndex k)) = buyer (prefixIndex k) := by unfold parent input buyer; omega
      rcases cb with ⟨res,_⟩ | hm
      · rcases res.1 with ⟨_,sh⟩ | ⟨odd,_⟩
        · change Shield (parent (2*input (prefixIndex k))) at sh
          exact (off_shield k (address ▸ sh)).elim
        · omega
      · exact (mark (address ▸ hm)).elim

#print axioms mark_iff
#print axioms family_iff
end CollatzConjecture.Row314BoardT31Exact
