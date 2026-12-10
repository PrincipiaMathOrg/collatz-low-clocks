import Collatz.Community.Ledger.SparsePairSufficientSet
import Collatz.Community.Ledger.ComponentMinimumSplitParent

/-! # One export: the equivalent forms of the one-family statement

`forms` collects, in one hypothesis-free statement, the landed forms of the single open statement of
the one-family line. Each of the following is equivalent to the Collatz conjecture
`∀ n, 0 < n → ReachesOne n`:

1. gate form on profile (2;1,4): `ReachesOne B ↔ ReachesOne (9B - 1)` for `B = 10 + 144 k`;
2. append form: `ReachesOne B ↔ ReachesOne (4B - 1)` for `B = 10 + 144 k`;
3. tower form: `ReachesOne (9w - 1) ↔ ReachesOne (27 (6w - 1) - 1)` for `w ≡ 1 mod 12`;
4. Step on the sparse set `S` at the one-family rank (`OneFamilyChainEndToEnd.StepOnS`);
5. meeting form: every sparse parent `B` meets `9B - 1`;
6. append meeting form: every sparse parent `B` meets `4B - 1`;
7. sufficient-set form: `B` and `9B - 1` reach `1` for every sparse parent `B`.

`what_is_left` states the open content in contrapositive form: a failure of the conjecture is the
same as a sparse parent `B` that does not meet `9B - 1`; and such a parent then exists below
`196609 * m`, where `m` is the least integer that does not reach `1`.

Nothing here proves any of the seven forms. All are open and equivalent. -/

namespace CollatzConjecture.OneFamilyEquivalentForms

open OriginalWalletGraph

/-- The Collatz statement used by the one-family line. -/
def Conj : Prop := ∀ n, 0 < n → ReachesOne n

theorem forms :
    (Conj ↔ ∀ k, ReachesOne (10 + 144 * k) ↔ ReachesOne (9 * (10 + 144 * k) - 1)) ∧
    (Conj ↔ ∀ k, ReachesOne (10 + 144 * k) ↔ ReachesOne (4 * (10 + 144 * k) - 1)) ∧
    (Conj ↔ ∀ w, w % 12 = 1 → (ReachesOne (9 * w - 1) ↔ ReachesOne (27 * (6 * w - 1) - 1))) ∧
    (Conj ↔ OneFamilyChainEndToEnd.StepOnS) ∧
    (Conj ↔ ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (9*B-1)) ∧
    (Conj ↔ ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (4*B-1)) ∧
    (Conj ↔ ∀ B, 0 < B → TriplingMersenneSupport.S B →
      ReachesOne B ∧ ReachesOne (9*B-1)) :=
  ⟨OneFamilyReduction.collatz_iff_profile214,
    OneFamilyAppendForm.collatz_iff_append,
    OneFamilyTowerForm.collatz_iff_tower,
    OneFamilyPaperSourceRule.collatz_iff_stepOnS,
    OneFamilyPaperSourceRule.collatz_iff_stepOnS.trans SparseMeetLocalization.stepOnS_iff_meets,
    OneFamilyAppendForm.collatz_iff_append_meets,
    SparsePairSufficientSet.collatz_iff_pairs_reach⟩

/-- What is left, as a witness statement. -/
theorem what_is_left :
    (¬ Conj ↔ ∃ B, 0 < B ∧ TriplingMersenneSupport.S B ∧ ¬ Meet B (9*B-1)) ∧
    (¬ Conj → ∃ m B, 1 < m ∧ ¬ ReachesOne m ∧ (∀ y, 0 < y → y < m → ReachesOne y) ∧
      0 < B ∧ TriplingMersenneSupport.S B ∧ B < 196609 * m ∧ ¬ Meet B (9*B-1)) := by
  constructor
  · rw [forms.2.2.2.2.1]
    constructor
    · intro h
      by_contra hno
      exact h (fun B pB hB => by
        by_contra nm
        exact hno ⟨B, pB, hB, nm⟩)
    · rintro ⟨B, pB, hB, nm⟩ h
      exact nm (h B pB hB)
  · intro h
    apply ComponentMinimumSplitParent.counterexample_gives_split_parent
    by_contra hno
    exact h (fun n pn => by
      by_contra hn
      exact hno ⟨n, pn, hn⟩)

#print axioms forms
#print axioms what_is_left

end CollatzConjecture.OneFamilyEquivalentForms
