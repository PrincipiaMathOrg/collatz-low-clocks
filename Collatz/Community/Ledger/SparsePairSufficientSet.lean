import Collatz.Community.Ledger.OneFamilyAppendForm

/-! # The sparse pairs as a sufficient set (n-c7e997aefe, Propositions 1 and 2)

* `meet_of_reach`: two integers that reach `1` meet.
* `collatz_iff_pairs_reach`: the Collatz conjecture holds iff `B` and `9B - 1` reach `1` for every
  sparse parent `B`; so `S ∪ (9S - 1)` is a sufficient set in the classical sense.
* `collatz_iff_append_pairs_reach`: the same with `4B - 1` in place of `9B - 1`.
* `no_meet_lower`: if every positive `y < m` reaches `1` and `B > 0` does not meet `9B - 1`, then
  `m ≤ 9B - 1`. With `ComponentMinimumSplitParent` this confines a least non-meeting parent to
  `(m + 1) / 9 ≤ B`, next to the upper bound `B < 196609 * m` at the split parent of `m`.

Consolidation statements; no link is proved. -/

namespace CollatzConjecture.SparsePairSufficientSet

open OriginalWalletGraph

theorem meet_of_reach {x y : ℕ} (hx : ReachesOne x) (hy : ReachesOne y) : Meet x y := by
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut x).mp hx
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut y).mp hy
  exact ⟨i, j, hi.trans hj.symm⟩

/-- `S ∪ (9S - 1)` is a sufficient set. -/
theorem collatz_iff_pairs_reach :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → ReachesOne B ∧ ReachesOne (9*B-1) := by
  constructor
  · intro a B pB _
    exact ⟨a B pB, a (9*B-1) (by omega)⟩
  · intro h
    exact OneFamilyPaperSourceRule.collatz_iff_stepOnS.mpr
      (SparseMeetLocalization.stepOnS_iff_meets.mpr
        (fun B pB hB => meet_of_reach (h B pB hB).1 (h B pB hB).2))

/-- `S ∪ (4S - 1)` is a sufficient set. -/
theorem collatz_iff_append_pairs_reach :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → ReachesOne B ∧ ReachesOne (4*B-1) := by
  rw [collatz_iff_pairs_reach]
  constructor
  · intro h B pB hB
    exact ⟨(h B pB hB).1,
      (OneFamilyAppendForm.append_iff OneFamilyTowerForm.reachesOne_step B pB).mpr (h B pB hB).2⟩
  · intro h B pB hB
    exact ⟨(h B pB hB).1,
      (OneFamilyAppendForm.append_iff OneFamilyTowerForm.reachesOne_step B pB).mp (h B pB hB).2⟩

/-- A non-meeting parent has its upper arm at or above the least integer not reaching `1`. -/
theorem no_meet_lower {m B : ℕ} (below : ∀ y, 0 < y → y < m → ReachesOne y)
    (pB : 0 < B) (nm : ¬ Meet B (9*B-1)) : m ≤ 9*B-1 := by
  by_contra lt
  exact nm (meet_of_reach (below B pB (by omega)) (below (9*B-1) (by omega) (by omega)))

#print axioms collatz_iff_pairs_reach
#print axioms collatz_iff_append_pairs_reach
#print axioms no_meet_lower

end CollatzConjecture.SparsePairSufficientSet
