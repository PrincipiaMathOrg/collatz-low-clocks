import Collatz.Community.Ledger.SparseMeetLocalization
import Collatz.Community.Ledger.OneFamilyTowerForm

/-! # The one-family comparison in append form: `B` against `4B - 1`

For `B > 0`, `T^2 (4B - 1) = 9B - 1` (`two_steps`). So for every shortcut-invariant `P` the gate
comparison `P B ↔ P (9B - 1)` is `P B ↔ P (4B - 1)` (`q_iff_append`): in binary, `4B - 1` is `B - 1`
followed by the digits `11`.

* `collatz_iff_append`: the Collatz conjecture is equivalent to
  `ReachesOne B ↔ ReachesOne (4B - 1)` on the parents `B = 10 + 144 k`;
* `meet_iff_append`: `Meet B (9B - 1) ↔ Meet B (4B - 1)`;
* `stepOnS_iff_append_meets`: Step on `S` is the statement that every sparse parent `B` meets
  `4B - 1`;
* `collatz_iff_append_meets`: the conjecture is equivalent to that statement.

These are restatements of the open link; no link is proved. -/

namespace CollatzConjecture.OneFamilyAppendForm

open OriginalWalletGraph

theorem two_steps (B : ℕ) (pB : 0 < B) :
    shortcutStep (shortcutStep (4*B-1)) = 9*B-1 := by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  rw [show 4*(b+1)-1 = 2*(2*b+1)+1 by omega, OneFamilyTowerForm.step_odd,
    show 3*(2*b+1)+2 = 2*(3*b+2)+1 by ring, OneFamilyTowerForm.step_odd]
  omega

theorem append_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ) (pB : 0 < B) :
    P (4*B-1) ↔ P (9*B-1) := by
  rw [hp (4*B-1), hp (shortcutStep (4*B-1)), two_steps B pB]

/-- The gate comparison is the comparison of `B` with `4B - 1`. -/
theorem q_iff_append {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ) (pB : 0 < B) :
    (P B ↔ P (9*B-1)) ↔ (P B ↔ P (4*B-1)) := by
  rw [append_iff hp B pB]

/-- The Collatz conjecture is equivalent to the append comparisons on profile (2;1,4). -/
theorem collatz_iff_append :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, ReachesOne (10 + 144 * k) ↔ ReachesOne (4 * (10 + 144 * k) - 1) := by
  rw [OneFamilyReduction.collatz_iff_profile214]
  constructor
  · intro h k
    exact (q_iff_append OneFamilyTowerForm.reachesOne_step (10 + 144 * k) (by omega)).mp (h k)
  · intro h k
    exact (q_iff_append OneFamilyTowerForm.reachesOne_step (10 + 144 * k) (by omega)).mpr (h k)

theorem meet_append (B : ℕ) (pB : 0 < B) : Meet (4*B-1) (9*B-1) :=
  ⟨2, 0, two_steps B pB⟩

theorem meet_iff_append (B : ℕ) (pB : 0 < B) : Meet B (9*B-1) ↔ Meet B (4*B-1) :=
  ⟨fun m => meet_trans m (meet_symm (meet_append B pB)),
    fun m => meet_trans m (meet_append B pB)⟩

/-- Step on `S` is exactly: every sparse parent `B` meets `4B - 1`. -/
theorem stepOnS_iff_append_meets :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (4*B-1) := by
  rw [SparseMeetLocalization.stepOnS_iff_meets]
  constructor
  · intro h B pB hB
    exact (meet_iff_append B pB).mp (h B pB hB)
  · intro h B pB hB
    exact (meet_iff_append B pB).mpr (h B pB hB)

/-- The Collatz conjecture is equivalent to: every sparse parent `B` meets `4B - 1`. -/
theorem collatz_iff_append_meets :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (4*B-1) :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.trans stepOnS_iff_append_meets

#print axioms q_iff_append
#print axioms collatz_iff_append
#print axioms stepOnS_iff_append_meets
#print axioms collatz_iff_append_meets

end CollatzConjecture.OneFamilyAppendForm
