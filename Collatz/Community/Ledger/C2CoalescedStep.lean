import Collatz.Community.Ledger.C2ArmCoalescence
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # Coalesced C₂ classes need no step

`Q P B` is `P B ↔ P (9B-1)`; when the orbits of `B` and `9B-1` meet it holds for every
shortcut-invariant `P` with no rank hypothesis (the same fact is the `Meet` edge of
`OriginalWalletGraph`). Applied to `C2ArmCoalescence.coalesce_901/2001`, `StepOn` holds on the
whole coalesced classes `B ≡ r901 (mod 2^901)` and `B ≡ r2001 (mod 2^2001)`.
`collatz_iff_stepOn_r4_unmerged` is bookkeeping: `Residual4 ∧ ¬Meet` is empty iff Collatz holds. -/

namespace CollatzConjecture.C2CoalescedStep
open OneFamilyResidual OneFamilyChainEndToEnd

def Meet (B : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] B = shortcutStep^[j] (9 * B - 1)

theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ i n, P n ↔ P (shortcutStep^[i] n) := by
  intro i
  induction i with
  | zero => intro n; simp
  | succ i ih =>
    intro n
    rw [Function.iterate_succ_apply']
    exact (ih n).trans (hp _)

theorem q_of_meet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (h : Meet B) : TriplingOneFamilySparseRequests.Q P B := by
  obtain ⟨i, j, hij⟩ := h
  have h1 := iter_iff hp i B
  have h2 := iter_iff hp j (9 * B - 1)
  rw [hij] at h1
  exact h1.trans h2.symm

theorem stepOn_meet : StepOn Meet :=
  fun _ hp _ _ _ h _ => q_of_meet hp h

theorem meet_of_coal901 {B : ℕ} (hB : B % 2 ^ 901 = C2ArmCoalescence.r901) : Meet B :=
  ⟨901, 901, (C2ArmCoalescence.coalesce_901 B hB).2.1⟩

theorem meet_of_coal2001 {B : ℕ} (hB : B % 2 ^ 2001 = C2ArmCoalescence.r2001) : Meet B :=
  ⟨2001, 2001, (C2ArmCoalescence.coalesce_2001 B hB).2.2.1⟩

theorem stepOn_coal901 : StepOn (fun B => B % 2 ^ 901 = C2ArmCoalescence.r901) :=
  fun _ hp _ _ _ h _ => q_of_meet hp (meet_of_coal901 h)

theorem stepOn_coal2001 : StepOn (fun B => B % 2 ^ 2001 = C2ArmCoalescence.r2001) :=
  fun _ hp _ _ _ h _ => q_of_meet hp (meet_of_coal2001 h)

theorem collatz_iff_stepOn_r4_unmerged :
    (∀ n, 0 < n → ReachesOne n) ↔
      StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬ Meet B) := by
  apply collatz_iff_stepOn_residual
  intro P hp B pB hS hout below
  by_cases hm : Meet B
  · exact q_of_meet hp hm
  · have hr : ¬ TriplingFullHorizonResidual.Residual4 B := fun hr => hout ⟨hr, hm⟩
    exact TriplingFullHorizonResidual.outside_r4_step P hp B pB hS hr below

#print axioms stepOn_meet
#print axioms stepOn_coal901
#print axioms stepOn_coal2001
#print axioms collatz_iff_stepOn_r4_unmerged

end CollatzConjecture.C2CoalescedStep
