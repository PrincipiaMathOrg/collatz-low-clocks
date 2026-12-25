import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.HeightOneSmallWallet
open Function
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def clocks : Array ℕ := #[0,1,4,1,2,1,7,1,2,1,5,1,2,1,7,1,2,1,4,1,2,1,5,1,2,1,59,1,2,1,56,1,2,1,4,1,2,1,8,1,2,1,5,1,2,1,54,1,2,1,4,1,2,1,5,1,2,1,7,1,2,1,54,1,2,1,4,1,2,1,51,1,2,1,5,1,2,1,8,1,2,1,4,1,2,1,5,1,2,1,45,1,2,1,8,1,2,1,4,1,2,1,42,1,2,1,5,1,2,1,31,1,2,1,4,1,2,1,5,1,2,1,8,1,2,1,15,1,2,1,4,1,2,1,7,1,2,1,5,1,2,1,7,1,2,1,4,1,2,1,5,1,2,1,40,1,2,1,21,1,2,1,4,1,2,1,29,1,2,1,5,1,2,1,8,1,2,1,4,1,2,1,5,1,2,1,7,1,2,1,13,1,2,1,4,1,2,1,8,1,2,1,5,1,2,1,13,1,2,1,4,1,2,1,5,1,2,1,8,1,2,1,31,1,2,1,4,1,2,1,12,1,2,1,5,1,2,1,20,1,2,1,4,1,2,1,5,1,2,1,27,1,2,1,13,1]

private def tested (n : ℕ) : Bool :=
  let x := n+1
  let y := (shortcutStep^[(clocks[n]?).getD 0]) x
  decide (x = 1 ∨ (0 < y ∧ y < x))

theorem checked : (List.range 256).all tested = true := by decide +kernel

theorem label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (x : ℕ)
    (xp : 0 < x) (bound : x ≤ 256) : P x ↔ P 1 := by
  have line (j y : ℕ) : P y ↔ P (shortcutStep^[j] y) := by
    induction j generalizing y with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      exact (inv y).trans (ih _)
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => omega
    | succ n =>
      have hit := List.all_eq_true.mp checked n (List.mem_range.mpr (by omega))
      simp only [tested, decide_eq_true_eq] at hit
      rcases hit with single | ⟨pos,smaller⟩
      · rw [show n+1 = 1 from single]
      · exact (line ((clocks[n]?).getD 0) (n+1)).trans
          (ih _ smaller pos (le_trans smaller.le bound))

#print axioms checked
#print axioms label
end CollatzConjecture.HeightOneSmallWallet
