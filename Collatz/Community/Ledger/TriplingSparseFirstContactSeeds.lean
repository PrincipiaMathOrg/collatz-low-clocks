import Collatz.Ledger.WeightedTriplingDescent

namespace CollatzConjecture.TriplingSparseFirstContactSeeds
open Function
set_option maxHeartbeats 1500000

private theorem small_iter (m n : ℕ) (hn : n=1 ∨ n=2) :
    shortcutStep^[m] n=1 ∨ shortcutStep^[m] n=2 := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

theorem census (Y s : ℕ) (h : Y=1 ∨ Y=8 ∨ Y=89) :
    shortcutStep^[s] Y ≤ 152 ∧
    (shortcutStep^[s] Y=101 → Y=89 ∧ s=3) := by
  by_cases cap : s ≤ 21
  · rcases h with rfl|rfl|rfl <;> interval_cases s <;> decide +kernel
  · have start : shortcutStep^[21] Y=1 ∨ shortcutStep^[21] Y=2 := by
      rcases h with rfl|rfl|rfl <;> decide +kernel
    have r := small_iter (s-21) _ start
    have eq : shortcutStep^[s] Y=shortcutStep^[s-21] (shortcutStep^[21] Y) := by
      rw [← iterate_add_apply]
      congr 1 <;> omega
    rw [eq]
    rcases r with h|h <;> rw [h] <;> omega

theorem suffix_forces_self (Y s E : ℕ) (h : Y=1 ∨ Y=8 ∨ Y=89)
    (lo : 102*3^E ≤ shortcutStep^[s] Y+2^E)
    (hi : shortcutStep^[s] Y+1 ≤ 102*3^E) :
    E=0 ∧ Y=89 ∧ s=3 := by
  obtain ⟨bound, only⟩ := census Y s h
  cases E with
  | zero =>
    simp only [pow_zero,mul_one] at lo hi
    exact ⟨rfl,only (by omega)⟩
  | succ E =>
    have two : (2:ℕ)^E ≤ 3^E := Nat.pow_le_pow_left (by decide) E
    have pos : 0 < (3:ℕ)^E := by positivity
    rw [pow_succ,pow_succ] at lo
    omega

end CollatzConjecture.TriplingSparseFirstContactSeeds
