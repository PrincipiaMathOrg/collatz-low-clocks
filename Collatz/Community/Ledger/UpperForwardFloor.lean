import Collatz.Community.Ledger.TriplingSparseFirstContact

namespace CollatzConjecture
open Function

/-- A row-zero source surviving its full bit-length horizon prevents a forward
wallet hit on the upper arm through the same horizon less two shortcut steps. -/
theorem upper_forward_floor (k : ℕ) (_hk : 1 ≤ k)
    (surv : ∀ j ≤ (39+576*k).size, 39+576*k ≤ shortcutStep^[j] (39+576*k)) :
    ∀ i, i+2 ≤ (39+576*k).size →
      10+144*k < 196609 * shortcutStep^[i] (9*(10+144*k)-1) := by
  intro i clock
  have odd (x : ℕ) (h : x%2=1) : shortcutStep x = (3*x+1)/2 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  have first : shortcutStep (39+576*k) = 59+864*k := by rw [odd _ (by omega)]; omega
  have second : shortcutStep (59+864*k) = 9*(10+144*k)-1 := by rw [odd _ (by omega)]; omega
  have twoSteps : shortcutStep^[2] (39+576*k) = 9*(10+144*k)-1 := by
    simpa only [iterate_succ_apply', iterate_zero_apply, first] using second
  have floor := surv (i+2) clock
  rw [iterate_add_apply,twoSteps] at floor
  omega

/-- The arithmetic floor applied to the project's literal OOR witness. -/
theorem oorWitness_upper_no_forward_payment {B : ℕ}
    (h : TriplingSparseObstruction.oorWitness B) {i : ℕ}
    (clock : i ≤ (4*B-1).size-2) :
    ¬ 196609 * shortcutStep^[i] (9*B-1) ≤ B := by
  obtain ⟨j,hB,two,surv⟩ := h
  have src : 4*B-1 = 615+576*j := by omega
  have cap := Nat.size_le_size (show 2 ≤ 615+576*j by omega)
  change 2 ≤ (615+576*j).size at cap
  rw [src] at clock
  have floor := surv (i+2) (by omega)
  rw [iterate_add_apply,two] at floor
  omega

end CollatzConjecture
