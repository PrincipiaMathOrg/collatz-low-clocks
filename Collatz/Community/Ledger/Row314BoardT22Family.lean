import Collatz.Community.Ledger.Row314BoardT22Shield
import Collatz.Community.Ledger.Row314BoardTernaryFamilies

namespace CollatzConjecture.Row314BoardT22Family
open Row314BoardOriginalRemaining (Family Required)
open ThreeHeightSixGateCertificates (value)

theorem t22 (P : ℕ → Prop) : Family P 27 := by
  intro j
  let u := 57502883+150994944*j
  change Required P u
  intro _ cb _ _ _
  have addr : Row314CommonRank.parent (2*u) = value Row314BoardT22Shield.buyer j := by
    change 82 + 288*(2*(57502883+150994944*j)) = 33121660690+86973087744*j
    omega
  rcases cb with ⟨res,_⟩ | mark
  · rcases res.1 with ⟨_,shield⟩ | ⟨odd,_⟩
    · change Row314TwoFamilyIndependentFootprints.Shield (Row314CommonRank.parent (2*u)) at shield
      rw [addr] at shield
      exact (Row314BoardT22Shield.outside j shield).elim
    · omega
  · obtain ⟨_,h,_,_,_,terminal,_⟩ := mark
    rw [addr] at terminal
    exact (Row314BoardTernaryFamilies.no_terminal
      (f:=Row314BoardT22Shield.buyer) (by decide +kernel) j h terminal).elim

/-- The original Remaining test restricted to the other thirty families. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i ≠ 27 → i ≠ 30 → i ≠ 31 → i ≠ 32 → Family P i := by
  rw [Row314BoardTernaryFamilies.remaining_iff inv]
  constructor
  · exact fun all i _ => all i
  · intro rest i h30 h31 h32
    by_cases h27 : i = 27
    · exact h27 ▸ t22 P
    exact rest i h27 h30 h31 h32

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => i ≠ 27 ∧ i ≠ 30 ∧ i ≠ 31 ∧ i ≠ 32)).card =
      30 := by decide +kernel

#print axioms t22
#print axioms remaining_iff
#print axioms remaining_count
end CollatzConjecture.Row314BoardT22Family
