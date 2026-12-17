import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314BoardTernaryGraphClosed
import Collatz.Community.Ledger.Row314BoardTernaryFoot
import Collatz.Community.Ledger.Row314NestedPhysicalSupport

namespace CollatzConjecture.Row314BoardTernaryFamilies
open Row314BoardOriginalRemaining (Family Required)
open Row314CommonRank (parent)
open ThreeHeightSixGateCertificates (Form value)

/-- The original selected caller cannot have any terminal on these four rows. -/
theorem no_terminal {f : Form} (mem : f ∈ Row314BoardTernaryPrimitives.buyers) (j h : ℕ) :
    ¬ Row314CostedPointed.terminal h (value f j) := by
  rintro ⟨z,_,used,_⟩
  exact Row314BoardTernaryGraphClosed.no_endpoint used mem j rfl

private theorem excluded {P : ℕ → Prop} {u j : ℕ} {f : Form}
    (foot : f ∈ Row314BoardTernaryFoot.buyers)
    (bare : f ∈ Row314BoardTernaryPrimitives.buyers)
    (addr : parent (2*u) = value f j) : Required P u := by
  intro _ callback _ _ _
  have off : ¬Row314FootRank.Foot (parent (2*u)) := by
    rw [addr]
    exact Row314BoardTernaryFoot.outside foot j
  have marked := Row314NestedOutsideShield.marked_of_outside callback off
  obtain ⟨_,h,_,_,_,terminal,_⟩ := marked
  rw [addr] at terminal
  exact (no_terminal bare j h terminal).elim

/-- The original T4.1 callback, for every natural cofactor, under its literal hypotheses. -/
theorem t41 (P : ℕ → Prop) : Family P 30 := by
  intro j
  change Required P (1164799139+1358954496*j)
  apply excluded (f:=⟨670924304146,782757789696⟩) (j:=j) (by decide +kernel) (by decide +kernel)
  change 82+288*(2*(1164799139+1358954496*j)) = 670924304146+782757789696*j
  omega

/-- The original T4.2 callback on its entire progression. -/
theorem t42 (P : ℕ → Prop) : Family P 31 := by
  intro j
  change Required P (258829475+1358954496*j)
  apply excluded (f:=⟨149085777682,782757789696⟩) (j:=j) (by decide +kernel) (by decide +kernel)
  change 82+288*(2*(258829475+1358954496*j)) = 149085777682+782757789696*j
  omega

/-- The original T5.1 callback on its entire progression. -/
theorem t51 (P : ℕ → Prop) : Family P 32 := by
  intro j
  change Required P (3429723299+4076863488*j)
  apply excluded (f:=⟨1975520620306,2348273369088⟩) (j:=j) (by decide +kernel) (by decide +kernel)
  change 82+288*(2*(3429723299+4076863488*j)) = 1975520620306+2348273369088*j
  omega

/-- The original Remaining test after discharging T4.1, T4.2, and T5.1. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i ≠ 30 → i ≠ 31 → i ≠ 32 → Family P i := by
  rw [Row314BoardOriginalRemaining.remaining_iff inv]
  constructor
  · exact fun all i _ _ _ => all i
  · intro rest i
    by_cases h30 : i = 30
    · exact h30 ▸ t41 P
    by_cases h31 : i = 31
    · exact h31 ▸ t42 P
    by_cases h32 : i = 32
    · exact h32 ▸ t51 P
    exact rest i h30 h31 h32

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => i ≠ 30 ∧ i ≠ 31 ∧ i ≠ 32)).card = 31 := by
  decide +kernel

#print axioms t41
#print axioms t42
#print axioms t51
#print axioms remaining_iff
#print axioms remaining_count
end CollatzConjecture.Row314BoardTernaryFamilies
