import Collatz.Community.Ledger.Row314GradedCriterion

namespace CollatzConjecture.Row314OppositeAnchorChecked

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev five (t : ℕ) : ℕ := 82779146911 + 2^155 * 3^13 * t

/-- The residue of each legacy cut is incompatible with the matched comp-five anchor. -/
theorem five_not_checked (X : ℕ → Prop) (t : ℕ) :
    ¬ Row314GradedCriterion.Checked X (five t) := by
  intro hit
  rcases hit with ⟨z, e⟩ | ⟨z, e⟩ | interior | ⟨v, address, cells⟩
  · unfold five at e
    repeat' first | cases e | omega
  · unfold five at e
    repeat' first | cases e | omega
  · rcases interior with e | e | e
    · unfold Row314JointInterior.Part0 five at e
      repeat' first | cases e | omega
    · unfold Row314JointInterior.Part1 five at e
      repeat' first | cases e | omega
    · unfold Row314JointInterior.Part2 five at e
      omega
  · unfold five at address
    rcases cells with (direct | more) | virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega

#print axioms five_not_checked

end CollatzConjecture.Row314OppositeAnchorChecked
