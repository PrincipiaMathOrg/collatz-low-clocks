import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314BuyerCentreUnchecked

open Row314TwoFamilyIndependentFootprints (Checked)

def h (v : ℕ) : ℕ := 308039095855459744563698897908132+2772351862699137701073289910157312*v

theorem address (v : ℕ) : h v = 19001764+2^100*243*(1+9*v) := by
  simp only [h]
  norm_num <;> omega

set_option maxHeartbeats 0 in
/-- The Buyer and Independent tariffs use this same Checked predicate.
On this whole cofactor class none of its named checks applies. -/
theorem noChecked (v : ℕ) : ¬Checked (h v) := by
  intro hit
  rcases hit with ⟨t,e⟩ | ⟨t,e⟩ | middle | ⟨t,e,_⟩
  · unfold h at e
    repeat' first | cases e | omega
  · unfold h at e
    repeat' first | cases e | omega
  · rcases middle with a|a|a
    · unfold Row314JointInterior.Part0 h at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part1 h at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part2 h at a
      omega
  · unfold h at e
    omega

theorem noChecked_phase (v : ℕ) : ¬Checked (19001764+2^100*243*(1+9*v)) := by
  rw [← address]
  exact noChecked v

#print axioms noChecked_phase

end CollatzConjecture.Row314BuyerCentreUnchecked
