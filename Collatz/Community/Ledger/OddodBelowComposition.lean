import Collatz.Community.Ledger.OddodSharpness

/-! Companion (lean-e):
single-creation composition. From B = 1 mod 9, ODDOD sends 9B-1 to
32B-6 (OddodPattern.oddod_apply); if moreover r >= 6 and 3^r | 32B-5
then r further O steps land below 4B-1 (OddodSharpness.oIter_below_of_dvd).
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodBelowComposition

open CollatzConjecture.OddodPattern CollatzConjecture.OddodSharpness

/-- Composed criterion, general `r >= 6`. -/
theorem oddod_then_oIter_below {r B : ℕ} (hr : 6 ≤ r) (hB1 : 1 ≤ B)
    (hB9 : B % 9 = 1) (h : 3 ^ r ∣ 32 * B - 5) :
    dStep (oStep (dStep (dStep (oStep (9 * B - 1))))) = 32 * B - 6 ∧
    oIter r (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) + 1
      = 2 ^ r * ((32 * B - 5) / 3 ^ r) ∧
    oIter r (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) < 4 * B - 1 := by
  have hodd := (oddod_apply hB9).2.2
  have hbelow := oIter_below_of_dvd hr hB1 h
  refine ⟨hodd, ?_, ?_⟩ <;> rw [hodd]
  · exact hbelow.1
  · exact hbelow.2

/-- Composed criterion at the sharp threshold `r = 6`, stated with
`padicValNat` via `feasibleRun_iff_le_padicValNat`'s divisibility form. -/
theorem oddod_then_six_below {B : ℕ} (hB1 : 1 ≤ B) (hB9 : B % 9 = 1)
    (h : 6 ≤ padicValNat 3 (32 * B - 5)) :
    oIter 6 (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) < 4 * B - 1 := by
  have hx : (32 * B - 6) + 1 = 32 * B - 5 := by omega
  have hdvd : 3 ^ 6 ∣ 32 * B - 5 := by
    have hrun : FeasibleRun 6 (32 * B - 6) := by
      rw [feasibleRun_iff_le_padicValNat, hx]; exact h
    rw [feasibleRun_iff_dvd, hx] at hrun; exact hrun
  exact (oddod_then_oIter_below (le_refl 6) hB1 hB9 hdvd).2.2

end CollatzConjecture.OddodBelowComposition
