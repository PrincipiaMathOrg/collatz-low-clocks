import Collatz.Community.Ledger.Row314RawOneDonor

namespace CollatzConjecture.Row314RowNineCrossedComparison
open TwoHelperBook (B E)
open ThreeHeightSixGateCertificates (value)
open private joinUL joinLU from Collatz.Community.Ledger.Row314RawOneDonor

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem donor_phase (t : ℕ) : E 9 t % 576 = 82 := by
  change (115398711442 + 626913312768*t) % 576 = 82
  omega

theorem contacts (t : ℕ) :
    shortcutStep^[40] (B 9 t) = shortcutStep^[17] (9*E 9 t-1) ∧
    shortcutStep^[23] (9*B 9 t-1) = shortcutStep^[0] (E 9 t) := by
  have caller : B 9 t = value ⟨1821527797042,9895604649984⟩ t := rfl
  have donor : E 9 t = value ⟨115398711442,626913312768⟩ t := rfl
  rw [caller, donor]
  constructor
  · exact joinLU (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  · exact joinUL (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

/-- A minimum over eligible comparisons that includes the crossed contacts excludes this row
whenever its row-9 donor is cheaper. This test is independent of the implementation of the bank. -/
theorem not_minimum {W : ℕ → ℕ} {Eligible : ℕ → Prop} {Link : ℕ → ℕ → Prop}
    (one : ∀ n, n % 576 = 82 → Eligible n)
    (crossed : ∀ {x y i j k l : ℕ},
      shortcutStep^[i] x = shortcutStep^[j] (9*y-1) →
      shortcutStep^[k] (9*x-1) = shortcutStep^[l] y → Link x y)
    (t : ℕ) (cheap : W (E 9 t) < W (B 9 t)) :
    ¬(∀ y, Eligible y → Link (B 9 t) y → W (B 9 t) ≤ W y) := by
  intro minimal
  obtain ⟨lower,upper⟩ := contacts t
  exact (not_le_of_gt cheap) (minimal (E 9 t) (one _ (donor_phase t)) (crossed lower upper))

#print axioms contacts
#print axioms not_minimum
end CollatzConjecture.Row314RowNineCrossedComparison
