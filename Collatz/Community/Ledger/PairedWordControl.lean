import Mathlib

namespace CollatzConjecture.PairedWordControl

/-- Conditional core for the paired-word control / linear Paid native
minimum part. The paired-word, control and Paid definitions are not
supplied in the part or its Agent chat thread (task text only), so
they are explicit inputs. Proved exactly: the `H + 8` minimum
assembly — a clock bound plus control at every index gives Paid
depth at least `H + 8` — and its contrapositive. No identification
with actual Row314 paired words is claimed. -/
theorem paid_ge_h_add_eight {paid clock H : ℚ}
    (hcontrol : clock + 8 ≤ paid) (hclock : H ≤ clock) :
    H + 8 ≤ paid := by
  linarith

/-- Family version over paired words. -/
theorem paid_ge_h_add_eight_family {ι : Type*}
    (paid clock : ι → ℚ) (H : ℚ)
    (hcontrol : ∀ i, clock i + 8 ≤ paid i)
    (hclock : ∀ i, H ≤ clock i) :
    ∀ i, H + 8 ≤ paid i :=
  fun i => paid_ge_h_add_eight (hcontrol i) (hclock i)

/-- Contrapositive: Paid below `H + 8` refutes the conjunction of
control and the clock bound. -/
theorem not_control_of_paid_lt {paid clock H : ℚ}
    (hlt : paid < H + 8) :
    ¬ (clock + 8 ≤ paid ∧ H ≤ clock) := by
  rintro ⟨h1, h2⟩
  exact absurd (paid_ge_h_add_eight h1 h2) (not_le.mpr hlt)

end CollatzConjecture.PairedWordControl
