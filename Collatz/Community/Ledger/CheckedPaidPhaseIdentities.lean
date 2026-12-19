import Mathlib.Tactic

namespace CheckedPaidPhaseIdentities

/-- Edge Checked criterion interface: under the explicit hypothesis that
Edge Checked is equivalent to `m = 24 mod 81`, the criterion is the
existence of a quotient. -/
theorem edge_checked_iff_exists {Checked : ℕ → Prop} {m : ℕ}
    (h : Checked m ↔ m % 81 = 24) :
    Checked m ↔ ∃ k : ℕ, m = 81 * k + 24 := by
  rw [h]
  constructor
  · intro hm
    exact ⟨m / 81, by omega⟩
  · rintro ⟨k, rfl⟩
    omega

/-- Ray status interface: ray 17 never Checked and ray 2 always Checked,
as explicit hypotheses, give the two ray verdicts. -/
theorem ray_verdicts {CheckedRay : ℕ → Prop}
    (h17 : ¬ CheckedRay 17) (h2 : CheckedRay 2) :
    ¬ CheckedRay 17 ∧ CheckedRay 2 :=
  ⟨h17, h2⟩

/-- Contracted/Covered false interface. -/
theorem contracted_covered_false {Contracted Covered : Prop}
    (hc : ¬ Contracted) (hv : ¬ Covered) :
    ¬ Contracted ∧ ¬ Covered :=
  ⟨hc, hv⟩

/-- Phase identity normal form: for `S = 46 + t`,
`3^13 * 2^(S-46) - 1 = 3^13 * 2^t - 1` over the integers. -/
theorem phase_identity_normal_form (t : ℕ) :
    (3 : ℤ) ^ 13 * 2 ^ ((46 + t) - 46) - 1 = 3 ^ 13 * 2 ^ t - 1 := by
  norm_num

/-- The phase value at `t = 0` is `3^13 - 1 = 1594322`. -/
theorem phase_value_zero :
    (3 : ℤ) ^ 13 * 2 ^ (0 : ℕ) - 1 = 1594322 := by norm_num

/-- For `t ≥ 1` the phase value `3^13 * 2^t - 1` is odd. -/
theorem phase_value_odd {t : ℕ} (ht : 1 ≤ t) :
    Odd ((3 : ℤ) ^ 13 * 2 ^ t - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = u + 1 := ⟨t - 1, by omega⟩
  use (3 : ℤ) ^ 13 * 2 ^ u - 1
  ring

/-- DL phase identity interface: if `T46 (9*B - 1)` equals the phase
expression (explicit hypothesis), it has the normal form above. -/
theorem dl_phase_identity {T46 : ℤ → ℤ} {B : ℤ} {t : ℕ}
    (h : T46 (9 * B - 1) = 3 ^ 13 * 2 ^ ((46 + t) - 46) - 1) :
    T46 (9 * B - 1) = 3 ^ 13 * 2 ^ t - 1 := by
  rw [h, phase_identity_normal_form]

/-- Checked/Paid reduction interface: if Paid is equivalent to Checked
(explicit hypothesis) and Edge Checked is the mod-81 criterion, Paid is
the same criterion. -/
theorem paid_iff_mod81 {Checked Paid : ℕ → Prop} {m : ℕ}
    (hpaid : Paid m ↔ Checked m) (hchecked : Checked m ↔ m % 81 = 24) :
    Paid m ↔ ∃ k : ℕ, m = 81 * k + 24 := by
  rw [hpaid]
  exact edge_checked_iff_exists hchecked

end CheckedPaidPhaseIdentities
