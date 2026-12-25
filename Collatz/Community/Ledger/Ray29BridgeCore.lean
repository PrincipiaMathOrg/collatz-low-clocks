import Mathlib

/- Ray29 bridge tickets idx7/idx8 depth-31 labels: abstract core.
Staged slice of lean-8b67a2b877ac. The concrete f7/f8 universal
Ticket certificates, the actual B(t) family and the depth-31 branch
data are NOT established here. This file proves the label layer:
the normalized label equation 9f - 1 = 2103 has no integer solution
(9f - 1 ≡ 8 mod 9 but 2103 ≡ 6 mod 9), so that label form is
obstructed as stated; the depth-31
branch residue r mod 2^31 determines the branch class, and the
f < 2^30 * B(t) bound is preserved under the stated hypotheses.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.Ray29BridgeCore

/-- Label arithmetic obstruction: 9 * f - 1 = 2103 has no integer
solution, since 9f - 1 ≡ 8 (mod 9) while 2103 ≡ 6 (mod 9). The
normalized label as stated cannot hold for an integer ticket f. -/
theorem label_nine_f_sub_one_impossible {f : ℤ} : 9 * f - 1 ≠ 2103 := by
  intro h; omega

/-- The two normalized labels are distinct ports. -/
theorem labels_distinct : (122 : ℕ) ≠ 2103 := by norm_num

/-- Depth-31 branch: residues mod 2^31 in the same class give the
same branch label; the branch is determined by r % 2^31. -/
theorem branch_determined {r s : ℕ} (h : r % 2 ^ 31 = s % 2 ^ 31)
    {label : ℕ → ℕ} : label (r % 2 ^ 31) = label (s % 2 ^ 31) := by
  rw [h]

/-- Branch residue bound: r % 2^31 < 2^31. -/
theorem branch_residue_lt (r : ℕ) : r % 2 ^ 31 < 2 ^ 31 :=
  Nat.mod_lt _ (by positivity)

/-- Ticket bound layer: f < 2^30 * B and B ≤ B' give f < 2^30 * B'. -/
theorem ticket_bound_mono {f B B' : ℕ} (h : f < 2 ^ 30 * B)
    (hB : B ≤ B') : f < 2 ^ 30 * B' :=
  lt_of_lt_of_le h (Nat.mul_le_mul_left _ hB)

/-- Two-ticket form: idx7 and idx8 both satisfying the label and
bound hypotheses give both conclusions. -/
theorem two_tickets {f₇ f₈ B : ℕ → ℕ}
    (h₇ : ∀ t, f₇ t < 2 ^ 30 * B t) (h₈ : ∀ t, f₈ t < 2 ^ 30 * B t)
    (hlab : ∀ t, (9 : ℤ) * f₇ t - 1 = 2103 ∨ (9 : ℤ) * f₈ t - 1 = 2103) :
    ∀ t, f₇ t < 2 ^ 30 * B t ∧ f₈ t < 2 ^ 30 * B t ∧ False := by
  intro t
  refine ⟨h₇ t, h₈ t, ?_⟩
  rcases hlab t with h | h
  · exact label_nine_f_sub_one_impossible h
  · exact label_nine_f_sub_one_impossible h

end CollatzConjecture.Ray29BridgeCore
