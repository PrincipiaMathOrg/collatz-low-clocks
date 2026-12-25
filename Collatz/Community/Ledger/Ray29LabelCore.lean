import Mathlib

/- Ray29 bridge tickets: label/branch arithmetic slice.
Second staged slice of lean-8b67a2b877ac, deepening Ray29BridgeCore.
Concrete f7/f8 Ticket certificates, B(t) family and depth-31 branch
data are NOT established here. This file proves: exact 2^30 and 2^31
values; any port of form 9f-1 is 8 mod 9, so ports 122 and 2103
(both 5 and 6 mod 9 in the stated forms) cannot arise, while 2105
does (f=234); depth-31 residue determines depth-30 residue; ticket
bound strict form f+1 <= 2^30*B. Collatz is not proved; neither open
step is discharged. -/

namespace CollatzConjecture.Ray29LabelCore

theorem two_pow_30_value : (2 : ℕ) ^ 30 = 1073741824 := by norm_num

theorem two_pow_31_value : (2 : ℕ) ^ 31 = 2147483648 := by norm_num

/-- Any integer port of the form 9f-1 is congruent to 8 mod 9. -/
theorem port_mod_nine {f p : ℤ} (h : 9 * f - 1 = p) : p % 9 = 8 := by
  omega

/-- Port 122 cannot be 9f-1 for integer f (122 % 9 = 5). -/
theorem port_122_impossible {f : ℤ} : 9 * f - 1 ≠ 122 := by
  intro h; omega

/-- Port 2103 cannot be 9f-1 for integer f (2103 % 9 = 6). -/
theorem port_2103_impossible {f : ℤ} : 9 * f - 1 ≠ 2103 := by
  intro h; omega

/-- The nearest attainable port above 2103 in this form is 2105,
realized by f = 234. -/
theorem port_2105_realized : 9 * (234 : ℤ) - 1 = 2105 := by norm_num

/-- Depth-31 branch residue determines the depth-30 residue. -/
theorem branch31_determines30 (r : ℕ) :
    (r % 2 ^ 31) % 2 ^ 30 = r % 2 ^ 30 :=
  Nat.mod_mod_of_dvd r (by norm_num)

/-- Same depth-31 residue gives same depth-30 residue. -/
theorem branch30_of_branch31 {r s : ℕ}
    (h : r % 2 ^ 31 = s % 2 ^ 31) : r % 2 ^ 30 = s % 2 ^ 30 := by
  rw [← branch31_determines30 r, ← branch31_determines30 s, h]

/-- Ticket bound strict form. -/
theorem ticket_bound_succ {f B : ℕ} (h : f < 2 ^ 30 * B) :
    f + 1 ≤ 2 ^ 30 * B := h

/-- Index labels 7 and 8 are distinct tickets. -/
theorem idx_distinct : (7 : ℕ) ≠ 8 := by norm_num

end CollatzConjecture.Ray29LabelCore
