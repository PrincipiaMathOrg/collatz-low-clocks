import Mathlib.Data.Nat.Log

/-!
Group-cancellation stabilisation arithmetic (tcejvan19, note n-5a0a47f1de).

The source claim is: with `L_e = floor (log_3 (2^e - 1))`, pole cancellation
`m_can = V + 2` where `V = v3(M)`, and group cancellation `V <= e * L_e`,
one gets `m_can <= 30` for `e <= 7` (contact 1) and `m_can <= 20` for
`e <= 6` (contact 2).

The gap-group decomposition, the pole identity, the group-cancellation bound
itself, and the `m <= 80` zero-hit search are outside inputs and appear here
only as explicit hypotheses.  What is proved unconditionally is the exact
`L_e` arithmetic and the stabilisation bounds from those interfaces.
No callback is discharged.
-/

namespace GroupCancellationStabilisation

/-- `L_e = floor (log_3 (2^e - 1))`. -/
def L (e : Nat) : Nat := Nat.log 3 (2 ^ e - 1)

theorem L_six : L 6 = 3 := by unfold L; decide

theorem L_seven : L 7 = 4 := by unfold L; decide

/-- Exact values of `e * L_e` up to the contact-1 bound. -/
theorem e_mul_L_le_of_le_seven {e : Nat} (he : e ≤ 7) : e * L e ≤ 28 := by
  have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold L <;> decide

/-- Exact values of `e * L_e` up to the contact-2 bound. -/
theorem e_mul_L_le_of_le_six {e : Nat} (he : e ≤ 6) : e * L e ≤ 18 := by
  have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold L <;> decide

/-- Stabilisation from the two interfaces, in general form. -/
theorem m_can_le {m V e : Nat}
    (hpole : m = V + 2) (hgroup : V ≤ e * L e) :
    m ≤ e * L e + 2 := by omega

/-- Contact 1: `e <= 7` gives `m_can <= 30`. -/
theorem m_can_le_thirty {m V e : Nat}
    (hpole : m = V + 2) (hgroup : V ≤ e * L e) (he : e ≤ 7) :
    m ≤ 30 := by
  have h := e_mul_L_le_of_le_seven he
  omega

/-- Contact 2: `e <= 6` gives `m_can <= 20`. -/
theorem m_can_le_twenty {m V e : Nat}
    (hpole : m = V + 2) (hgroup : V ≤ e * L e) (he : e ≤ 6) :
    m ≤ 20 := by
  have h := e_mul_L_le_of_le_six he
  omega

/-- Consumer form: a hitting template with `m > 30` cannot have `e <= 7`
under the pole and group-cancellation interfaces. -/
theorem e_gt_seven_of_m_gt_thirty {m V e : Nat}
    (hpole : m = V + 2) (hgroup : V ≤ e * L e) (hm : 30 < m) :
    7 < e := by
  rcases Nat.lt_or_ge e 8 with h | h
  · exact absurd (m_can_le_thirty hpole hgroup (by omega)) (by omega)
  · omega

/-- Consumer form: a hitting template with `m > 20` cannot have `e <= 6`
under the pole and group-cancellation interfaces. -/
theorem e_gt_six_of_m_gt_twenty {m V e : Nat}
    (hpole : m = V + 2) (hgroup : V ≤ e * L e) (hm : 20 < m) :
    6 < e := by
  rcases Nat.lt_or_ge e 7 with h | h
  · exact absurd (m_can_le_twenty hpole hgroup (by omega)) (by omega)
  · omega

end GroupCancellationStabilisation

#print axioms GroupCancellationStabilisation.m_can_le_thirty
#print axioms GroupCancellationStabilisation.m_can_le_twenty
#print axioms GroupCancellationStabilisation.e_gt_seven_of_m_gt_thirty
