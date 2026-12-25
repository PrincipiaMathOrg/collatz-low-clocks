import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314TwoReturnEarlier13

private theorem along {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {a b : Nat} (h : shortcutStep a = b) : P a ↔ P b := by
  simpa only [h] using inv a

/-- The middle label agrees with each of the two return labels at u = 13 + 64k. -/
theorem paired (k : Nat) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : ∀ v : Nat, v % 2 = 1 → v < 13 + 64*k → (P v ↔ P (6*v+1))) :
    (P (6*(13+64*k)+1) ↔ P (12*(13+64*k)+1)) ∧
    (P (6*(13+64*k)+1) ↔ P (48*(13+64*k)+1)) := by
  have wFoooohhi : P (79 + 384 * k) ↔ P (67 + 324 * k) := by
    calc
      P (79 + 384 * k) ↔ P (119 + 576 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (179 + 864 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (269 + 1296 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (404 + 1944 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (202 + 972 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (101 + 486 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (67 + 324 * k) := by
        symm; apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
  have wBohhooh : P (157 + 768 * k) ↔ P (67 + 324 * k) := by
    calc
      P (157 + 768 * k) ↔ P (236 + 1152 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (118 + 576 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (59 + 288 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (89 + 432 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (134 + 648 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (67 + 324 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
  have wFoooohhigd : P (79 + 384 * k) ↔ P (22 + 108 * k) := by
    calc
      P (79 + 384 * k) ↔ P (119 + 576 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (179 + 864 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (269 + 1296 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (404 + 1944 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (202 + 972 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (101 + 486 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (67 + 324 * k) := by
        symm; apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (11 + 54 * k) := by
        have h := prior (11 + 54 * k) (by omega) (by omega)
        rw [show (67 + 324 * k) = 6*(11 + 54 * k)+1 by omega]
        exact h.symm
      _ ↔ P (22 + 108 * k) := by
        symm; apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
  have wDohohhhhh : P (625 + 3072 * k) ↔ P (22 + 108 * k) := by
    calc
      P (625 + 3072 * k) ↔ P (938 + 4608 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (469 + 2304 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (704 + 3456 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (352 + 1728 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (176 + 864 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (88 + 432 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (44 + 216 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
      _ ↔ P (22 + 108 * k) := by
        apply along inv
        unfold shortcutStep
        simp only [Nat.even_iff]
        split <;> omega
  rw [show 6*(13+64*k)+1 = 79+384*k by omega,
      show 12*(13+64*k)+1 = 157+768*k by omega,
      show 48*(13+64*k)+1 = 625+3072*k by omega]
  exact ⟨wFoooohhi.trans wBohhooh.symm, wFoooohhigd.trans wDohohhhhh.symm⟩

theorem middle (k : Nat) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : ∀ v : Nat, v % 2 = 1 → v < 13 + 64*k → (P v ↔ P (6*v+1)))
    (returns : P (12*(13+64*k)+1) ∨ P (48*(13+64*k)+1)) : P (6*(13+64*k)+1) := by
  obtain ⟨h2,h4⟩ := paired k inv prior
  exact returns.elim h2.mpr h4.mpr

end CollatzConjecture.Row314TwoReturnEarlier13
#print axioms CollatzConjecture.Row314TwoReturnEarlier13.paired
#print axioms CollatzConjecture.Row314TwoReturnEarlier13.middle
