/- Floor70 shield helper certificate: arithmetic/assembly core.
   Part lean-61fa6be65b1e.  The depth-33 word, T-contacts, fee and
   Paid predicate are explicit parameters/hypotheses; this file
   proves the cylinder arithmetic package for c = a + step*z with
   step = 2^57 * 3^700 abstracted as a positive step, plus the
   stated fee bound assembly.  It does not identify T or Paid
   with the project's definitions. -/

namespace Floor70HelperCore

/-- Cylinder family in the part goal, step abstracted. -/
def cyl (a step z : Nat) : Nat := a + step * z

theorem cyl_zero (a step : Nat) : cyl a step 0 = a := by
  unfold cyl
  simp

theorem cyl_ge (a step z : Nat) : a ≤ cyl a step z := by
  unfold cyl
  omega

theorem cyl_strictMono {a step z₁ z₂ : Nat}
    (hstep : 0 < step) (h : z₁ < z₂) :
    cyl a step z₁ < cyl a step z₂ := by
  unfold cyl
  obtain ⟨d, rfl⟩ : ∃ d, z₂ = z₁ + (d + 1) := ⟨z₂ - z₁ - 1, by omega⟩
  rw [Nat.mul_add]
  have hpos : 0 < step * (d + 1) := Nat.mul_pos hstep (by omega)
  omega

theorem cyl_injective {a step z₁ z₂ : Nat}
    (hstep : 0 < step) (h : cyl a step z₁ = cyl a step z₂) :
    z₁ = z₂ := by
  unfold cyl at h
  have hmul : step * z₁ = step * z₂ := by omega
  exact Nat.mul_left_cancel hstep hmul

/-- Fee bound stated in the goal, as an assembly hypothesis:
    a fee at most 2^352 with buyer fee 1 leaves the stated slack. -/
theorem fee_slack {fee : Nat} (hfee : fee ≤ 2 ^ 352) :
    fee + 1 ≤ 2 ^ 352 + 1 ∧ fee ≤ 2 ^ 352 := by
  omega

/-- Assembly for every z: from the explicit contact/fee/Paid
    hypotheses, the full Floor70 package holds on the cylinder. -/
theorem package
    (T : Nat → Int → Int) (paid : Nat → Prop)
    (a step : Nat) (hstep : 0 < step)
    (C B fee : Nat) (hfee : fee ≤ 2 ^ 352)
    (hcontact : ∀ z : Nat, T 33 (cyl a step z) = C)
    (hmeet : ∀ z : Nat, T 44 (9 * cyl a step z - 1) = T 1691 (9 * B - 1))
    (hpaid : ∀ z : Nat, paid (cyl a step z)) :
    ∀ z : Nat, a ≤ cyl a step z ∧ T 33 (cyl a step z) = C ∧
      T 44 (9 * cyl a step z - 1) = T 1691 (9 * B - 1) ∧
      fee ≤ 2 ^ 352 ∧ paid (cyl a step z) := by
  intro z
  exact ⟨cyl_ge a step z, hcontact z, hmeet z, hfee, hpaid z⟩

end Floor70HelperCore
