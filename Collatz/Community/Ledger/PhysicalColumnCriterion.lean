import Collatz.Community.Ledger.ColumnKernelReadout
import Collatz.Community.Ledger.PrimitiveBinaryColumn
import Collatz.Community.Ledger.NegativeFloorBinarySection

namespace CollatzConjecture.PhysicalColumnCriterion

open Function KernelSectionTransport KernelResidueInterleave
open private endpoint label_iterate from Collatz.Community.Ledger.PrimitiveBinaryColumn

/-- One proper dyadic column at a nonzero residue has finite binary kernel
exactly when the shortcut-invariant predicate does. -/
theorem binFinite_iff_dyadic_column {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {e r : ℕ}
    (hr0 : 0 < r) (hr : r < 2^e) :
    BinFinite P ↔ BinFinite (fun n => P (2^e*n+r)) := by
  refine ⟨fun hf => hf.section e r hr, ?_⟩
  intro hf
  obtain ⟨o, b, _, _, hu, h⟩ := PrimitiveBinaryColumn.readout hp hr0 hr
  rw [funext fun n => propext (h n)] at hf
  exact ColumnKernelReadout.binFinite_of_column hp o b hu hf

/-- The column with positive grade and an arbitrary binary delay has the
same kernel finiteness criterion, using only shortcut invariance. -/
theorem binFinite_iff_floor_column {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ}
    (hG : 0 < G) (L : ℕ) :
    BinFinite P ↔ BinFinite (NegativeFloorBinarySection.column P G L) := by
  have h : 1 < (2 : ℕ)^G := Nat.one_lt_two_pow hG.ne'
  have hle : (2 : ℕ)^G ≤ 2^(G+L) := Nat.pow_le_pow_right (by decide) (by omega)
  exact binFinite_iff_dyadic_column hp (by omega) (by omega)

/-- Physical rows with ternary-power reduced stride and ternary-unit offset
retain the kernel finiteness criterion after a fixed shortcut prefix. -/
theorem binFinite_iff_physical_column {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n)))
    (d j b : ℕ) (hb : ¬ 3 ∣ b) :
    BinFinite P ↔ BinFinite (fun n => P (2^d*3^j*n+b)) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => hb (h ▸ dvd_zero 3))
  constructor
  · intro hf
    apply binFinite_of_residue_affine hf (q := 1) (by decide)
      (fun _ => 2^d*3^j) (fun _ => b)
    intro r n
    simp
  · intro hf
    let a := shortcutStep^[d] b
    let o := shortcutOddCount d b
    have hu : ¬ 3 ∣ a := fun h => hb ((endpoint d b hb0).2.2 h).1
    have image (n : ℕ) : shortcutStep^[d] (2^d*3^j*n+b) = 3^(o+j)*n+a := by
      rw [Nat.add_comm, Nat.mul_assoc, shortcutIterate_add_pow, shortcutSlope_eq_three_pow,
        pow_add]
      dsimp [o, a]
      ring
    have label (n : ℕ) : P (2^d*3^j*n+b) ↔ P (3^(o+j)*n+a) := by
      rw [← image n]
      exact label_iterate hp d _
    rw [funext fun n => propext (label n)] at hf
    exact ColumnKernelReadout.binFinite_of_column hp (o+j) a hu hf

theorem binFinite_iff_three_rows {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) :
    (BinFinite P ↔ BinFinite (fun n => P (288*n+244))) ∧
    (BinFinite P ↔ BinFinite (fun n => P (144*n+91))) ∧
    (BinFinite P ↔ BinFinite (fun n => P (288*n+82))) :=
  ⟨binFinite_iff_physical_column hp 5 2 244 (by decide),
    binFinite_iff_physical_column hp 4 2 91 (by decide),
    binFinite_iff_physical_column hp 5 2 82 (by decide)⟩

end CollatzConjecture.PhysicalColumnCriterion

#print axioms CollatzConjecture.PhysicalColumnCriterion.binFinite_iff_dyadic_column
#print axioms CollatzConjecture.PhysicalColumnCriterion.binFinite_iff_floor_column

#print axioms CollatzConjecture.PhysicalColumnCriterion.binFinite_iff_three_rows
