import Mathlib

namespace CollatzConjecture.SparseNegativeCycleGate

/-- All ternary units have a bounded doubling prefix for the inverse cycle exit. -/
theorem exit_table : ∀ p : Fin 27, p.val % 3 ≠ 0 →
    ∃ a : Fin 22, 4 ≤ a.val ∧ 2^a.val * p.val % 27 = 19 := by
  decide +kernel

theorem exit_exponent (p : ℕ) (hp : p % 3 ≠ 0) :
    ∃ a : ℕ, 4 ≤ a ∧ a ≤ 21 ∧ 2^a * p % 27 = 19 := by
  let r : Fin 27 := ⟨p % 27, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by
    change p % 27 % 3 ≠ 0
    omega
  obtain ⟨a, ha, hm⟩ := exit_table r hr
  refine ⟨a.val, ha, by omega, ?_⟩
  simpa only [r, Nat.mul_mod, Nat.mod_mod] using hm

/-- After D^a I D, the magnitude is the required G residue. -/
theorem exit_residues (u : ℕ) (h16 : u % 16 = 0) (h27 : u % 27 = 19) :
    (4*u+2)/3 % 16 = 6 ∧ (4*u+2)/3 % 9 = 8 ∧ (4*u+2)%3=0 := by
  omega

end CollatzConjecture.SparseNegativeCycleGate
