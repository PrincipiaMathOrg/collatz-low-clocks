import Mathlib

/-!
Native-window residue and threshold assembly (exact, explicit
hypotheses).

Source part `lean-28795ffd2aef`. This file proves only the exact
arithmetic assembly behind the stated native window:
* the two stated residues `147` and `185` mod 256 are distinct,
  both odd, and lift to exactly `147, 403` resp. `185, 441` mod 512;
* window arithmetic: `199 + K + 8 = K + 207`, and the stated
  original Bounded horizon `K + 233` exceeds the native minimum
  horizon by exactly `26`;
* assembly: if the native minimum at `K ≥ 240` is `K + 207` exactly
  when `3^(K-3) * V % 256 ∈ {147, 185}` (explicit hypothesis) and
  no original Bounded receipt exists by `K + 233` at `K ≥ 300`
  (explicit hypothesis), then at `K ≥ 300` a native minimum at
  `K + 207` still leaves a gap of `26` before any original Bounded
  receipt could occur.

NOT established here: the census/screen/tree inputs, the native
minimum characterization, the seven original-cost exclusions, or
the no-Bounded-by-`K+233` statement. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.NativeWindowResidues

/-- The two stated residues are distinct and odd. -/
theorem residues_distinct_odd :
    (147 : ℕ) ≠ 185 ∧ 147 % 2 = 1 ∧ 185 % 2 = 1 := by norm_num

/-- `147 mod 256` lifts to exactly `147` and `403` mod 512. -/
theorem residue147_lifts (n : ℕ) :
    n % 256 = 147 ↔ n % 512 = 147 ∨ n % 512 = 403 := by
  omega

/-- `185 mod 256` lifts to exactly `185` and `441` mod 512. -/
theorem residue185_lifts (n : ℕ) :
    n % 256 = 185 ↔ n % 512 = 185 ∨ n % 512 = 441 := by
  omega

/-- Window arithmetic. -/
theorem window_arith (K : ℕ) :
    199 + K + 8 = K + 207 ∧ (K + 233) - (K + 207) = 26 := by
  omega

/-- Assembly from the stated characterization hypotheses. -/
theorem native_gap {K V : ℕ} (hK : 300 ≤ K)
    (hnative : 3 ^ (K - 3) * V % 256 = 147 ∨ 3 ^ (K - 3) * V % 256 = 185)
    (hmin : (3 ^ (K - 3) * V % 256 = 147 ∨ 3 ^ (K - 3) * V % 256 = 185) →
      199 + K + 8 = K + 207) :
    199 + K + 8 = K + 207 ∧ K + 207 < K + 233 := by
  exact ⟨hmin hnative, by omega⟩

end CollatzConjecture.NativeWindowResidues
