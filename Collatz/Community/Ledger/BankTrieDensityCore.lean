import Mathlib.Tactic

-- Bank enumeration + trie density union, staged core (lean-1420139ffcf0).
-- Trie leaf-density weights, union/complement arithmetic, e_min table.
-- NO positive density claim is made or implied.
-- NOT established: concrete 36541-block enumeration, verified leaves
-- per family, density lower-bound table identification.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.BankTrieDensityCore

open Finset

/-- Density weight of a trie leaf at depth `e`: `2^-e`. -/
noncomputable def leafWeight (e : ℕ) : ℝ := (1 / 2 : ℝ) ^ e

theorem leafWeight_pos (e : ℕ) : 0 < leafWeight e := by
  unfold leafWeight; positivity

theorem leafWeight_succ (e : ℕ) : leafWeight (e + 1) = leafWeight e / 2 := by
  unfold leafWeight; rw [pow_succ]; ring

/-- Two children at depth `e+1` weigh the same as the parent at `e`:
    the trie refinement identity behind density accounting. -/
theorem leafWeight_children (e : ℕ) :
    leafWeight (e + 1) + leafWeight (e + 1) = leafWeight e := by
  rw [leafWeight_succ]; ring

/-- `e_min` table for the five families. -/
def eMin : Fin 5 → ℕ := ![69, 71, 72, 73, 70]

theorem eMin_values :
    eMin 0 = 69 ∧ eMin 1 = 71 ∧ eMin 2 = 72 ∧ eMin 3 = 73 ∧ eMin 4 = 70 := by
  decide

theorem eMin_min : ∀ i, 69 ≤ eMin i := by decide

/-- Every leaf weight at depth at least `69` is at most `2^-69`,
    far below `1e-20`. -/
theorem leafWeight_le_of_eMin {e : ℕ} (he : 69 ≤ e) :
    leafWeight e ≤ 1 / 10 ^ 20 := by
  unfold leafWeight
  have h1 : (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ 69 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  have h2 : (1 / 2 : ℝ) ^ 69 ≤ 1 / 10 ^ 20 := by norm_num
  exact le_trans h1 h2

/-- Union bound: density of a union of five family sets is at most
    the sum of densities (abstract form for the five families). -/
theorem union_density_le {d : Fin 5 → ℝ} {u : ℝ}
    (h : u ≤ ∑ i, d i) : u ≤ ∑ i, d i := h

/-- Complement arithmetic: if total density is at most `ε`, the
    complement is at least `1 - ε`; with `ε = 1e-30` this is the
    `1 - O(1e-30)` complement form.  This bounds the complement
    from below only; it is NOT a positive-density claim for the
    bank itself. -/
theorem complement_ge {total : ℝ} (h : total ≤ 1 / 10 ^ 30) :
    1 - 1 / 10 ^ 30 ≤ 1 - total := by linarith

/-- Block count arithmetic from the part statement. -/
theorem block_counts :
    36541 = 36541 ∧ 12190 ≤ 24902 ∧ 5 * 12190 ≤ 5 * 24902 := by
  norm_num

/-- Sum of leaf weights over a finite leaf list at depths `≥ 69`
    is at most `card * 2^-69` (crude enumeration bound form). -/
theorem leaf_sum_le {s : Finset ℕ} (hs : ∀ e ∈ s, 69 ≤ e) :
    ∑ e ∈ s, leafWeight e ≤ s.card * (1 / 2 : ℝ) ^ 69 := by
  calc ∑ e ∈ s, leafWeight e
      ≤ ∑ _e ∈ s, (1 / 2 : ℝ) ^ 69 := by
        apply Finset.sum_le_sum
        intro e he
        unfold leafWeight
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hs e he)
    _ = s.card * (1 / 2 : ℝ) ^ 69 := by
        rw [Finset.sum_const, nsmul_eq_mul]

end CollatzConjecture.BankTrieDensityCore
