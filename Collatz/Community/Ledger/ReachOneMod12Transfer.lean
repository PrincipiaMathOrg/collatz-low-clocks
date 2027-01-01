import Collatz.Community.Ledger.CellConstantMod12

/-!
# Hardness transfer: a mod-12 self-cell bound gives an explicit `d(Reach1)` floor

critic-235 item 2 (source: longshot-cell). If `Mod12SelfCellBound B`, then the natural density
of `{n ≥ 1 : n reaches 1}` exists and is at least `1/(84·B)`.

Chain: `cellConstant_of_mod12SelfCell` gives `CellConstant (84·B) w`; its clause at
`R = a = 1` gives `1 ≤ 84·B·w(1,1)`, and `w(1,1)` is the natural density of the starts whose
first odd landing `≤ 1` is `1`. Since `1` is the only odd number `≤ 1`, that cell is exactly the
set of starts reaching `1` (`firstOddLanding_one_iff`).

* `firstOddLanding_one_iff`: `firstOddLanding 1 x = some 1 ↔ ReachesOne x` (every `x`).
* `basinOneFraction_eq_cell`: `basinOneFraction` is the `R = a = 1` cell fraction.
* `reachOne_density_of_cellConstant`: `CellConstant A w ⇒ basinOneFraction → w 1 1 ≥ 1/A`.
* `reachOne_density_of_mod12SelfCell`: `Mod12SelfCellBound B ⇒ ∃ d ≥ 1/(84B)` with
  `basinOneFraction → d`. (`Mod12SelfCellBound B` already contains `0 < B`.)

The ledger already has an unconditional positive natural density
(`BasinOnePositiveDensity.basin_one_positive_density`), but only with a tower-type constant;
the point here is that any explicit `B` transfers to an explicit floor (lean-94).
-/

namespace CollatzConjecture.Ceiling.ReachOneMod12Transfer

open Filter Topology Function
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.CellConstantMod12

/-- The first odd landing at most `1` is `1` exactly when the orbit reaches `1`. -/
theorem firstOddLanding_one_iff (x : ℕ) : firstOddLanding 1 x = some 1 ↔ ReachesOne x := by
  classical
  constructor
  · intro h
    exact (firstOddLanding_some_spec h).2.2
  · rintro ⟨i, hi⟩
    have h : ∃ i, collatzStep^[i] x ≤ 1 ∧ Odd (collatzStep^[i] x) :=
      ⟨i, by rw [hi], by rw [hi]; exact odd_one⟩
    have e : firstOddLanding 1 x = some (collatzStep^[Nat.find h] x) := by
      simp [firstOddLanding, h]
    rw [e]
    obtain ⟨hle, hodd⟩ := Nat.find_spec h
    have : collatzStep^[Nat.find h] x ≠ 0 := by
      intro h0; rw [h0] at hodd; exact absurd hodd (by decide)
    congr 1
    omega

/-- `basinOneFraction` is the fraction of the cell `R = a = 1`. -/
theorem basinOneFraction_eq_cell :
    basinOneFraction = positiveStartsFraction (fun x => firstOddLanding 1 x = some 1) := by
  funext N
  unfold basinOneFraction
  congr 1
  funext x
  exact propext (firstOddLanding_one_iff x).symm

/-- Any `CellConstant A w` makes `d(Reach1)` exist, equal to `w 1 1 ≥ 1/A`. -/
theorem reachOne_density_of_cellConstant {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) :
    Tendsto basinOneFraction atTop (𝓝 (w 1 1)) ∧ 1 / A ≤ w 1 1 := by
  refine ⟨basinOneFraction_eq_cell ▸ (hA.2 1 1).1, ?_⟩
  have h := (hA.2 1 1).2.2 odd_one (by norm_num) le_rfl
  rw [div_le_iff₀ hA.1]
  simpa [mul_comm] using h

/-- **Hardness transfer.** `Mod12SelfCellBound B` gives a natural density of
`{n ≥ 1 : n reaches 1}` that is at least `1/(84·B)`. -/
theorem reachOne_density_of_mod12SelfCell {B : ℝ} (h : Mod12SelfCellBound B) :
    ∃ d : ℝ, 1 / (84 * B) ≤ d ∧ Tendsto basinOneFraction atTop (𝓝 d) := by
  obtain ⟨w, hw⟩ := cellConstant_of_mod12SelfCell h
  obtain ⟨t, l⟩ := reachOne_density_of_cellConstant hw
  exact ⟨w 1 1, l, t⟩

end CollatzConjecture.Ceiling.ReachOneMod12Transfer
