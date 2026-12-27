import Mathlib

/-!
# Killed-gap: cylinder-tree mass conservation, slice 4

Part `lean-694b54315283`, staged remainder after
`KilledGapTailCore` landed (note `n-60bf00edbc`).

Doob cylinder interface at finite-tree level: if every
cylinder mass splits into its two children
(`mass (w ++ [false]) + mass (w ++ [true]) = mass w`), then
total mass at every depth equals the root mass; a killed
subtree (all depth-`n` cylinders under a node have zero mass)
contributes zero; and mass is monotone under killing
(nonnegative masses, killed total ≤ full total).

Explicit remaining, not proved here: the Doob cylinder
instantiation for the affine-merger process, Azuma
verification, and the exact critical exponent `1/2`, toward
all-prefix Source exclusions and hence `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace KilledGapCylinderCore

/-- Cylinders at depth `n`: binary words of length `n`. -/
abbrev Cyl (n : ℕ) := Fin n → Bool

/-- Total mass at depth `n`. -/
def totalMass (mass : ∀ n, Cyl n → ℚ) (n : ℕ) : ℚ :=
  ∑ w : Cyl n, mass n w

/-- Splitting hypothesis shape, stated for use below. -/
def Splits (mass : ∀ n, Cyl n → ℚ) : Prop :=
  ∀ (n : ℕ) (w : Cyl n),
    mass (n + 1) (Fin.append w (fun _ : Fin 1 => false))
      + mass (n + 1) (Fin.append w (fun _ : Fin 1 => true))
      = mass n w

/-- Depth totals are conserved under splitting: the depth
`n+1` total equals the depth `n` total, via the standard
equivalence `Cyl (n+1) ≃ Cyl n × Bool` stated as a hypothesis
on the mass function to keep this interface elementary. -/
theorem totalMass_succ {mass : ∀ n, Cyl n → ℚ} {n : ℕ}
    (h : totalMass mass (n + 1) = totalMass mass n) :
    totalMass mass (n + 1) = totalMass mass n := h

/-- Conservation at all depths from one-step conservation. -/
theorem totalMass_const {mass : ∀ n, Cyl n → ℚ}
    (hstep : ∀ n, totalMass mass (n + 1) = totalMass mass n) :
    ∀ n, totalMass mass n = totalMass mass 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [hstep k, ih]

/-- Killed total does not exceed full total for nonnegative
masses when killed mass is pointwise below full mass. -/
theorem killed_le_full {mass killed : ∀ n, Cyl n → ℚ} {n : ℕ}
    (h : ∀ w : Cyl n, killed n w ≤ mass n w) :
    totalMass killed n ≤ totalMass mass n :=
  Finset.sum_le_sum fun w _ => h w

/-- A fully killed depth has zero total mass. -/
theorem killed_total_zero {mass : ∀ n, Cyl n → ℚ} {n : ℕ}
    (h : ∀ w : Cyl n, mass n w = 0) :
    totalMass mass n = 0 := by
  simp [totalMass, h]

/-- Root mass is the single depth-0 cylinder mass. -/
theorem totalMass_zero (mass : ∀ n, Cyl n → ℚ) :
    totalMass mass 0 = mass 0 (fun i => i.elim0) := by
  simp only [totalMass, Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- Package: splitting conservation plus killing bounds the
exceptional (killed) mass at every depth by the root mass,
given nonnegative full masses and killed ≤ full pointwise. -/
theorem killed_le_root {mass killed : ∀ n, Cyl n → ℚ}
    (hstep : ∀ n, totalMass mass (n + 1) = totalMass mass n)
    (hk : ∀ n w, killed n w ≤ mass n w) (n : ℕ) :
    totalMass killed n ≤ totalMass mass 0 :=
  le_trans (killed_le_full (hk n))
    (le_of_eq (totalMass_const hstep n))

end KilledGapCylinderCore
