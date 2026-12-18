import Mathlib

/-!
# Cylinder hull coarsening

Abstract form of the six-cylinder hull statement (source note n-eeed5d33f4):
for residue cylinders `r i mod M i`, the coarsest containing cylinder has
modulus `M* = gcd(all M i, all r i - r 0)` and residue `r 0 mod M*`.
With equal modulus `M`, the extra density of the hull over the six
cylinders is `1/M* - 6/M`, which is `0` iff `M = 6 * M*`.
Census/disjointness inputs remain explicit hypotheses where needed.
-/

namespace CylinderHullCoarsening

/-- Hull modulus: gcd of all moduli and all residue differences from `r 0`. -/
def hullModulus (r : Fin 6 → ℤ) (M : Fin 6 → ℕ) : ℕ :=
  Finset.gcd Finset.univ (fun i => Nat.gcd (M i) (r i - r 0).natAbs)

theorem hullModulus_dvd_modulus (r : Fin 6 → ℤ) (M : Fin 6 → ℕ) (i : Fin 6) :
    hullModulus r M ∣ M i :=
  dvd_trans (Finset.gcd_dvd (Finset.mem_univ i)) (Nat.gcd_dvd_left _ _)

theorem hullModulus_dvd_diff (r : Fin 6 → ℤ) (M : Fin 6 → ℕ) (i : Fin 6) :
    hullModulus r M ∣ (r i - r 0).natAbs :=
  dvd_trans (Finset.gcd_dvd (Finset.mem_univ i)) (Nat.gcd_dvd_right _ _)

/-- Optimality: any common divisor of all moduli and differences divides `M*`. -/
theorem dvd_hullModulus {r : Fin 6 → ℤ} {M : Fin 6 → ℕ} {d : ℕ}
    (hM : ∀ i, d ∣ M i) (hr : ∀ i, d ∣ (r i - r 0).natAbs) :
    d ∣ hullModulus r M :=
  Finset.dvd_gcd (fun i _ => Nat.dvd_gcd (hM i) (hr i))

/-- Each cylinder is contained in the hull cylinder `r 0 mod M*`. -/
theorem mem_hull {r : Fin 6 → ℤ} {M : Fin 6 → ℕ} {x : ℤ} (i : Fin 6)
    (hx : x ≡ r i [ZMOD (M i : ℤ)]) :
    x ≡ r 0 [ZMOD (hullModulus r M : ℤ)] := by
  have h1 : x ≡ r i [ZMOD (hullModulus r M : ℤ)] :=
    hx.of_dvd (by exact_mod_cast hullModulus_dvd_modulus r M i)
  have h2 : r i ≡ r 0 [ZMOD (hullModulus r M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have h := hullModulus_dvd_diff r M i
    have h' : (hullModulus r M : ℤ) ∣ r i - r 0 := by
      rw [← Int.natCast_dvd_natCast] at h
      exact dvd_trans h (by simp)
    exact dvd_neg.mp (by simpa using h')
  exact h1.trans h2

/-- Extra density of hull over six equal-modulus cylinders. -/
noncomputable def extraDensity (Mstar M : ℕ) : ℚ :=
  1 / Mstar - 6 / M

theorem extraDensity_eq (Mstar M : ℕ) :
    extraDensity Mstar M = 1 / (Mstar : ℚ) - 6 / (M : ℚ) := rfl

/-- Extra density is zero iff `M = 6 * M*` (positive moduli): the six
cylinders exactly tile the hull at the density level. -/
theorem extraDensity_eq_zero_iff {Mstar M : ℕ} (hstar : 0 < Mstar) (hM : 0 < M) :
    extraDensity Mstar M = 0 ↔ M = 6 * Mstar := by
  unfold extraDensity
  constructor
  · intro h
    have h1 : (1 : ℚ) / Mstar = 6 / M := by linarith
    rw [div_eq_div_iff (by exact_mod_cast hstar.ne') (by exact_mod_cast hM.ne')] at h1
    have : (M : ℚ) = 6 * Mstar := by linarith
    exact_mod_cast this
  · intro h
    subst h
    field_simp
    push_cast
    ring

/-- Extra density is nonnegative when `6 * M* ≤ M` (disjoint six cylinders
inside the hull force this at density level; stated as hypothesis). -/
theorem extraDensity_nonneg {Mstar M : ℕ} (hstar : 0 < Mstar) (hM : 0 < M)
    (h : 6 * Mstar ≤ M) : 0 ≤ extraDensity Mstar M := by
  unfold extraDensity
  rw [sub_nonneg]
  have h1 : (0:ℚ) < M := by exact_mod_cast hM
  have h2 : (0:ℚ) < Mstar := by exact_mod_cast hstar
  have h3 : (6 : ℚ) * Mstar ≤ M := by exact_mod_cast h
  rw [div_le_iff₀ h1]
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h2]
  linarith

end CylinderHullCoarsening

#print axioms CylinderHullCoarsening.mem_hull
#print axioms CylinderHullCoarsening.extraDensity_eq_zero_iff
