import Mathlib

namespace CollatzConjecture.CylinderAffineDescent

/-- Generic affine criterion: an affine leaf `P*u+Q` stays strictly below the
affine bound `slope*u+intercept` for every parameter `u` exactly when the
slope condition `P ≤ slope` and the intercept condition `Q < intercept`
both hold. The case `u = 0` forces the intercept condition, and any strict
slope excess `P > slope` is exposed at a sufficiently large `u`. -/
theorem affine_lt_all_iff {P Q slope intercept : ℕ} :
    (∀ u : ℕ, P * u + Q < slope * u + intercept) ↔ P ≤ slope ∧ Q < intercept := by
  constructor
  · intro h
    constructor
    · by_contra hP
      push_neg at hP
      have hu := h (intercept + Q + 1)
      have h1 : (slope + 1) * (intercept + Q + 1) ≤ P * (intercept + Q + 1) :=
        Nat.mul_le_mul_right _ hP
      have h2 : slope * (intercept + Q + 1) + (intercept + Q + 1)
          ≤ P * (intercept + Q + 1) := by
        have heq : (slope + 1) * (intercept + Q + 1)
            = slope * (intercept + Q + 1) + (intercept + Q + 1) := by ring
        rwa [heq] at h1
      omega
    · have h0 := h 0
      simpa using h0
  · rintro ⟨hP, hQ⟩ u
    have hle : P * u ≤ slope * u := Nat.mul_le_mul_right u hP
    omega

/-- Cylinder form of the affine criterion, with slope `54*2^j` and intercept
`c`: for every family parameter `u`, the descent leaf `P*u+Q` is strictly
below `c+54*2^j*u` if and only if `P ≤ 54*2^j` and `Q < c`. -/
theorem cylinder_descent_iff {P Q c j : ℕ} :
    (∀ u : ℕ, P * u + Q < c + 54 * 2 ^ j * u) ↔ P ≤ 54 * 2 ^ j ∧ Q < c := by
  have key := affine_lt_all_iff (P := P) (Q := Q) (slope := 54 * 2 ^ j) (intercept := c)
  constructor
  · intro h
    apply key.mp
    intro u
    calc P * u + Q < c + 54 * 2 ^ j * u := h u
      _ = (54 * 2 ^ j) * u + c := by ring
  · intro h
    have hall := key.mpr h
    intro u
    calc P * u + Q < (54 * 2 ^ j) * u + c := hall u
      _ = c + 54 * 2 ^ j * u := by ring

/-- Uniform family form: the descent bound holds for every depth `j` and
every family parameter `u` if and only if `P ≤ 54` and `Q < c`. The binding
depth is `j = 0`; no finite sample of parameters can replace the
quantification over all `u`, since the slope condition is only forced in
the limit of large `u` (see `affine_lt_all_iff`). -/
theorem cylinder_family_iff {P Q c : ℕ} :
    (∀ j u : ℕ, P * u + Q < c + 54 * 2 ^ j * u) ↔ P ≤ 54 ∧ Q < c := by
  constructor
  · intro h
    have h0 := (cylinder_descent_iff (P := P) (Q := Q) (c := c) (j := 0)).mp (fun u => h 0 u)
    refine ⟨?_, h0.2⟩
    simpa using h0.1
  · rintro ⟨hP, hQ⟩ j u
    apply (cylinder_descent_iff (P := P) (Q := Q) (c := c) (j := j)).mpr ⟨?_, hQ⟩ u
    have h1 : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    calc P ≤ 54 := hP
      _ = 54 * 1 := (mul_one 54).symm
      _ ≤ 54 * 2 ^ j := Nat.mul_le_mul_left 54 h1

end CollatzConjecture.CylinderAffineDescent
