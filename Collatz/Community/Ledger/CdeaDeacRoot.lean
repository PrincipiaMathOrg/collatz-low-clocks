import Mathlib

namespace CollatzConjecture
namespace CdeaDeacRoot

/-- Letters from `x₀ = 0`: `A x = (x-2)/2`, `C x = (x+c)/2`,
`D x = (3x+c)/2`, `E x = (3x-2)/2`, depending on the real parameter `c`. -/
noncomputable def A (x : ℝ) : ℝ := (x - 2) / 2
noncomputable def C (c x : ℝ) : ℝ := (x + c) / 2
noncomputable def D (c x : ℝ) : ℝ := (3 * x + c) / 2
noncomputable def E (x : ℝ) : ℝ := (3 * x - 2) / 2

theorem C_iterate (c : ℝ) (g : ℕ) (x : ℝ) :
    (C c)^[g] x = (1 / 2 : ℝ) ^ g * x + c * (1 - (1 / 2 : ℝ) ^ g) := by
  induction g generalizing x with
  | zero => simp
  | succ g ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold C
    rw [pow_succ]
    ring

theorem D_iterate (c : ℝ) (n : ℕ) (x : ℝ) :
    (D c)^[n] x = (3 / 2 : ℝ) ^ n * x + c * ((3 / 2 : ℝ) ^ n - 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold D
    rw [pow_succ]
    ring

theorem E_iterate (n : ℕ) (x : ℝ) :
    (E)^[n] x = (3 / 2 : ℝ) ^ n * x - 2 * ((3 / 2 : ℝ) ^ n - 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold E
    rw [pow_succ]
    ring

/-- `beta` value of the word `C^g D^D E^s A^1` from `0` (counts
`(a,g,D,s) = (1,g,D,s)`), blocks applied left to right. -/
noncomputable def betaCDEA (c : ℝ) (g Dd s : ℕ) : ℝ :=
  A ((E)^[s] ((D c)^[Dd] ((C c)^[g] 0)))

/-- `beta` value of the word `D^D E^s A^1 C^g` from `0`. -/
noncomputable def betaDEAC (c : ℝ) (g Dd s : ℕ) : ℝ :=
  (C c)^[g] (A ((E)^[s] ((D c)^[Dd] 0)))

/-- The CDEA–DEAC difference is affine in `c`:
`CDEA - DEAC = (1-Y)(V(2U-1)/2 - 1) c - V(1-Y)` with
`Y = (1/2)^g`, `U = (3/2)^D`, `V = (3/2)^s`. -/
theorem cdea_sub_deac (c : ℝ) (g Dd s : ℕ) :
    betaCDEA c g Dd s - betaDEAC c g Dd s
      = (1 - (1 / 2 : ℝ) ^ g) * ((3 / 2 : ℝ) ^ s * (2 * (3 / 2 : ℝ) ^ Dd - 1) / 2 - 1) * c
        - (3 / 2 : ℝ) ^ s * (1 - (1 / 2 : ℝ) ^ g) := by
  unfold betaCDEA betaDEAC A
  rw [C_iterate, D_iterate, E_iterate, D_iterate, E_iterate, C_iterate]
  ring

/-- The root `c*(s,D) = 2V / (V(2U-1) - 2)`, independent of `g`
(hence of `delta`). -/
noncomputable def cstar (Dd s : ℕ) : ℝ :=
  2 * (3 / 2 : ℝ) ^ s / ((3 / 2 : ℝ) ^ s * (2 * (3 / 2 : ℝ) ^ Dd - 1) - 2)

/-- Factorised form: `CDEA - DEAC = (1-Y) * ((V(2U-1)-2)/2) * (c - c*)`
whenever the denominator is nonzero. -/
theorem cdea_sub_deac_factor (c : ℝ) (g Dd s : ℕ)
    (hden : (3 / 2 : ℝ) ^ s * (2 * (3 / 2 : ℝ) ^ Dd - 1) - 2 ≠ 0) :
    betaCDEA c g Dd s - betaDEAC c g Dd s
      = (1 - (1 / 2 : ℝ) ^ g)
        * (((3 / 2 : ℝ) ^ s * (2 * (3 / 2 : ℝ) ^ Dd - 1) - 2) / 2)
        * (c - cstar Dd s) := by
  rw [cdea_sub_deac]
  unfold cstar
  field_simp

/-- `f(V) = 2V / (V(2U-1) - 2)` is strictly decreasing in `V > 0`
wherever both denominators are positive. -/
theorem cstar_antitone {U V₁ V₂ : ℝ} (_hV : 0 < V₁) (hlt : V₁ < V₂)
    (h₁ : 0 < V₁ * (2 * U - 1) - 2) (h₂ : 0 < V₂ * (2 * U - 1) - 2) :
    2 * V₂ / (V₂ * (2 * U - 1) - 2) < 2 * V₁ / (V₁ * (2 * U - 1) - 2) := by
  rw [div_lt_div_iff₀ h₂ h₁]
  nlinarith [hlt]

/-- Hence `c*(2,D) > c*(4,D)` whenever the denominators are positive,
since `V(2) = 9/4 < 81/16 = V(4)`: the razor margin is always positive. -/
theorem cstar_two_gt_four (Dd : ℕ)
    (h₂ : 0 < (3 / 2 : ℝ) ^ 2 * (2 * (3 / 2 : ℝ) ^ Dd - 1) - 2)
    (h₄ : 0 < (3 / 2 : ℝ) ^ 4 * (2 * (3 / 2 : ℝ) ^ Dd - 1) - 2) :
    cstar Dd 4 < cstar Dd 2 := by
  unfold cstar
  have h := cstar_antitone (U := (3 / 2 : ℝ) ^ Dd)
    (V₁ := (3 / 2 : ℝ) ^ 2) (V₂ := (3 / 2 : ℝ) ^ 4)
    (by norm_num) (by norm_num) h₂ h₄
  exact h

end CdeaDeacRoot
end CollatzConjecture
