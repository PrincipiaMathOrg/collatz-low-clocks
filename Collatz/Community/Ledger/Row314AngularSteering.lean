import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314AngularSteering

/-- The angular displacement on residues of the physical parameter. -/
def shift (t slope : ℕ) (j : ZMod 1024) : ZMod 1024 :=
  t + slope * j + 1152 * j ^ 2

/-- Every odd linear coefficient makes this quadratic a permutation. -/
theorem bijective (t slope : ℕ) (odd : Odd slope) :
    Function.Bijective (shift t slope) := by
  have inj : Function.Injective (shift t slope) := by
    intro x y h
    let a := slope + 1152 * (x.val + y.val)
    have ha : Odd a := by
      obtain ⟨k, hk⟩ := odd
      exact ⟨k + 576 * (x.val + y.val), by dsimp [a]; omega⟩
    have cop : a.Coprime 1024 := Nat.Coprime.pow_right 10 (Nat.coprime_two_right.mpr ha)
    have hu := (ZMod.isUnit_iff_coprime a 1024).mpr cop
    have cast : (a : ZMod 1024) = slope + 1152 * (x+y) := by simp [a]
    apply hu.mul_left_inj.mp
    rw [cast]
    unfold shift at h
    calc
      x * (slope + 1152 * (x+y)) =
        (t + slope*x + 1152*x^2) - (t : ZMod 1024) + 1152*x*y := by ring
      _ = (t + slope*y + 1152*y^2) - (t : ZMod 1024) + 1152*x*y := by rw [h]
      _ = y * (slope + 1152 * (x+y)) := by ring
  exact ⟨inj, Finite.surjective_of_injective inj⟩

/-- The selected representative is bounded independently of the initial parameter. -/
theorem hits (t slope target : ℕ) (odd : Odd slope) :
    ∃ j : ℕ, j < 1024 ∧ (t + slope*j + 1152*j^2) % 1024 = target % 1024 := by
  obtain ⟨x, hx⟩ := (bijective t slope odd).surjective (target : ZMod 1024)
  refine ⟨x.val, x.val_lt, ?_⟩
  have eq : ((t + slope*x.val + 1152*x.val^2 : ℕ) : ZMod 1024) = target := by
    simpa [shift] using hx
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

theorem hits35 (t slope : ℕ) (odd : Odd slope) :
    ∃ j : ℕ, j < 1024 ∧ (t + slope*j + 1152*j^2) % 1024 = 35 :=
  hits t slope 35 odd

/-- Reduce a signed linear coefficient before choosing the same bounded witness. -/
theorem hits35_signed (t : ℕ) (slope : ℤ) (odd : Odd slope) :
    ∃ j : ℕ, j < 1024 ∧ ((t : ℤ) + slope*j + 1152*(j : ℤ)^2) % 1024 = 35 := by
  let r := (slope % 1024).toNat
  have hr : (r : ℤ) = slope % 1024 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have oddr : Odd r := by
    obtain ⟨k, hk⟩ := odd
    exact ⟨r/2, by omega⟩
  obtain ⟨j, hj, hit⟩ := hits35 t r oddr
  refine ⟨j, hj, ?_⟩
  have zhit : ((t : ℤ) + (r : ℤ)*j + 1152*(j : ℤ)^2) % 1024 = 35 := by
    exact_mod_cast hit
  have parts : slope = (r : ℤ) + 1024 * (slope / 1024) := by omega
  have split : (t : ℤ) + slope*j + 1152*(j : ℤ)^2 =
      ((t : ℤ) + (r : ℤ)*j + 1152*(j : ℤ)^2) + 1024*((slope/1024)*j) := by
    conv_lhs => rw [parts]
    ring
  rw [split]
  omega

end CollatzConjecture.Row314AngularSteering
