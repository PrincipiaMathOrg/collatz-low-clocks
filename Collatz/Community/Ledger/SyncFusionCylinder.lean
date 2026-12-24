import Collatz.Ledger.MixedResiduesMore

/-!
# Finite synchronous fusion cylinders for every integer offset

For every natural offset `c` there is a depth `H` and a residue `r < 2^H`
such that the two progressions `2^H*u + r` and `2^H*u + r + c` have equal
`H`-th shortcut iterates for every `u`.

The proof is a strong induction on `c`, keeping the downstream slope free.
An even offset halves after one step through an even residue. An offset
`4e+1` (with `e ≥ 1`) becomes `3e+1` after two steps through a residue
`4s+1`, and an offset `4e+3` becomes `3e+2` through a residue `4s+2`. In
both two-step cases the arms reach the common slope `3*2^H`, and the new
residue is matched with the inductive one because `3` is invertible modulo
`2^H`. The offset `1` is the explicit three-step collision `8u+4`, `8u+5`.
-/

namespace CollatzConjecture

namespace SyncFusionCylinder

open Function

theorem step_double (a : ℕ) : shortcutStep (2 * a) = a := by
  have h : Even (2 * a) := even_two_mul a
  simp [shortcutStep, h]

theorem step_double_add_one (a : ℕ) : shortcutStep (2 * a + 1) = 3 * a + 2 := by
  have h : ¬ Even (2 * a + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one a
  simp only [shortcutStep, h, ↓reduceIte]
  omega

/-- Every residue modulo `2^H` is hit by `3*s+b` for some `s < 2^H`. -/
theorem exists_three_mul_add (H r b : ℕ) (hr : r < 2 ^ H) :
    ∃ s m : ℕ, s < 2 ^ H ∧ 3 * s + b = r + 2 ^ H * m := by
  have hpos : 0 < 2 ^ H := pow_pos (by norm_num) H
  have hcop : Nat.Coprime 3 (2 ^ H) :=
    Nat.Coprime.pow_right H (by norm_num)
  -- `3` is a unit modulo `2^H`
  let u : (ZMod (2 ^ H))ˣ := ZMod.unitOfCoprime 3 hcop
  let s : ℕ := (((r : ZMod (2 ^ H)) - b) * (u⁻¹ : (ZMod (2 ^ H))ˣ)).val
  have hs : s < 2 ^ H := by
    have : NeZero (2 ^ H) := ⟨hpos.ne'⟩
    exact ZMod.val_lt _
  have hcast : ((3 * s + b : ℕ) : ZMod (2 ^ H)) = (r : ZMod (2 ^ H)) := by
    have : NeZero (2 ^ H) := ⟨hpos.ne'⟩
    have hu : ((u : ZMod (2 ^ H))) = 3 := by
      simp [u, ZMod.unitOfCoprime]
    have hsc : ((s : ℕ) : ZMod (2 ^ H)) =
        ((r : ZMod (2 ^ H)) - b) * (u⁻¹ : (ZMod (2 ^ H))ˣ) := by
      simp [s, ZMod.natCast_val, ZMod.cast_id]
    push_cast
    rw [hsc, ← hu]
    have : (u : ZMod (2 ^ H)) * (u⁻¹ : (ZMod (2 ^ H))ˣ) = 1 := Units.mul_inv u
    calc (u : ZMod (2 ^ H)) * (((r : ZMod (2 ^ H)) - b) * (u⁻¹ : (ZMod (2 ^ H))ˣ)) + b
        = ((u : ZMod (2 ^ H)) * (u⁻¹ : (ZMod (2 ^ H))ˣ)) * ((r : ZMod (2 ^ H)) - b) + b := by
          ring
      _ = (r : ZMod (2 ^ H)) := by rw [this]; ring
  have hmod : (3 * s + b) % 2 ^ H = r := by
    have := (ZMod.natCast_eq_natCast_iff' (3 * s + b) r (2 ^ H)).mp hcast
    rw [this, Nat.mod_eq_of_lt hr]
  refine ⟨s, (3 * s + b) / 2 ^ H, hs, ?_⟩
  have := Nat.mod_add_div (3 * s + b) (2 ^ H)
  rw [hmod] at this
  omega

/-- Finite synchronous fusion cylinder for every natural offset. -/
theorem fusion (c : ℕ) :
    ∃ H r : ℕ, r < 2 ^ H ∧ ∀ u : ℕ,
      shortcutStep^[H] (2 ^ H * u + r) = shortcutStep^[H] (2 ^ H * u + r + c) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases Nat.even_or_odd c with ⟨e, he⟩ | ⟨e, he⟩
    · -- even offset `c = e + e`
      rcases Nat.eq_zero_or_pos e with h0 | hpos
      · subst h0
        refine ⟨0, 0, by norm_num, fun u => ?_⟩
        simp [he]
      · obtain ⟨H, r, hr, hf⟩ := ih e (by omega)
        refine ⟨H + 1, 2 * r, by rw [pow_succ]; omega, fun u => ?_⟩
        have h1 : 2 ^ (H + 1) * u + 2 * r = 2 * (2 ^ H * u + r) := by
          rw [pow_succ]; ring
        have h2 : 2 ^ (H + 1) * u + 2 * r + c = 2 * (2 ^ H * u + r + e) := by
          rw [pow_succ, he]; ring
        rw [h2, h1, iterate_succ_apply, iterate_succ_apply, step_double, step_double]
        exact hf u
    · -- odd offset `c = 2e+1`
      rcases Nat.even_or_odd e with ⟨f, hf⟩ | ⟨f, hf⟩
      · -- `c = 4f+1`
        rcases Nat.eq_zero_or_pos f with h0 | hpos
        · -- `c = 1`: the three-step collision `8u+4`, `8u+5`
          subst h0
          have hc : c = 1 := by omega
          subst hc
          refine ⟨3, 4, by norm_num, fun u => ?_⟩
          have a1 : 2 ^ 3 * u + 4 = 2 * (2 * (2 * u + 1)) := by ring
          have a2 : 2 ^ 3 * u + 4 + 1 = 2 * (4 * u + 2) + 1 := by ring
          rw [a2, a1]
          simp only [iterate_succ_apply, iterate_zero_apply]
          rw [step_double, step_double, step_double_add_one, step_double_add_one]
          have a3 : 3 * (4 * u + 2) + 2 = 2 * (2 * (3 * u + 2)) := by ring
          rw [a3, step_double, step_double]
        · -- `c = 4f+1` with `f ≥ 1`; new offset `3f+1`
          obtain ⟨H, r', hr', hfus⟩ := ih (3 * f + 1) (by omega)
          obtain ⟨s, m, hs, hsm⟩ := exists_three_mul_add H r' 1 hr'
          refine ⟨H + 2, 4 * s + 1, by rw [pow_add]; norm_num; omega, fun u => ?_⟩
          have b1 : 2 ^ (H + 2) * u + (4 * s + 1) = 2 * (2 ^ (H + 1) * u + 2 * s) + 1 := by
            rw [pow_succ, pow_succ]; ring
          have b2 : 2 ^ (H + 2) * u + (4 * s + 1) + c
              = 2 * (2 * (2 ^ H * u + s + f) + 1) := by
            rw [pow_succ, pow_succ, he, hf]; ring
          rw [b2, b1]
          rw [show H + 2 = H + 1 + 1 from rfl, iterate_succ_apply, iterate_succ_apply,
            iterate_succ_apply, iterate_succ_apply]
          rw [step_double_add_one, step_double, step_double_add_one]
          have b3 : 3 * (2 ^ (H + 1) * u + 2 * s) + 2 = 2 * (3 * 2 ^ H * u + 3 * s + 1) := by
            rw [pow_succ]; ring
          rw [b3, step_double]
          have b4 : 3 * 2 ^ H * u + 3 * s + 1 = 2 ^ H * (3 * u + m) + r' := by
            calc 3 * 2 ^ H * u + 3 * s + 1 = 3 * 2 ^ H * u + (3 * s + 1) := by ring
              _ = 3 * 2 ^ H * u + (r' + 2 ^ H * m) := by rw [hsm]
              _ = 2 ^ H * (3 * u + m) + r' := by ring
          have b5 : 3 * (2 ^ H * u + s + f) + 2 = 2 ^ H * (3 * u + m) + r' + (3 * f + 1) := by
            have : 3 * (2 ^ H * u + s + f) + 2 = (3 * 2 ^ H * u + 3 * s + 1) + (3 * f + 1) := by
              ring
            rw [this, b4]
          rw [b4, b5]
          exact hfus (3 * u + m)
      · -- `c = 4f+3`; new offset `3f+2`
        obtain ⟨H, r', hr', hfus⟩ := ih (3 * f + 2) (by omega)
        obtain ⟨s, m, hs, hsm⟩ := exists_three_mul_add H r' 2 hr'
        refine ⟨H + 2, 4 * s + 2, by rw [pow_add]; norm_num; omega, fun u => ?_⟩
        have b1 : 2 ^ (H + 2) * u + (4 * s + 2) = 2 * (2 * (2 ^ H * u + s) + 1) := by
          rw [pow_succ, pow_succ]; ring
        have b2 : 2 ^ (H + 2) * u + (4 * s + 2) + c
            = 2 * (2 ^ (H + 1) * u + 2 * s + 2 * f + 2) + 1 := by
          rw [pow_succ, pow_succ, he, hf]; ring
        rw [b2, b1]
        rw [show H + 2 = H + 1 + 1 from rfl, iterate_succ_apply, iterate_succ_apply,
          iterate_succ_apply, iterate_succ_apply]
        rw [step_double, step_double_add_one, step_double_add_one]
        have b3 : 3 * (2 ^ (H + 1) * u + 2 * s + 2 * f + 2) + 2
            = 2 * (3 * 2 ^ H * u + 3 * s + 3 * f + 4) := by
          rw [pow_succ]; ring
        rw [b3, step_double]
        have b4 : 3 * (2 ^ H * u + s) + 2 = 2 ^ H * (3 * u + m) + r' := by
          calc 3 * (2 ^ H * u + s) + 2 = 3 * 2 ^ H * u + (3 * s + 2) := by ring
            _ = 3 * 2 ^ H * u + (r' + 2 ^ H * m) := by rw [hsm]
            _ = 2 ^ H * (3 * u + m) + r' := by ring
        have b5 : 3 * 2 ^ H * u + 3 * s + 3 * f + 4
            = 2 ^ H * (3 * u + m) + r' + (3 * f + 2) := by
          have : 3 * 2 ^ H * u + 3 * s + 3 * f + 4 = (3 * (2 ^ H * u + s) + 2) + (3 * f + 2) := by
            ring
          rw [this, b4]
        rw [b4, b5]
        exact hfus (3 * u + m)

end SyncFusionCylinder

end CollatzConjecture
