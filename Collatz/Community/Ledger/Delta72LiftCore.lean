import Mathlib

/- Delta72 lift bridge: abstract CRT-lift core.
Staged slice of lean-c17261cd2e3b. The native receiver / Paid disjunct,
prescribed-rep definitions, E(H) drift formula and tau(O(v))=O(v) are
NOT established here; they remain explicit interface hypotheses for the
next stage. This file proves only: the finite z classification, that
v = v0 + 6^H * m preserves the CRT class mod 6^H (hence mod 2^H and
mod 3^H), the m < 2^t range bound, and the price bound
log2 B <= H * log2 6 + t + log2 C from an explicit B <= C * 6^H * 2^t
hypothesis. Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.Delta72LiftCore

/-- The seven Delta72 starting residues. -/
def zSet : Finset ℕ := {68, 112, 182, 196, 272, 368, 496}

theorem zSet_card : zSet.card = 7 := by decide

theorem z_even {z : ℕ} (hz : z ∈ zSet) : Even z := by
  fin_cases hz <;> decide

theorem z_bounds {z : ℕ} (hz : z ∈ zSet) : 68 ≤ z ∧ z ≤ 496 := by
  fin_cases hz <;> constructor <;> decide

theorem z_mod_four {z : ℕ} (hz : z ∈ zSet) :
    z % 4 = 0 ∨ z % 4 = 2 := by
  fin_cases hz <;> decide

/-- The lift preserves the CRT class modulo `6^H`. -/
theorem lift_modEq (v0 H m : ℕ) :
    v0 + 6 ^ H * m ≡ v0 [MOD 6 ^ H] := by
  rw [Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Hence it preserves the class modulo `2^H`. -/
theorem lift_modEq_two (v0 H m : ℕ) :
    v0 + 6 ^ H * m ≡ v0 [MOD 2 ^ H] := by
  have he : v0 + 6 ^ H * m = v0 + 2 ^ H * (3 ^ H * m) := by
    have h6 : (6 : ℕ) ^ H = 2 ^ H * 3 ^ H := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow]
    rw [h6]; ring
  rw [he, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Hence it preserves the class modulo `3^H`. -/
theorem lift_modEq_three (v0 H m : ℕ) :
    v0 + 6 ^ H * m ≡ v0 [MOD 3 ^ H] := by
  have he : v0 + 6 ^ H * m = v0 + 3 ^ H * (2 ^ H * m) := by
    have h6 : (6 : ℕ) ^ H = 3 ^ H * 2 ^ H := by
      rw [show (6 : ℕ) = 3 * 2 from rfl, mul_pow]
    rw [h6]; ring
  rw [he, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Range bound for the lifted representative. -/
theorem lift_lt (v0 H m t : ℕ) (hm : m < 2 ^ t) :
    v0 + 6 ^ H * m < v0 + 6 ^ H * 2 ^ t := by
  have h6 : 0 < 6 ^ H := pow_pos (by norm_num) H
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hm h6) v0

/-- Existence form: some `m < 2^t` lifts `v0` inside its CRT class,
with the stated range bound. (Take `m = 0`; a nontrivial receiver
choice of `m` is the unproved native-receiver interface.) -/
theorem exists_lift (v0 H t : ℕ) :
    ∃ m < 2 ^ t, v0 + 6 ^ H * m ≡ v0 [MOD 6 ^ H] ∧
      v0 + 6 ^ H * m < v0 + 6 ^ H * 2 ^ t := by
  refine ⟨0, pow_pos (by norm_num) t, lift_modEq v0 H 0, ?_⟩
  exact lift_lt v0 H 0 t (pow_pos (by norm_num) t)

/-- Price bound: `B ≤ C * 6^H * 2^t` with `C ≥ 1` gives
`log2 B ≤ H * log2 6 + t + log2 C`, i.e. the `H log2 6 + t + O(1)`
shape with the constant made explicit. -/
theorem price_log_bound {B C : ℝ} {H t : ℕ}
    (hB : 0 < B) (hC : 1 ≤ C) (h : B ≤ C * 6 ^ H * 2 ^ t) :
    Real.log B / Real.log 2 ≤
      H * (Real.log 6 / Real.log 2) + t + Real.log C / Real.log 2 := by
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0:ℝ) < C * 6 ^ H * 2 ^ t := by positivity
  have hlog : Real.log B ≤ Real.log (C * 6 ^ H * 2 ^ t) :=
    Real.log_le_log hB h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by linarith) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  rw [div_le_iff₀ h2]
  have he : (H * (Real.log 6 / Real.log 2) + t +
      Real.log C / Real.log 2) * Real.log 2 =
      H * Real.log 6 + t * Real.log 2 + Real.log C := by
    field_simp
  rw [he]
  linarith

/-- Post-lock interface, stated exactly: IF a native receiver supplies
`t` even steps with `T^(H+t) Y v ≤ B v` and the price hypothesis, THEN
the lifted `v` in the same CRT class satisfies both. The receiver
itself is not constructed here. -/
theorem lift_receiver_interface {Y B : ℕ → ℕ} {v0 H t : ℕ}
    (m : ℕ) (hm : m < 2 ^ t)
    (hrecv : Y (v0 + 6 ^ H * m) ≤ B (v0 + 6 ^ H * m)) :
    v0 + 6 ^ H * m ≡ v0 [MOD 6 ^ H] ∧
    v0 + 6 ^ H * m < v0 + 6 ^ H * 2 ^ t ∧
    Y (v0 + 6 ^ H * m) ≤ B (v0 + 6 ^ H * m) :=
  ⟨lift_modEq v0 H m, lift_lt v0 H m t hm, hrecv⟩

end CollatzConjecture.Delta72LiftCore
