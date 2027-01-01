import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Licence centre closed form: isometry core and scaled analogue

Abstract core of note n-2349d468e3. Centres `r_j = F(j) + 3^(l_j-23) * unit`
with `F(j) = α + β * γ^j` in `ℚ` (the 3-adic statement), where
`v₃(β) = -156`, `γ = 2^(-2*3^155)` is a 3-adic unit, and LTE gives
`v₃(γ^d - 1) = 156 + v₃(d)` for `d ≠ 0`. Those inputs are explicit
hypotheses here; the conclusion is the isometry identity
`v₃(F(j) - F(k)) = v₃(j - k)` and injectivity of `F`.

Also the scaled analogue finite check from the note: with `156 ↦ 3`,
`γ = 2^(-18)`, `F(j) = (γ^j - 1)/27`, the discrete-log representatives
mod `3^7` are `s* = 1355 > b = 1117`, verified exactly mod `3^10`
(`γ ≡ 42580`, `γ^1355 ≡ 28`, `γ^1117 ≡ 55 (mod 3^10)`), so in the
analogue the representative comparison goes the violating way.

Scope: the licence definitions, the centre correction term, and the
measure/density step of the (RC) criterion are not formalized; the
actual comparison at precision `L = 2a₀ + 125` is not decided.
-/

namespace CollatzConjecture.LicenceCentreIsometry

/-- The centre closed form `F(j) = α + β * γ^j`. -/
def F (α β γ : ℚ) (j : ℕ) : ℚ := α + β * γ ^ j

theorem F_sub (α β γ : ℚ) {j k : ℕ} (hkj : k ≤ j) :
    F α β γ j - F α β γ k = β * γ ^ k * (γ ^ (j - k) - 1) := by
  have h : γ ^ j = γ ^ k * γ ^ (j - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  unfold F
  rw [h]
  ring

theorem padicValRat_pow_eq_zero {γ : ℚ} (hγ : γ ≠ 0)
    (hγ0 : padicValRat 3 γ = 0) (k : ℕ) :
    padicValRat 3 (γ ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, padicValRat.mul (pow_ne_zero k hγ) hγ, ih, hγ0, add_zero]

/-- Isometry identity: under `v₃(β) = -156`, `γ` a 3-adic unit, and the
LTE input `v₃(γ^d - 1) = 156 + v₃(d)`, one has
`v₃(F(j) - F(k)) = v₃(j - k)` for `k ≤ j`, `j ≠ k`. -/
theorem F_isometry {α β γ : ℚ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hβv : padicValRat 3 β = -156) (hγ0 : padicValRat 3 γ = 0)
    (hLTE : ∀ d : ℕ, d ≠ 0 → γ ^ d ≠ 1 ∧
      padicValRat 3 (γ ^ d - 1) = 156 + padicValRat 3 (d : ℚ))
    {j k : ℕ} (hkj : k ≤ j) (hjk : j ≠ k) :
    padicValRat 3 (F α β γ j - F α β γ k)
      = padicValRat 3 ((j : ℚ) - k) := by
  have hd : j - k ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hkj (Ne.symm hjk))
  obtain ⟨hne, hval⟩ := hLTE (j - k) hd
  rw [F_sub α β γ hkj,
    padicValRat.mul (mul_ne_zero hβ (pow_ne_zero k hγ))
      (sub_ne_zero.mpr hne),
    padicValRat.mul hβ (pow_ne_zero k hγ),
    padicValRat_pow_eq_zero hγ hγ0 k, hβv, hval]
  have hcast : ((j : ℚ) - k) = ((j - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub hkj]
  rw [hcast]
  ring

/-- `F` is injective: equal centres force equal indices, since
`β * γ^k * (γ^(j-k) - 1) ≠ 0` for `j ≠ k`. -/
theorem F_injective {α β γ : ℚ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hLTE : ∀ d : ℕ, d ≠ 0 → γ ^ d ≠ 1) :
    Function.Injective (F α β γ) := by
  intro j k h
  by_contra hjk
  rcases le_total k j with hkj | hkj
  · have hd : j - k ≠ 0 :=
      Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hkj (Ne.symm hjk))
    have hsub : F α β γ j - F α β γ k = 0 := sub_eq_zero.mpr h
    rw [F_sub α β γ hkj] at hsub
    exact mul_ne_zero (mul_ne_zero hβ (pow_ne_zero k hγ))
      (sub_ne_zero.mpr (hLTE (j - k) hd)) hsub
  · have hd : k - j ≠ 0 :=
      Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hkj hjk)
    have hsub : F α β γ k - F α β γ j = 0 := sub_eq_zero.mpr h.symm
    rw [F_sub α β γ hkj] at hsub
    exact mul_ne_zero (mul_ne_zero hβ (pow_ne_zero j hγ))
      (sub_ne_zero.mpr (hLTE (k - j) hd)) hsub

set_option maxRecDepth 16384 in
/-- Scaled analogue, exact finite check: `γ = 2^(-18) ≡ 42580 (mod 3^10)`,
`γ^1355 ≡ 28 = 1 + 27`, `γ^1117 ≡ 55 = 1 + 54 (mod 3^10)`, i.e.
`F(1355) ≡ 1`, `F(1117) ≡ 2 (mod 3^7)` for `F(j) = (γ^j - 1)/27`, and
`s* = 1355 > b = 1117`: the representative comparison can go the
violating way, so (RC) is not a formal consequence of the centre form. -/
theorem analogue_representatives :
    42580 ^ 1355 % 59049 = 28 ∧ 42580 ^ 1117 % 59049 = 55 ∧
      1117 < 1355 := by
  decide

end CollatzConjecture.LicenceCentreIsometry
