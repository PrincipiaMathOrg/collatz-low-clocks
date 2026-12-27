import Mathlib
import Collatz.Community.Ledger.ShieldIntercept

/- Shield affine identifiability companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage), where donor and buyer
   affine classes merging at two distinct class parameters must
   be identified as the same affine class.  Abstract rational
   algebra only: word realization, tree enumeration and any
   absorption probability are NOT formalized here. -/

namespace Collatz.Community.Ledger.ShieldAffineIdentifiability

open Collatz.Community.Ledger.ShieldIntercept

/-- Equal intercepts and coefficients give equal affine states. -/
theorem affine_eq_of_eq {f g c d : ℚ} (hf : f = g) (hc : c = d)
    (a : ℕ) : affine f c a = affine g d a := by
  rw [hf, hc]

/-- Two affine states agreeing at two distinct parameters have
equal coefficients. -/
theorem coeff_eq_of_affine_eq_two {f g c d : ℚ} {a b : ℕ}
    (hab : a ≠ b)
    (h1 : affine f c a = affine g d a)
    (h2 : affine f c b = affine g d b) : c = d := by
  unfold affine at h1 h2
  have hsub : c * a - d * a = c * b - d * b := by linarith
  have hfact : (c - d) * ((a : ℚ) - b) = 0 := by
    have hrw : (c - d) * ((a : ℚ) - b)
        = (c * a - d * a) - (c * b - d * b) := by ring
    rw [hrw, hsub, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · linarith
  · exfalso
    apply hab
    have hcast : (a : ℚ) = b := by linarith
    exact_mod_cast hcast

/-- Two affine states agreeing at two distinct parameters have
equal intercepts. -/
theorem intercept_eq_of_affine_eq_two {f g c d : ℚ} {a b : ℕ}
    (hab : a ≠ b)
    (h1 : affine f c a = affine g d a)
    (h2 : affine f c b = affine g d b) : f = g := by
  have hc : c = d := coeff_eq_of_affine_eq_two hab h1 h2
  unfold affine at h1
  rw [hc] at h1
  linarith

/-- Identifiability: agreement at two distinct parameters is
equivalent to equality of intercept and coefficient. -/
theorem affine_identified {f g c d : ℚ} {a b : ℕ} (hab : a ≠ b) :
    (affine f c a = affine g d a ∧ affine f c b = affine g d b)
      ↔ f = g ∧ c = d := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨intercept_eq_of_affine_eq_two hab h1 h2,
      coeff_eq_of_affine_eq_two hab h1 h2⟩
  · rintro ⟨hf, hc⟩
    exact ⟨affine_eq_of_eq hf hc a, affine_eq_of_eq hf hc b⟩

/-- Agreement at two distinct parameters propagates to every
parameter: merged affine classes are identical classes. -/
theorem affine_eq_all_of_two {f g c d : ℚ} {a b : ℕ} (hab : a ≠ b)
    (h1 : affine f c a = affine g d a)
    (h2 : affine f c b = affine g d b) (x : ℕ) :
    affine f c x = affine g d x :=
  affine_eq_of_eq (intercept_eq_of_affine_eq_two hab h1 h2)
    (coeff_eq_of_affine_eq_two hab h1 h2) x

/-- A positive coefficient makes the affine state strictly
increasing in the class parameter. -/
theorem affine_lt_of_lt {f c : ℚ} {a b : ℕ} (hc : 0 < c)
    (hab : a < b) : affine f c a < affine f c b := by
  unfold affine
  have hcast : (a : ℚ) < b := by exact_mod_cast hab
  have hmul : c * a < c * b := mul_lt_mul_of_pos_left hcast hc
  linarith

/-- The donor/buyer slope `9 * ok * 3^op / 2^L` is positive
when the odd part is positive. -/
theorem slope_pos {ok op L : ℕ} (hok : 0 < ok) :
    0 < (9 : ℚ) * ok * 3 ^ op / 2 ^ L := by
  have hok' : (0 : ℚ) < ok := by exact_mod_cast hok
  positivity

/-- Donor and buyer intercepts agree iff the cross-multiplied
numerators agree. -/
theorem intercept_eq_iff_cross {op p oq q B0 : ℕ} {c c' : ℚ} :
    donorIntercept op p c = buyerIntercept oq q B0 c'
      ↔ (2 : ℚ) ^ q * (3 ^ op * 424 + c)
        = 2 ^ p * (3 ^ oq * B0 + c') := by
  unfold donorIntercept buyerIntercept
  rw [div_eq_div_iff (pow_ne_zero p (by norm_num : (2 : ℚ) ≠ 0))
    (pow_ne_zero q (by norm_num : (2 : ℚ) ≠ 0))]
  constructor <;> intro h <;> linear_combination h

end Collatz.Community.Ledger.ShieldAffineIdentifiability
