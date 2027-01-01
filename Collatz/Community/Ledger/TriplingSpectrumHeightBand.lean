import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The height interval in n-9fd023db9e at the original comparison price; shell and exact order are explicit. -/
namespace CollatzConjecture.TriplingSpectrumAudit

/-- A paid one-block upper inverse word at a physical parent, in the original wallet. -/
def Funded (B a H : ℕ) : Prop :=
  ∃ u y : ℕ, 0 < u ∧ 0 < y ∧ 3 ^ H * u = 2 ^ a * (6 * B - 1) + 1 ∧
    y + 1 = 2 ^ H * u ∧ 196609 * y ≤ B

/-- All heights of a fixed exponent are decided by divisibility and the leading
coefficient once the physical shell exceeds the additive endpoint error. -/
theorem funded_iff {B a H : ℕ} (shell : 196609 * (3^H + 2^(a+H)) < B) :
    Funded B a H ↔ 3^H ∣ 2^a * (6*B-1) + 1 ∧ 6*196609*2^(a+H) ≤ 3^H := by
  have prec : 0 < 3^H := by positivity
  have hB : 0 < B := by omega
  have hZ : 0 < 6*B-1 := by omega
  have h6 : 6*B-1+1 = 6*B := by omega
  have hpow : 2^H ≤ 2^(a+H) := Nat.pow_le_pow_right (by decide) (by omega)
  have identity {u y : ℕ} (hu : 3^H*u = 2^a*(6*B-1)+1) (hy : y+1 = 2^H*u) :
      3^H*(y+1) + 2^(a+H) = 6*2^(a+H)*B + 2^H := by
    calc
      _ = 2^H * (3^H*u + 2^a) := by rw [hy, pow_add]; ring
      _ = _ := by rw [hu, pow_add]; nlinarith only [congrArg (fun w : ℕ => 2^H*2^a*w) h6]
  have budget {u y : ℕ} (hu : 3^H*u = 2^a*(6*B-1)+1) (hy : y+1 = 2^H*u) :
      196609*y ≤ B ↔ 6*196609*2^(a+H) ≤ 3^H := by
    have eqn := congrArg (fun n : ℕ => 196609*n) (identity hu hy)
    constructor
    · intro pay
      by_contra! gap
      have sep := Nat.mul_le_mul_right B (show 3^H+1 ≤ 6*196609*2^(a+H) by omega)
      nlinarith only [sep, Nat.mul_le_mul_left (3^H) pay, eqn, shell, Nat.zero_le (2^H)]
    · intro coeff
      by_contra! unpaid
      nlinarith only [Nat.mul_lt_mul_of_pos_left unpaid prec, Nat.mul_le_mul_right B coeff,
        eqn, hpow, prec]
  constructor
  · rintro ⟨u, y, _, _, hu, hy, pay⟩
    exact ⟨⟨u, hu.symm⟩, (budget hu hy).mp pay⟩
  · rintro ⟨⟨u, hu⟩, coeff⟩
    have up : 0 < u := by
      by_contra! zero
      simp [show u=0 by omega] at hu
    have big : 1 < 2^H*u := by
      by_cases zero : H = 0
      · subst H
        simp only [pow_zero,one_mul] at hu ⊢
        have positive := Nat.mul_pos (by positivity : 0 < 2^a) hZ
        omega
      · have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ H by omega)
        have keep := Nat.mul_le_mul_left (2^H) (show 1 ≤ u by omega)
        simp only [pow_one, Nat.mul_one] at two keep
        omega
    have eqy : 2^H*u-1+1 = 2^H*u := by omega
    exact ⟨u, 2^H*u-1, up, by omega, hu.symm, eqy, (budget hu.symm eqy).mpr coeff⟩

#print axioms funded_iff

/-- If h is the exact ternary order, this describes every funded height at
this exponent, including all heights above h. -/
theorem funded_band {B a h : ℕ} (shell : 196609 * (3^h + 2^(a+h)) < B)
    (attains : 3^h ∣ 2^a*(6*B-1)+1) (exactHeight : ¬ 3^(h+1) ∣ 2^a*(6*B-1)+1)
    (H : ℕ) : Funded B a H ↔ H ≤ h ∧ 6*196609*2^(a+H) ≤ 3^H := by
  by_cases within : H ≤ h
  · have ternary := Nat.pow_le_pow_right (by decide : 0 < 3) within
    have dyadic := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left within a)
    have subShell := lt_of_le_of_lt (Nat.mul_le_mul_left 196609 (Nat.add_le_add ternary dyadic)) shell
    have valid := (Nat.pow_dvd_pow 3 within).trans attains
    simp only [funded_iff subShell, valid, within, true_and]
  · refine ⟨?_, fun h => False.elim (within h.1)⟩
    rintro ⟨u, y, _, _, hu, _, _⟩
    have divides : 3^H ∣ 2^a*(6*B-1)+1 := ⟨u, hu.symm⟩
    exact False.elim (exactHeight ((Nat.pow_dvd_pow 3 (show h+1 ≤ H by omega)).trans divides))

#print axioms funded_band

noncomputable def minHeight (a : ℕ) : ℕ :=
  ⌈Real.logb (3/2) (6*196609) + a * Real.logb (3/2) 2⌉₊

theorem minHeight_le_iff (a H : ℕ) :
    minHeight a ≤ H ↔ 6*196609*2^(a+H) ≤ 3^H := by
  have logs : Real.logb (3/2) (6*196609 * 2^a) =
      Real.logb (3/2) (6*196609) + a * Real.logb (3/2) 2 := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
  rw [minHeight, Nat.ceil_le, ← logs,
    Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast,
    div_pow, le_div_iff₀ (by positivity), pow_add, ← Nat.mul_assoc]
  norm_cast

theorem exact_height_interval {B a h : ℕ} (shell : 196609 * (3^h + 2^(a+h)) < B)
    (attains : 3^h ∣ 2^a*(6*B-1)+1) (exactHeight : ¬ 3^(h+1) ∣ 2^a*(6*B-1)+1)
    (H : ℕ) : Funded B a H ↔ minHeight a ≤ H ∧ H ≤ h := by
  rw [funded_band shell attains exactHeight, minHeight_le_iff, and_comm]

#print axioms exact_height_interval

end CollatzConjecture.TriplingSpectrumAudit
