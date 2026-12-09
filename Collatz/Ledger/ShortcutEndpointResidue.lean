import Collatz.Ledger.OddMergerObstruction
import Collatz.Reduction

/-! # The least positive terminal representative of a shortcut word -/

namespace CollatzConjecture

open Function

private theorem shortcutIterate_pow_two_eq_one (M : ℕ) : shortcutStep^[M] (2 ^ M) = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have htwo : (2 : ℕ) ^ (M + 1) = 2 * 2 ^ M := pow_succ' _ _
    have he : Even ((2 : ℕ) ^ (M + 1)) := ⟨2 ^ M, by rw [htwo]; omega⟩
    have hstep : shortcutStep (2 ^ (M + 1)) = 2 ^ M := by
      rw [shortcutStep, ite_eq_left he, htwo]
      omega
    rw [iterate_succ_apply, hstep, ih]

/-- The positive endpoint of a start in the first dyadic block lies in
the first positive block of its ternary slope. -/
theorem shortcut_endpoint_pos_le_three_pow {M n : ℕ} (hn : 0 < n) (hbound : n ≤ 2 ^ M) :
    0 < shortcutStep^[M] n ∧ shortcutStep^[M] n ≤ 3 ^ shortcutOddCount M n := by
  have hy : 0 < shortcutStep^[M] n := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate M n
    rw [← hi]
    exact iterate_collatzStep_pos hn i
  refine ⟨hy, ?_⟩
  by_cases hlt : n < 2 ^ M
  · have h := (shortcutIterate_lt_slope_mul_iff M n 1).mpr (by simpa only [mul_one] using hlt)
    simpa only [mul_one, shortcutSlope_eq_three_pow] using h.le
  · have he : n = 2 ^ M := by omega
    rw [he, shortcutIterate_pow_two_eq_one]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- Every actual shortcut prefix admits a natural cleared affine
correction. Its linear term is the full odd-input slope. -/
theorem exists_shortcut_endpoint_affine_correction (M n : ℕ) :
    ∃ C : ℕ, 2 ^ M * shortcutStep^[M] n = 3 ^ shortcutOddCount M n * n + C := by
  have hle := shortcutSlope_mul_le_shortcutIterate M n
  rw [shortcutSlope_eq_three_pow] at hle
  exact ⟨2 ^ M * shortcutStep^[M] n - 3 ^ shortcutOddCount M n * n,
    (Nat.add_sub_of_le hle).symm⟩

/-- A cleared affine correction determines the exact terminal residue
because the dyadic multiplier is a unit modulo the ternary slope. -/
theorem shortcut_endpoint_modEq_iff_of_affine {M n C z : ℕ}
    (hC : 2 ^ M * shortcutStep^[M] n = 3 ^ shortcutOddCount M n * n + C) :
    Nat.ModEq (3 ^ shortcutOddCount M n) (2 ^ M * z) C ↔
      Nat.ModEq (3 ^ shortcutOddCount M n) z (shortcutStep^[M] n) := by
  let D : ℕ := 3 ^ shortcutOddCount M n
  have hzero : Nat.ModEq D (D * n) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D n)
  have htarget : Nat.ModEq D (2 ^ M * shortcutStep^[M] n) C := by
    rw [hC]
    simpa only [zero_add] using hzero.add (Nat.ModEq.refl C)
  have hcop : Nat.Coprime D (2 ^ M) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right M
  constructor
  · intro hz
    exact (hz.trans htarget.symm).cancel_left_of_coprime hcop
  · intro hz
    exact (hz.mul_left (2 ^ M)).trans htarget

/-- In the first positive dyadic block, the actual endpoint is the least
positive integer satisfying its cleared affine endpoint congruence. -/
theorem shortcut_endpoint_least_positive_of_affine {M n C : ℕ}
    (hn : 0 < n) (hbound : n ≤ 2 ^ M)
    (hC : 2 ^ M * shortcutStep^[M] n = 3 ^ shortcutOddCount M n * n + C) :
    let y := shortcutStep^[M] n
    let D := 3 ^ shortcutOddCount M n
    0 < y ∧ y ≤ D ∧ Nat.ModEq D (2 ^ M * y) C ∧
      ∀ z : ℕ, 0 < z → Nat.ModEq D (2 ^ M * z) C → y ≤ z := by
  obtain ⟨hy, hyD⟩ := shortcut_endpoint_pos_le_three_pow hn hbound
  refine ⟨hy, hyD, (shortcut_endpoint_modEq_iff_of_affine hC).mpr Nat.ModEq.rfl, ?_⟩
  intro z hz hmod
  have he := (shortcut_endpoint_modEq_iff_of_affine hC).mp hmod
  let y := shortcutStep^[M] n
  let D := 3 ^ shortcutOddCount M n
  change Nat.ModEq D z y at he
  change y ≤ z
  by_contra! hlt
  have hzD : z < D := hlt.trans_le hyD
  change z % D = y % D at he
  rw [Nat.mod_eq_of_lt hzD] at he
  rcases eq_or_lt_of_le (show y ≤ D from hyD) with hEq | hlt'
  · rw [hEq, Nat.mod_self] at he
    omega
  · rw [Nat.mod_eq_of_lt hlt'] at he
    omega

/-- The least positive endpoint can also be written as a one-based
representative in the usual remainder operation. -/
theorem shortcut_endpoint_one_based_mod_eq_self {M n : ℕ} (hn : 0 < n) (hbound : n ≤ 2 ^ M) :
    (shortcutStep^[M] n - 1) % (3 ^ shortcutOddCount M n) + 1 = shortcutStep^[M] n := by
  obtain ⟨hy, hyD⟩ := shortcut_endpoint_pos_le_three_pow hn hbound
  rw [Nat.mod_eq_of_lt (show shortcutStep^[M] n - 1 < 3 ^ shortcutOddCount M n by omega)]
  omega

end CollatzConjecture
