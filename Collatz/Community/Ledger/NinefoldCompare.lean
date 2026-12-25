import Mathlib
import Collatz.Community.Ledger.NinefoldIdentity

/-!
# Slope comparison of a low cycle and a high cycle

Rossi, part 34 §4 (n-bbcd8f9aa0): if every odd state of `A` is `≤ 9m` and every odd state of `B`
is `≥ m`, then `B` has no reversed crossing against `A`, hence `S_B/K_B ≤ S_A/K_A`.
-/

namespace CollatzConjecture.NinefoldCompare

open Finset NinefoldSlope NinefoldOrder

theorem no_reversal {A : Finset ℕ} {m : ℕ} {f : ℕ → ℕ}
    (hAo : ∀ x ∈ A, x % 2 = 1) (hA9 : ∀ x ∈ A, x ≤ 9 * m)
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, ∃ k, 3 * x + 1 = 2 ^ k * f x)
    {x y : ℕ} (hx : x ∈ A) (hyo : y % 2 = 1) (hym : m ≤ y) {p q : ℕ}
    (h : 2 ^ p * y ≤ 2 ^ q * x) : 2 ^ p * (3 * y + 1) ≤ 2 ^ q * (3 * x + 1) := by
  have hxo := hAo x hx
  have hx9 := hA9 x hx
  rcases le_or_gt p q with hpq | hpq
  · have : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hpq
    nlinarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hpq
  have key : 2 ^ (r + 1) * y ≤ x := by
    have : 2 ^ q * (2 ^ (r + 1) * y) ≤ 2 ^ q * x := by
      rw [show q + r + 1 = q + (r + 1) by ring, pow_add] at h; linarith [h]
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  suffices hs : 2 ^ (r + 1) * (3 * y + 1) ≤ 3 * x + 1 by
    rw [show q + r + 1 = q + (r + 1) by ring, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  obtain ⟨h0, hh⟩ := Nat.exists_eq_add_of_le key
  set P := 2 ^ (r + 1) with hP
  have hPeven : P % 2 = 0 := by rw [hP, pow_succ]; simp
  have hheven : h0 % 2 = 1 := by
    have h2 : (P * y) % 2 = 0 := by rw [Nat.mul_mod, hPeven]; simp
    omega
  rcases Nat.lt_or_ge r 3 with hr | hr
  · interval_cases r
    · have h2 : P = 2 := by rw [hP]; norm_num
      rw [h2] at hh ⊢; omega
    · have h2 : P = 4 := by rw [hP]; norm_num
      rw [h2] at hh ⊢; omega
    · have h2 : P = 8 := by rw [hP]; norm_num
      rw [h2] at hh ⊢
      by_contra hcon
      have hx' : x = 8 * y + 1 := by omega
      obtain ⟨k1, hk1⟩ := he x hx
      have hfxo := hAo _ (hA x hx)
      have h1 : f x = 6 * y + 1 := by
        apply odd_part_unique hfxo (by omega) (a := k1) (b := 2)
        rw [← hk1, hx']; ring
      obtain ⟨k2, hk2⟩ := he (f x) (hA x hx)
      have hffxo := hAo _ (hA _ (hA x hx))
      have h3 : f (f x) = 9 * y + 2 := by
        apply odd_part_unique hffxo (by omega) (a := k2) (b := 1)
        rw [← hk2, h1]; ring
      have := hA9 _ (hA _ (hA x hx))
      omega
  · exfalso
    have h16 : 16 ≤ P := by
      rw [hP]
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 16 * y ≤ P * y := Nat.mul_le_mul_right _ h16
    omega

/-- **Low cycle against high cycle.** -/
theorem slope_le_of_low_high {A B : Finset ℕ} {m : ℕ} {f e : ℕ → ℕ}
    (hAo : ∀ x ∈ A, x % 2 = 1) (hA9 : ∀ x ∈ A, x ≤ 9 * m)
    (hBo : ∀ y ∈ B, y % 2 = 1) (hBm : ∀ y ∈ B, m ≤ y)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (injA : Set.InjOn f A) (injB : Set.InjOn f B) :
    (∑ y ∈ B, e y) * A.card ≤ (∑ x ∈ A, e x) * B.card := by
  refine NinefoldIdentity.slope_le hA hB he injA injB (fun x hx y hy => ?_)
  have hx0 : 0 < x := by have := hAo x hx; omega
  have hy0 : 0 < y := by have := hBo y hy; omega
  show Int.log 2 ((x : ℚ) / (y : ℚ)) ≤ Int.log 2 (((3 * x + 1 : ℕ) : ℚ) / ((3 * y + 1 : ℕ) : ℚ))
  have hpos3 : (0 : ℚ) < ((3 * x + 1 : ℕ) : ℚ) / ((3 * y + 1 : ℕ) : ℚ) := by positivity
  rw [← Int.zpow_le_iff_le_log (by norm_num) hpos3]
  have hj := Int.zpow_log_le_self (R := ℚ) (b := 2) (by norm_num)
    (show 0 < (x : ℚ) / y by positivity)
  generalize Int.log 2 ((x : ℚ) / y) = j at hj ⊢
  rw [show j = ((j.toNat : ℕ) : ℤ) - (((-j).toNat : ℕ) : ℤ) by omega] at hj ⊢
  simp only [Nat.cast_ofNat] at hj ⊢
  rw [two_zpow_le_iff hy0] at hj
  rw [two_zpow_le_iff (by omega)]
  exact no_reversal hAo hA9 hA (fun z hz => ⟨e z, he z (mem_union_left _ hz)⟩) hx
    (hBo y hy) (hBm y hy) hj

end CollatzConjecture.NinefoldCompare
