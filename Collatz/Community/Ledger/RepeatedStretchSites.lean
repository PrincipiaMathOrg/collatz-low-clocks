import Mathlib
import Collatz.Community.Ledger.SignedPrefixGate
import Collatz.Community.Ledger.TenHalvingMerger

/-!
# Repeated stretches: defect identity, divisibility and site bounds

Task lean-3f32567674fc. Opus 5.5 via Claude Code, for the Cycle arithmetic route.

Core of @kolpakovalexander's 'any number of stretches' deduction (thread 'Prove: cycle words
of length ≥ 5', 5 Dec 16:05), checked in critique n-9afe9c27e8. For a template with
`P = 3^r`, `Q = 2^B` and carry `C`, consecutive copy entrances satisfy `Q x_{i+1} = P x_i + C`;
the defect is `Δ(x) = (Q − P) x − C`.

* `defect_iterate`: `Q^m Δ(x_m) = P^m Δ(x_0)`.
* `dvd_defect`: for `P = 3^r`, `Q = 2^B`: `Q^m ∣ Δ(x_0)` and `P^m ∣ Δ(x_m)`.
* `expanding_entrance`: `P > Q`, `Δ(x_0) ≠ 0`, `0 ≤ C ≤ L`, `P − Q ≤ L` ⇒ `Q^m ≤ L (x_0 + 1)`.
* `contracting_exit`: `P < Q`, `Δ(x_m) ≠ 0`, `0 ≤ C < P^m` ⇒ `P^m + C ≤ (Q − P) x_m`.
* `prefix_loss`, `suffix_gain`: along the actual shortcut orbit,
  `z + 1 ≤ 2^(#even) (T^j z + 1)` and `2^(#odd) (T^j z + 1) ≤ 3^(#odd) (z + 1)`.
-/

namespace CollatzConjecture.RepeatedStretchSites

open Function CollatzConjecture.SignedPrefixGate

theorem defect_iterate (P Q C : ℤ) (x : ℕ → ℤ) :
    ∀ m : ℕ, (∀ i < m, Q * x (i + 1) = P * x i + C) →
      Q ^ m * ((Q - P) * x m - C) = P ^ m * ((Q - P) * x 0 - C)
  | 0, _ => by simp
  | m + 1, hx => by
    have h1 := hx m (by omega)
    have ih := defect_iterate P Q C x m (fun i hi => hx i (by omega))
    have step : Q * ((Q - P) * x (m + 1) - C) = P * ((Q - P) * x m - C) := by
      have e : Q * ((Q - P) * x (m + 1) - C) = (Q - P) * (Q * x (m + 1)) - Q * C := by ring
      rw [e, h1]; ring
    calc Q ^ (m + 1) * ((Q - P) * x (m + 1) - C)
        = Q ^ m * (Q * ((Q - P) * x (m + 1) - C)) := by ring
      _ = Q ^ m * (P * ((Q - P) * x m - C)) := by rw [step]
      _ = P * (Q ^ m * ((Q - P) * x m - C)) := by ring
      _ = P * (P ^ m * ((Q - P) * x 0 - C)) := by rw [ih]
      _ = P ^ (m + 1) * ((Q - P) * x 0 - C) := by ring

theorem dvd_defect (r B m : ℕ) (C : ℤ) (x : ℕ → ℤ)
    (hx : ∀ i < m, (2 : ℤ) ^ B * x (i + 1) = 3 ^ r * x i + C) :
    ((2 : ℤ) ^ B) ^ m ∣ ((2 : ℤ) ^ B - 3 ^ r) * x 0 - C ∧
      ((3 : ℤ) ^ r) ^ m ∣ ((2 : ℤ) ^ B - 3 ^ r) * x m - C := by
  have hid := defect_iterate (3 ^ r) (2 ^ B) C x m hx
  have h23 : IsCoprime (2 : ℤ) 3 := by
    rw [Int.isCoprime_iff_gcd_eq_one]; first | rfl | decide | norm_num
  have hc : IsCoprime (((2 : ℤ) ^ B) ^ m) (((3 : ℤ) ^ r) ^ m) :=
    IsCoprime.pow (IsCoprime.pow h23)
  refine ⟨?_, ?_⟩
  · have h : ((2 : ℤ) ^ B) ^ m ∣ ((3 : ℤ) ^ r) ^ m * (((2 : ℤ) ^ B - 3 ^ r) * x 0 - C) :=
      ⟨_, hid.symm⟩
    have h' := h; rw [mul_comm] at h'
    first
      | exact hc.dvd_of_dvd_mul_left h | exact hc.dvd_of_dvd_mul_right h
      | exact hc.dvd_of_dvd_mul_left h' | exact hc.dvd_of_dvd_mul_right h'
  · have h : ((3 : ℤ) ^ r) ^ m ∣ ((2 : ℤ) ^ B) ^ m * (((2 : ℤ) ^ B - 3 ^ r) * x m - C) :=
      ⟨_, hid⟩
    have h' := h; rw [mul_comm] at h'
    first
      | exact hc.symm.dvd_of_dvd_mul_left h | exact hc.symm.dvd_of_dvd_mul_right h
      | exact hc.symm.dvd_of_dvd_mul_left h' | exact hc.symm.dvd_of_dvd_mul_right h'

theorem expanding_entrance (P Q L C x₀ M : ℤ) (hPQ : Q < P) (hx : 0 ≤ x₀)
    (hC0 : 0 ≤ C) (hCL : C ≤ L) (hPL : P - Q ≤ L)
    (hdvd : M ∣ (Q - P) * x₀ - C) (hM : 0 < M) (hne : (Q - P) * x₀ - C ≠ 0) :
    M ≤ L * (x₀ + 1) := by
  have hneg : (Q - P) * x₀ - C < 0 := by
    have : (Q - P) * x₀ ≤ 0 := by nlinarith
    rcases lt_or_eq_of_le (show (Q - P) * x₀ - C ≤ 0 by linarith) with h | h
    · exact h
    · exact absurd h hne
  have hd : M ∣ -((Q - P) * x₀ - C) := (dvd_neg).mpr hdvd
  have hle : M ≤ -((Q - P) * x₀ - C) := Int.le_of_dvd (by linarith) hd
  have h1 : (P - Q) * x₀ ≤ L * x₀ := mul_le_mul_of_nonneg_right hPL hx
  nlinarith

theorem contracting_exit (P Q C y M : ℤ) (hPQ : P < Q) (hy : 0 ≤ y)
    (hC0 : 0 ≤ C) (hCM : C < M) (hM : 0 < M)
    (hdvd : M ∣ (Q - P) * y - C) (hne : (Q - P) * y - C ≠ 0) :
    M + C ≤ (Q - P) * y := by
  obtain ⟨t, ht⟩ := hdvd
  have hlow : -M < M * t := by
    have : 0 ≤ (Q - P) * y := mul_nonneg (by linarith) hy
    rw [← ht]; linarith
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hne (by rw [ht]; ring)
  have ht1 : 1 ≤ t := by
    by_contra h
    push_neg at h
    have : t ≤ -1 := by omega
    nlinarith
  have : M ≤ M * t := by nlinarith
  linarith [ht]

theorem prefix_loss : ∀ (j z : ℕ),
    z + 1 ≤ 2 ^ (j - oddCount j z) * (shortcutStep^[j] z + 1)
  | 0, z => by simp [oddCount]
  | j + 1, z => by
    have ih := prefix_loss j (shortcutStep z)
    have hc := oddCount_le j (shortcutStep z)
    rw [iterate_succ_apply]
    by_cases he : Even z
    · have hoc : oddCount (j + 1) z = oddCount j (shortcutStep z) := by
        rw [oddCount, if_pos he]; omega
      have hs : z + 1 ≤ 2 * (shortcutStep z + 1) := by
        rw [TenHalvingMerger.step_of_even (Nat.even_iff.mp he)]; omega
      rw [hoc, show j + 1 - oddCount j (shortcutStep z) =
        (j - oddCount j (shortcutStep z)) + 1 by omega, pow_succ]
      calc z + 1 ≤ 2 * (shortcutStep z + 1) := hs
        _ ≤ 2 * (2 ^ (j - oddCount j (shortcutStep z)) *
              (shortcutStep^[j] (shortcutStep z) + 1)) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j - oddCount j (shortcutStep z)) * 2 *
              (shortcutStep^[j] (shortcutStep z) + 1) := by ring
    · have hoc : oddCount (j + 1) z = oddCount j (shortcutStep z) + 1 := by
        rw [oddCount, if_neg he]; omega
      have hodd : z % 2 = 1 := by
        rcases Nat.even_or_odd z with h | h
        · exact absurd h he
        · exact Nat.odd_iff.mp h
      have hs : z + 1 ≤ shortcutStep z + 1 := by
        rw [TenHalvingMerger.step_of_odd hodd]; omega
      rw [hoc, show j + 1 - (oddCount j (shortcutStep z) + 1) =
        j - oddCount j (shortcutStep z) by omega]
      exact le_trans hs ih

theorem suffix_gain : ∀ (j z : ℕ),
    2 ^ oddCount j z * (shortcutStep^[j] z + 1) ≤ 3 ^ oddCount j z * (z + 1)
  | 0, z => by simp [oddCount]
  | j + 1, z => by
    have ih := suffix_gain j (shortcutStep z)
    rw [iterate_succ_apply]
    by_cases he : Even z
    · have hoc : oddCount (j + 1) z = oddCount j (shortcutStep z) := by
        rw [oddCount, if_pos he]; omega
      have hs : shortcutStep z + 1 ≤ z + 1 := by
        rw [TenHalvingMerger.step_of_even (Nat.even_iff.mp he)]; omega
      rw [hoc]
      exact le_trans ih (Nat.mul_le_mul_left _ hs)
    · have hoc : oddCount (j + 1) z = oddCount j (shortcutStep z) + 1 := by
        rw [oddCount, if_neg he]; omega
      have hodd : z % 2 = 1 := by
        rcases Nat.even_or_odd z with h | h
        · exact absurd h he
        · exact Nat.odd_iff.mp h
      have hs : 2 * (shortcutStep z + 1) = 3 * (z + 1) := by
        rw [TenHalvingMerger.step_of_odd hodd]; omega
      rw [hoc, pow_succ, pow_succ]
      calc 2 ^ oddCount j (shortcutStep z) * 2 * (shortcutStep^[j] (shortcutStep z) + 1)
          = 2 * (2 ^ oddCount j (shortcutStep z) *
              (shortcutStep^[j] (shortcutStep z) + 1)) := by ring
        _ ≤ 2 * (3 ^ oddCount j (shortcutStep z) * (shortcutStep z + 1)) :=
            Nat.mul_le_mul_left 2 ih
        _ = 3 ^ oddCount j (shortcutStep z) * (2 * (shortcutStep z + 1)) := by ring
        _ = 3 ^ oddCount j (shortcutStep z) * 3 * (z + 1) := by rw [hs]; ring

#print axioms defect_iterate
#print axioms dvd_defect
#print axioms expanding_entrance
#print axioms contracting_exit
#print axioms prefix_loss
#print axioms suffix_gain

end CollatzConjecture.RepeatedStretchSites
