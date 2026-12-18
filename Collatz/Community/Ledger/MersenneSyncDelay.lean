import Mathlib
import Collatz.Community.Ledger.MersenneSyncLift
import Collatz.Community.Ledger.CycleOddFraction

/-! # Lower delay for the pure Mersenne synchronization

Companion of `MersenneSyncLift.main` (part lean-166e4929a3f1).  For `B = 10 + 144 · parentIndex j`,
`J = exponent j` and every `v` with `2^v ∣ 125 + 2187 j`, the two arms `B` and `9 B - 1` are
different at every clock `t ≤ J + 8 + v` (`delay`); so every synchronization clock exceeds
`J + 8 + v₂(125 + 2187 j)` (`sync_clock_gt`).

* `t ≤ 12` (`early`): modulo `2^(18-t)` the arms are `T^t 87370` and `T^t 786329`, which differ.
* `13 ≤ t ≤ J + 5` (`mid`): both arms are in their odd towers, `3^(t-5) 2^(J+5-t) - 1` against
  `3^(t-8) 2^(J+5-t) - 1`.
* `t = J + 5 + s`, `s ≤ 3 + v` (`late`): the arms are `T^s (26 + 216 q)` and `T^s (8 q)` with
  `2^v ∣ q` (`q_dvd`), and the left one stays above the right one (`key`). -/

namespace CollatzConjecture.MersenneSyncDelay


open CollatzConjecture MersenneSyncLift TriplingMersenneArithmetic

theorem forms (j : ℕ) : ∃ z', 10 + 144 * parentIndex j = 87370 + 2 ^ 18 * z' ∧
    9 * (10 + 144 * parentIndex j) - 1 = 786329 + 2 ^ 18 * (9 * z') ∧
    2 ^ exponent j = 8192 + 24576 * z' ∧ 2 ^ (exponent j - 8) = 32 + 96 * z' := by
  obtain ⟨z', h2J, h2J8⟩ := two_pow_exponent j
  have hp := power_eq j
  rw [pow_succ, h2J] at hp
  refine ⟨z', ?_, ?_, h2J, h2J8⟩
  · rw [show (2 : ℕ) ^ 18 = 262144 by norm_num]
    omega
  · rw [show (2 : ℕ) ^ 18 = 262144 by norm_num]
    omega

theorem mod_iter (r c t W : ℕ) :
    shortcutStep^[t] (r + 2 ^ t * (2 ^ c * W)) % 2 ^ c = shortcutStep^[t] r % 2 ^ c := by
  rw [shortcutIterate_add_pow,
    show shortcutSlope t r * (2 ^ c * W) = 2 ^ c * (shortcutSlope t r * W) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem early (j t : ℕ) (ht : t ≤ 12) :
    shortcutStep^[t] (10 + 144 * parentIndex j) ≠
      shortcutStep^[t] (9 * (10 + 144 * parentIndex j) - 1) := by
  obtain ⟨z', hB, hB9, -, -⟩ := forms j
  have e : (2 : ℕ) ^ 18 = 2 ^ t * 2 ^ (18 - t) := by
    rw [← pow_add]
    congr 1
    omega
  have hR : shortcutStep^[t] (9 * (10 + 144 * parentIndex j) - 1) % 2 ^ (18 - t) =
      shortcutStep^[t] 786329 % 2 ^ (18 - t) := by
    rw [hB9, e, mul_assoc]
    exact mod_iter _ _ _ _
  have hL : shortcutStep^[t] (10 + 144 * parentIndex j) % 2 ^ (18 - t) =
      shortcutStep^[t] 87370 % 2 ^ (18 - t) := by
    rw [hB, e, mul_assoc]
    exact mod_iter _ _ _ _
  have hne : shortcutStep^[t] 87370 % 2 ^ (18 - t) ≠ shortcutStep^[t] 786329 % 2 ^ (18 - t) := by
    interval_cases t <;> decide
  intro h
  apply hne
  rw [← hL, ← hR, h]

theorem pre (j : ℕ) :
    shortcutStep^[5] (10 + 144 * parentIndex j) = 2 ^ exponent j * 1 - 1 ∧
    shortcutStep^[13] (9 * (10 + 144 * parentIndex j) - 1) = 2 ^ (exponent j - 8) * 243 - 1 := by
  obtain ⟨z', hB, hB9, h2J, h2J8⟩ := forms j
  constructor
  · rw [hB, show (2 : ℕ) ^ 18 * z' = 2 ^ 5 * (8192 * z') by ring, shortcutIterate_add_pow,
      show shortcutStep^[5] 87370 = 8191 by decide, show shortcutSlope 5 87370 = 3 by decide, h2J]
    omega
  · rw [hB9, show (2 : ℕ) ^ 18 * (9 * z') = 2 ^ 13 * (288 * z') by ring, shortcutIterate_add_pow,
      show shortcutStep^[13] 786329 = 7775 by decide,
      show shortcutSlope 13 786329 = 81 by decide, h2J8]
    omega

theorem mid (j t : ℕ) (h13 : 13 ≤ t) (ht : t ≤ exponent j + 5) :
    shortcutStep^[t] (10 + 144 * parentIndex j) ≠
      shortcutStep^[t] (9 * (10 + 144 * parentIndex j) - 1) := by
  have hJ : 253 ≤ exponent j := by unfold exponent; omega
  obtain ⟨h5, h13'⟩ := pre j
  obtain ⟨i, rfl⟩ : ∃ i, t = i + 13 := ⟨t - 13, by omega⟩
  have hL := OddRunValuation.iterate_add_one (exponent j) 1 odd_one (i + 8) (by omega)
  have hR := OddRunValuation.iterate_add_one (exponent j - 8) 243 (by decide) i (by omega)
  have eL : shortcutStep^[i + 13] (10 + 144 * parentIndex j) =
      shortcutStep^[i + 8] (2 ^ exponent j * 1 - 1) := by
    rw [show i + 13 = (i + 8) + 5 by ring, Function.iterate_add_apply, h5]
  have eR : shortcutStep^[i + 13] (9 * (10 + 144 * parentIndex j) - 1) =
      shortcutStep^[i] (2 ^ (exponent j - 8) * 243 - 1) := by
    rw [Function.iterate_add_apply, h13']
  intro h
  rw [eL, eR] at h
  have h' : shortcutStep^[i + 8] (2 ^ exponent j * 1 - 1) + 1 =
      shortcutStep^[i] (2 ^ (exponent j - 8) * 243 - 1) + 1 := by rw [h]
  rw [hL, hR, show exponent j - (i + 8) = exponent j - 8 - i by omega, pow_add, mul_one] at h'
  have hA : 0 < 2 ^ (exponent j - 8 - i) := by positivity
  have h3 : 0 < 3 ^ i := by positivity
  generalize 2 ^ (exponent j - 8 - i) = A at hA h'
  generalize 3 ^ i = P at h3 h'
  norm_num at h'
  nlinarith [mul_pos h3 hA]

theorem q_dvd (j v : ℕ) (hv : 2 ^ v ∣ 125 + 2187 * j) : 2 ^ v ∣ q j := by
  have h9 : ∀ v : ℕ, ∃ c, 9 ^ (2 ^ v) = 1 + 2 ^ (3 + v) * c := by
    intro v
    induction v with
    | zero => exact ⟨1, by norm_num⟩
    | succ v ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + 2 ^ (2 + v) * c ^ 2, ?_⟩
      rw [pow_succ, pow_mul, hc]
      ring
  obtain ⟨m', hm'⟩ := hv
  obtain ⟨c, hc⟩ := h9 v
  have hmod : 9 ^ (125 + 2187 * j) ≡ 1 [MOD 2 ^ (3 + v)] := by
    rw [hm', pow_mul, hc]
    have h0 : (1 + 2 ^ (3 + v) * c) ≡ 1 [MOD 2 ^ (3 + v)] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    have h1 := h0.pow m'
    rwa [one_pow] at h1
  rw [Y_eq j] at hmod
  have hd : 2 ^ (3 + v) ∣ 8 * q j := by
    have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 8 * q j)).mp hmod.symm
    simpa using this
  rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd

theorem iter_zero (s : ℕ) : shortcutStep^[s] 0 = 0 := Function.iterate_fixed (by decide) s

theorem slope_zero : ∀ s, shortcutSlope s 0 = 1
  | 0 => rfl
  | s + 1 => by
    show (if Even 0 then 1 else 3) * shortcutSlope s (shortcutStep 0) = 1
    rw [show shortcutStep 0 = 0 by decide, slope_zero s]
    decide

theorem key (v w s : ℕ) (hs : s ≤ 3 + v) :
    shortcutStep^[s] (26 + 216 * (2 ^ v * w)) ≠ shortcutStep^[s] (8 * (2 ^ v * w)) := by
  have hp : (2 : ℕ) ^ (3 + v) = 2 ^ s * 2 ^ (3 + v - s) := by
    rw [← pow_add]
    congr 1
    omega
  have e1 : 26 + 216 * (2 ^ v * w) = 26 + 2 ^ s * (2 ^ (3 + v - s) * (27 * w)) := by
    rw [← mul_assoc (2 ^ s), ← hp, pow_add]
    ring
  have e2 : 8 * (2 ^ v * w) = 0 + 2 ^ s * (2 ^ (3 + v - s) * w) := by
    rw [← mul_assoc (2 ^ s), ← hp, pow_add]
    ring
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow, iter_zero, slope_zero]
  obtain ⟨e, he⟩ := AffineSyncSlope.slope_eq_three_pow s 26
  have hpos := CycleOddFraction.iterate_pos (by norm_num : 0 < 26) s
  have h3 : 0 < 3 ^ e := by positivity
  rw [he, show 3 ^ e * (2 ^ (3 + v - s) * (27 * w)) = 27 * (3 ^ e * (2 ^ (3 + v - s) * w)) by
    ring]
  generalize shortcutStep^[s] 26 = A at hpos ⊢
  generalize 2 ^ (3 + v - s) * w = X
  generalize 3 ^ e = E at h3 ⊢
  have hEX : X ≤ E * X := Nat.le_mul_of_pos_left X h3
  generalize E * X = Y at hEX ⊢
  omega

theorem late (j v : ℕ) (hv : 2 ^ v ∣ 125 + 2187 * j) (s : ℕ) (hs : s ≤ 3 + v) :
    shortcutStep^[exponent j + 5 + s] (10 + 144 * parentIndex j) ≠
      shortcutStep^[exponent j + 5 + s] (9 * (10 + 144 * parentIndex j) - 1) := by
  obtain ⟨w, hw⟩ := q_dvd j v hv
  rw [add_comm (exponent j + 5) s, Function.iterate_add_apply shortcutStep s (exponent j + 5),
    Function.iterate_add_apply shortcutStep s (exponent j + 5),
    (arms j).1, (arms j).2, (three_pow_exponent j).1, (three_pow_exponent j).2, hw,
    (by omega : ∀ X : ℕ, 27 * (1 + 8 * X) - 1 = 26 + 216 * X),
    (by omega : ∀ X : ℕ, 1 + 8 * X - 1 = 8 * X)]
  exact key v w s hs

/-- **Lower delay.** The arms differ at every clock `t ≤ J + 8 + v` when `2^v ∣ 125 + 2187 j`. -/
theorem delay (j v : ℕ) (hv : 2 ^ v ∣ 125 + 2187 * j) (t : ℕ) (ht : t ≤ exponent j + 8 + v) :
    shortcutStep^[t] (10 + 144 * parentIndex j) ≠
      shortcutStep^[t] (9 * (10 + 144 * parentIndex j) - 1) := by
  rcases Nat.lt_or_ge t 13 with h | h
  · exact early j t (by omega)
  rcases Nat.lt_or_ge t (exponent j + 6) with h' | h'
  · exact mid j t h (by omega)
  · obtain ⟨s, rfl⟩ : ∃ s, t = exponent j + 5 + s := ⟨t - (exponent j + 5), by omega⟩
    exact late j v hv s (by omega)

theorem sync_clock_gt (j v : ℕ) (hv : 2 ^ v ∣ 125 + 2187 * j) (t : ℕ)
    (h : shortcutStep^[t] (10 + 144 * parentIndex j) =
      shortcutStep^[t] (9 * (10 + 144 * parentIndex j) - 1)) :
    exponent j + 8 + v < t := by
  by_contra hle
  exact delay j v hv t (by omega) h

end CollatzConjecture.MersenneSyncDelay
