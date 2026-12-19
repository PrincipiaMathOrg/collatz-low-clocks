import Collatz.Ledger.MixedResiduesMore

/-!
# The run of `sb = 39 + 576k` (part lean-b517e935112d)

Let `sb = 39 + 576k` and `t = 17 + 243k`. Then
* `T^4 sb = 4t − 1 = 67 + 972k` (three odd steps, then one even step);
* if `2^G ∣ t`, write `t = 2^G·u`. Then `T^4 sb = 2^(G+2)·u − 1`, and the next `G+2` steps are odd,
  so `T^(G+6) sb = 3^(G+2)·u − 1` (`sb_run`);
* no iterate up to that clock drops below `sb` (`sb_no_drop`).

`run` is the generic all-odd run: `T^j (2^j·a − 1) = 3^j·a − 1` for `a > 0`.
The bit-length / `oorWitness` horizon part of the source part is not addressed here.
-/

namespace CollatzConjecture.SbProgressionRun

open Function

theorem run : ∀ j a, 0 < a → shortcutStep^[j] (2 ^ j * a - 1) = 3 ^ j * a - 1 := by
  intro j
  induction j with
  | zero => intro a _; simp
  | succ j ih =>
      intro a ha
      have hP : 0 < 2 ^ j := pow_pos (by norm_num) j
      have hPa : 0 < 2 ^ j * a := Nat.mul_pos hP ha
      have e1 : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by ring
      have e2 : 2 ^ j * (3 * a) = 3 * (2 ^ j * a) := by ring
      have step : shortcutStep (2 ^ (j + 1) * a - 1) = 2 ^ j * (3 * a) - 1 := by
        have hodd : ¬ Even (2 ^ (j + 1) * a - 1) := by
          rw [Nat.even_iff, e1]; omega
        rw [shortcutStep, if_neg hodd, e1, e2]; omega
      rw [iterate_succ_apply, step, ih (3 * a) (by omega)]
      congr 1; ring

theorem run_le {j r a : ℕ} (ha : 0 < a) :
    shortcutStep^[j] (2 ^ (j + r) * a - 1) = 3 ^ j * (2 ^ r * a) - 1 := by
  rw [pow_add, mul_assoc]
  exact run j _ (Nat.mul_pos (pow_pos (by norm_num) r) ha)

theorem step1 (k : ℕ) : shortcutStep (39 + 576 * k) = 59 + 864 * k := by
  have h : ¬ Even (39 + 576 * k) := by rw [Nat.even_iff]; omega
  rw [shortcutStep, if_neg h]; omega

theorem step2 (k : ℕ) : shortcutStep^[2] (39 + 576 * k) = 89 + 1296 * k := by
  have h : ¬ Even (59 + 864 * k) := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply, iterate_one, step1, shortcutStep, if_neg h]; omega

theorem step3 (k : ℕ) : shortcutStep^[3] (39 + 576 * k) = 134 + 1944 * k := by
  have h : ¬ Even (89 + 1296 * k) := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply', step2, shortcutStep, if_neg h]; omega

theorem step4 (k : ℕ) : shortcutStep^[4] (39 + 576 * k) = 67 + 972 * k := by
  have h : Even (134 + 1944 * k) := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply', step3, shortcutStep, if_pos h]; omega

theorem sb_run {k G : ℕ} (hG : 2 ^ G ∣ 17 + 243 * k) :
    shortcutStep^[G + 6] (39 + 576 * k) = 3 ^ (G + 2) * ((17 + 243 * k) / 2 ^ G) - 1 := by
  obtain ⟨u, hu⟩ := hG
  have hP : 0 < 2 ^ G := pow_pos (by norm_num) G
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hu; omega
    · exact h
  rw [hu, Nat.mul_div_cancel_left _ hP, show G + 6 = (G + 2) + 4 by omega, iterate_add_apply,
    step4]
  have : 67 + 972 * k = 2 ^ (G + 2) * u - 1 := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm (2 ^ G) 4, mul_assoc, ← hu]
    omega
  rw [this, run _ _ hu0]

theorem sb_no_drop {k G : ℕ} (hG : 2 ^ G ∣ 17 + 243 * k) :
    ∀ i ≤ G + 6, 39 + 576 * k ≤ shortcutStep^[i] (39 + 576 * k) := by
  obtain ⟨u, hu⟩ := hG
  have hP : 0 < 2 ^ G := pow_pos (by norm_num) G
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hu; omega
    · exact h
  intro i hi
  rcases Nat.lt_or_ge i 4 with lt | ge
  · interval_cases i
    · simp
    · rw [iterate_one, step1]; omega
    · rw [step2]; omega
    · rw [step3]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    have hj : j ≤ G + 2 := by omega
    obtain ⟨r, hr⟩ : ∃ r, G + 2 = j + r := ⟨G + 2 - j, by omega⟩
    have base : 67 + 972 * k = 2 ^ (G + 2) * u - 1 := by
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm (2 ^ G) 4, mul_assoc, ← hu]
      omega
    rw [add_comm 4 j, iterate_add_apply, step4, base, hr, run_le hu0]
    have h23 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have hX : 0 < 2 ^ r * u := Nat.mul_pos (pow_pos (by norm_num) r) hu0
    have h1 : 2 ^ j * (2 ^ r * u) ≤ 3 ^ j * (2 ^ r * u) := Nat.mul_le_mul_right _ h23
    have h2 : 2 ^ (j + r) * u = 2 ^ j * (2 ^ r * u) := by rw [pow_add, mul_assoc]
    have h3 : 2 ^ (j + r) * u - 1 = 67 + 972 * k := by rw [← hr, ← base]
    omega

end CollatzConjecture.SbProgressionRun
