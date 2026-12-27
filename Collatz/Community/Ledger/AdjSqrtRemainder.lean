import Collatz.Community.Ledger.FairLowBits

/-!
# The additive remainder of `T^n` and its square-root moment

For the shortcut map `T = shortcutStep` and `J = FairLowBits.oddCount n r`,

* `rem_spec`: `2^n · T^n r = 3^J · r + rem n r`, with an explicit natural number `rem n r`
  (so `T^n r ≥ 3^J r / 2^n`); `rem` obeys `rem (n+1) = 3 · rem n + 2^n` after an odd step and
  `rem (n+1) = rem n` after an even one;
* `rem_add`, `oddCount_add`: both depend only on `r mod 2^n`;
* `bit_flip`: the parity of `T^n` at `r` and at `r + 2^n` differ (the step-`n` bit is fair
  given `r mod 2^n`);
* `sum_sqrt_rem_le`: `∑_{r < 2^n} √(rem n r / 2^n) ≤ 20 · 2^n` for every `n`, by induction
  from `(1 + √3)/√2 < 2`;
* `card_rem_gt_le`: Markov, `#{r < 2^n : D < rem n r / 2^n} ≤ 20 · 2^n / √D`.

This is the deviation input (b') for the label-blind core of `collatz_of_adjChanges_sqrt_saving`
(part lean-15b24a1b4fab, paper route @anton n-221245c85d pp. 2, 4, 5): after `n` shortcut
steps the additive correction to the central gain `3^J / 2^n` is `O(1)` on all but a small
fraction of residues. It holds for every `r`; no label enters. This alone proves neither
`noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtRemainder

open Finset Function CollatzConjecture.FairLowBits

/-- The additive remainder of `T^n` on `r`: `2^n · T^n r = 3^(oddCount n r) · r + rem n r`. -/
def rem : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, r => if shortcutStep^[n] r % 2 = 1 then 3 * rem n r + 2 ^ n else rem n r

/-- The odd count, peeling off the last step. -/
theorem oddCount_succ_last (n r : ℕ) :
    oddCount (n + 1) r = oddCount n r + (if shortcutStep^[n] r % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [card_filter, card_filter, sum_range_succ]

/-- `2^n · T^n r = 3^J · r + rem n r`. -/
theorem rem_spec (n r : ℕ) :
    2 ^ n * shortcutStep^[n] r = 3 ^ oddCount n r * r + rem n r := by
  induction n with
  | zero => simp [rem, oddCount]
  | succ n ih =>
    have step_of_even : ∀ {y : ℕ}, y % 2 = 0 → shortcutStep y = y / 2 := by
      intro y h
      have e : 2 * (y / 2) = y := by omega
      have := step_two_mul (y / 2)
      rwa [e] at this
    have step_of_odd : ∀ {y : ℕ}, y % 2 = 1 → shortcutStep y = 3 * (y / 2) + 2 := by
      intro y h
      have e : 2 * (y / 2) + 1 = y := by omega
      have := step_two_mul_add_one (y / 2)
      rwa [e] at this
    rw [iterate_succ_apply', oddCount_succ_last, rem]
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[n] r) with h | h
    · rw [step_of_even h, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      have e : 2 * (shortcutStep^[n] r / 2) = shortcutStep^[n] r := by omega
      calc 2 ^ (n + 1) * (shortcutStep^[n] r / 2)
          = 2 ^ n * (2 * (shortcutStep^[n] r / 2)) := by ring
        _ = 3 ^ oddCount n r * r + rem n r := by rw [e, ih]
    · rw [step_of_odd h, ite_eq_left h, ite_eq_left h]
      have e : 2 * (shortcutStep^[n] r / 2) + 1 = shortcutStep^[n] r := by omega
      calc 2 ^ (n + 1) * (3 * (shortcutStep^[n] r / 2) + 2)
          = 3 * (2 ^ n * (2 * (shortcutStep^[n] r / 2) + 1)) + 2 ^ n := by ring
        _ = 3 ^ (oddCount n r + 1) * r + (3 * rem n r + 2 ^ n) := by rw [e, ih]; ring

/-- The parity of `T^i` is unchanged by adding a multiple of `2^n`, for `i < n`. -/
theorem parity_add {i n : ℕ} (hi : i < n) (r k : ℕ) :
    shortcutStep^[i] (r + 2 ^ n * k) % 2 = shortcutStep^[i] r % 2 := by
  have e : r + 2 ^ n * k = 2 ^ i * (2 ^ (n - i) * k) + r := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]; ring
  rw [e, terras]
  have h2 : 2 ∣ 2 ^ (n - i) := dvd_pow_self 2 (by omega)
  obtain ⟨c, hc⟩ := h2
  rw [hc]
  have e2 : 3 ^ oddCount i r * (2 * c * k) + shortcutStep^[i] r
      = shortcutStep^[i] r + 2 * (3 ^ oddCount i r * c * k) := by ring
  rw [e2, Nat.add_mul_mod_self_left]

theorem oddCount_add (n r k : ℕ) : oddCount n (r + 2 ^ n * k) = oddCount n r := by
  unfold oddCount
  rw [card_filter, card_filter]
  exact sum_congr rfl (fun i hi => by rw [parity_add (mem_range.mp hi)])

theorem rem_add (n : ℕ) : ∀ r k : ℕ, rem n (r + 2 ^ n * k) = rem n r := by
  induction n with
  | zero => intro r k; rfl
  | succ n ih =>
    intro r k
    have e : r + 2 ^ (n + 1) * k = r + 2 ^ n * (2 * k) := by ring
    simp only [rem]
    rw [parity_add (Nat.lt_succ_self n) r k, e, ih r (2 * k)]

/-- The step-`n` parity bit flips between `r` and `r + 2^n`. -/
theorem bit_flip (n r : ℕ) :
    shortcutStep^[n] (r + 2 ^ n) % 2 ≠ shortcutStep^[n] r % 2 := by
  have e : r + 2 ^ n = 2 ^ n * 1 + r := by ring
  rw [e, terras, mul_one]
  have hodd : 3 ^ oddCount n r % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
  omega

/-- The normalised remainder `rem n r / 2^n` as a real number. -/
noncomputable def R (n r : ℕ) : ℝ := (rem n r : ℝ) / 2 ^ n

theorem R_nonneg (n r : ℕ) : 0 ≤ R n r := by unfold R; positivity

/-- One pair `r, r + 2^n`: the two square roots at level `n+1` are at most
`((1 + √3) √(R n r) + 1) / √2`. -/
theorem pair_le (n r : ℕ) :
    Real.sqrt (R (n + 1) r) + Real.sqrt (R (n + 1) (r + 2 ^ n))
      ≤ ((1 + Real.sqrt 3) * Real.sqrt (R n r) + 1) / Real.sqrt 2 := by
  have hrem : rem n (r + 2 ^ n) = rem n r := by simpa using rem_add n r 1
  have hflip := bit_flip n r
  set u := Real.sqrt (R n r) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huu : u ^ 2 = R n r := Real.sq_sqrt (R_nonneg n r)
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- the even child and the odd child in terms of `R n r`
  have heven : ∀ s, shortcutStep^[n] s % 2 = 0 → rem n s = rem n r →
      Real.sqrt (R (n + 1) s) = u / Real.sqrt 2 := by
    intro s hs hsr
    have : R (n + 1) s = R n r / 2 := by
      simp only [R, rem, ite_eq_right (by omega : ¬ shortcutStep^[n] s % 2 = 1), hsr, pow_succ]
      field_simp
    rw [this, Real.sqrt_div (R_nonneg n r)]
  have hodd : ∀ s, shortcutStep^[n] s % 2 = 1 → rem n s = rem n r →
      Real.sqrt (R (n + 1) s) ≤ (Real.sqrt 3 * u + 1) / Real.sqrt 2 := by
    intro s hs hsr
    have hR : R (n + 1) s = (3 * R n r + 1) / 2 := by
      simp only [R, rem, ite_eq_left hs, hsr, pow_succ]
      push_cast
      field_simp
    rw [hR]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hsq : (Real.sqrt 3 * u + 1) ^ 2 = 3 * u ^ 2 + 2 * (Real.sqrt 3 * u) + 1 := by
      calc (Real.sqrt 3 * u + 1) ^ 2
          = Real.sqrt 3 ^ 2 * u ^ 2 + 2 * (Real.sqrt 3 * u) + 1 := by ring
        _ = 3 * u ^ 2 + 2 * (Real.sqrt 3 * u) + 1 := by rw [h33]
    rw [div_pow, h22, hsq, ← huu]
    have := mul_nonneg h3 hu0
    linarith
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[n] r) with h | h
  · have h' : shortcutStep^[n] (r + 2 ^ n) % 2 = 1 := by omega
    rw [heven r h rfl]
    have := hodd (r + 2 ^ n) h' hrem
    calc u / Real.sqrt 2 + Real.sqrt (R (n + 1) (r + 2 ^ n))
        ≤ u / Real.sqrt 2 + (Real.sqrt 3 * u + 1) / Real.sqrt 2 := by linarith
      _ = ((1 + Real.sqrt 3) * u + 1) / Real.sqrt 2 := by ring
  · have h' : shortcutStep^[n] (r + 2 ^ n) % 2 = 0 := by omega
    rw [heven (r + 2 ^ n) h' hrem]
    have := hodd r h rfl
    calc Real.sqrt (R (n + 1) r) + u / Real.sqrt 2
        ≤ (Real.sqrt 3 * u + 1) / Real.sqrt 2 + u / Real.sqrt 2 := by linarith
      _ = ((1 + Real.sqrt 3) * u + 1) / Real.sqrt 2 := by ring

theorem numeric : 21 + 20 * Real.sqrt 3 ≤ 40 * Real.sqrt 2 := by
  have h3 : Real.sqrt 3 < 1.7321 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h2 : 1.414 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

/-- **Square-root moment.** `∑_{r < 2^n} √(rem n r / 2^n) ≤ 20 · 2^n`. -/
theorem sum_sqrt_rem_le (n : ℕ) :
    ∑ r ∈ range (2 ^ n), Real.sqrt (R n r) ≤ 20 * 2 ^ n := by
  induction n with
  | zero => simp [R, rem]
  | succ n ih =>
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have split : ∑ r ∈ range (2 ^ (n + 1)), Real.sqrt (R (n + 1) r)
        = ∑ r ∈ range (2 ^ n),
            (Real.sqrt (R (n + 1) r) + Real.sqrt (R (n + 1) (r + 2 ^ n))) := by
      rw [pow_succ, mul_two, sum_range_add, sum_add_distrib]
      congr 1
      exact sum_congr rfl (fun r _ => by rw [add_comm (2 ^ n) r])
    rw [split]
    calc ∑ r ∈ range (2 ^ n), (Real.sqrt (R (n + 1) r) + Real.sqrt (R (n + 1) (r + 2 ^ n)))
        ≤ ∑ r ∈ range (2 ^ n), ((1 + Real.sqrt 3) * Real.sqrt (R n r) + 1) / Real.sqrt 2 :=
          sum_le_sum (fun r _ => pair_le n r)
      _ = ((1 + Real.sqrt 3) * ∑ r ∈ range (2 ^ n), Real.sqrt (R n r) + 2 ^ n) / Real.sqrt 2 := by
          rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
            mul_one]
          push_cast; ring
      _ ≤ ((1 + Real.sqrt 3) * (20 * 2 ^ n) + 2 ^ n) / Real.sqrt 2 := by
          gcongr
      _ ≤ 20 * 2 ^ (n + 1) := by
          rw [div_le_iff₀ h2]
          have hpow : (0 : ℝ) < 2 ^ n := by positivity
          have := numeric
          have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left this hpow.le]

/-- **Markov.** At most `20 · 2^n / √D` residues `r < 2^n` have `rem n r / 2^n > D`. -/
theorem card_rem_gt_le (n : ℕ) {D : ℝ} (hD : 0 < D) :
    (((range (2 ^ n)).filter (fun r => D < R n r)).card : ℝ) ≤ 20 * 2 ^ n / Real.sqrt D := by
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  rw [le_div_iff₀ hsD]
  calc (((range (2 ^ n)).filter (fun r => D < R n r)).card : ℝ) * Real.sqrt D
      = ∑ _r ∈ (range (2 ^ n)).filter (fun r => D < R n r), Real.sqrt D := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ (range (2 ^ n)).filter (fun r => D < R n r), Real.sqrt (R n r) :=
        sum_le_sum (fun r hr => Real.sqrt_le_sqrt (mem_filter.mp hr).2.le)
    _ ≤ ∑ r ∈ range (2 ^ n), Real.sqrt (R n r) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => Real.sqrt_nonneg _)
    _ ≤ 20 * 2 ^ n := sum_sqrt_rem_le n

#print axioms rem_spec
#print axioms rem_add
#print axioms oddCount_add
#print axioms bit_flip
#print axioms sum_sqrt_rem_le
#print axioms card_rem_gt_le

end CollatzConjecture.AdjSqrtRemainder
