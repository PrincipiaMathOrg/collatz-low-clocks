import Mathlib

namespace AnchorRunBound

/-- (1) If `3^L` divides a nonzero integer `N`, then `3^L ≤ |N|`.
This is the form used with `L = v₃ N`. -/
theorem pow_three_le_abs_of_dvd {N : ℤ} {L : ℕ} (hN : N ≠ 0)
    (h : (3 : ℤ) ^ L ∣ N) : (3 : ℤ) ^ L ≤ |N| := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact hN hc
  have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
  have hpow : (0 : ℤ) < 3 ^ L := by positivity
  have habs : |N| = (3 : ℤ) ^ L * |c| := by
    rw [hc, abs_mul, abs_pow]
    norm_num
  rw [habs]
  nlinarith

/-- Backward step on rationals: `true` is an even step `z ↦ 2z - 1`,
`false` is an odd step `z ↦ 2z / 3`. -/
def step (z : ℚ) (evenStep : Bool) : ℚ :=
  if evenStep then 2 * z - 1 else 2 * z / 3

/-- Invariant form of (2): starting below `2^m * (2 + 3^t) - 1`, a backward
segment with `k` even steps (any number of odd steps) ends below
`2^(m+k) * (2 + 3^t) - 1`. -/
theorem foldl_step_bound (t : ℕ) :
    ∀ (steps : List Bool) (m : ℕ) (z : ℚ),
      |z| < 2 ^ m * (2 + 3 ^ t) - 1 →
      |steps.foldl step z| < 2 ^ (m + steps.count true) * (2 + 3 ^ t) - 1 := by
  intro steps
  induction steps with
  | nil =>
      intro m z hz
      simpa using hz
  | cons b steps ih =>
      intro m z hz
      have hC : (3 : ℚ) ≤ 2 + 3 ^ t := by
        have h1 : (1 : ℚ) ≤ 3 ^ t := one_le_pow₀ (by norm_num)
        linarith
      have hM : (3 : ℚ) ≤ 2 ^ m * (2 + 3 ^ t) := by
        have h1 : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        nlinarith [hC, h1]
      cases b with
      | true =>
          have hstep : |step z true| < 2 ^ (m + 1) * (2 + 3 ^ t) - 1 := by
            have h1 : |step z true| ≤ 2 * |z| + 1 := by
              show |2 * z - 1| ≤ 2 * |z| + 1
              calc |2 * z - 1| ≤ |2 * z| + |(1 : ℚ)| := abs_sub _ _
                _ = 2 * |z| + 1 := by rw [abs_mul]; norm_num
            have h2 : (2 : ℚ) ^ (m + 1) * (2 + 3 ^ t)
                = 2 * (2 ^ m * (2 + 3 ^ t)) := by
              rw [pow_succ]; ring
            rw [h2]
            linarith
          have h := ih (m + 1) (step z true) hstep
          have hcount : (true :: steps).count true = steps.count true + 1 := by
            simp [List.count_cons]
          rw [hcount]
          have hexp : m + (steps.count true + 1) = m + 1 + steps.count true := by
            ring
          rw [hexp]
          exact h
      | false =>
          have hstep : |step z false| < 2 ^ m * (2 + 3 ^ t) - 1 := by
            have h1 : |step z false| = 2 / 3 * |z| := by
              show |2 * z / 3| = 2 / 3 * |z|
              rw [abs_div, abs_mul]
              norm_num
              ring
            rw [h1]
            have h2 : (0 : ℚ) < 2 ^ m * (2 + 3 ^ t) - 1 := by linarith
            nlinarith [hz, h2, abs_nonneg z]
          have h := ih m (step z false) hstep
          have hcount : (false :: steps).count true = steps.count true := by
            simp [List.count_cons]
          rw [hcount]
          exact h

/-- (2) Backward segment bound: if `|z| < 1 + 3^t`, then after a segment
containing `k` even steps (any number of odd steps) the value satisfies
`|z'| < 2^k * (2 + 3^t)`. -/
theorem segment_bound (t : ℕ) (steps : List Bool) (z : ℚ)
    (hz : |z| < 1 + 3 ^ t) :
    |steps.foldl step z| < 2 ^ (steps.count true) * (2 + 3 ^ t) := by
  have h := foldl_step_bound t steps 0 z (by simp; linarith)
  simp only [zero_add] at h
  linarith

/-- (2, every point of the segment) Every prefix of the segment also
satisfies the bound with the total even-step count `k`. -/
theorem prefix_bound (t : ℕ) (steps : List Bool) (z : ℚ)
    (hz : |z| < 1 + 3 ^ t) (i : ℕ) :
    |(steps.take i).foldl step z| < 2 ^ (steps.count true) * (2 + 3 ^ t) := by
  have h := segment_bound t (steps.take i) z hz
  have hcount : (steps.take i).count true ≤ steps.count true :=
    (List.take_sublist i steps).count_le true
  have hC : (0 : ℚ) < 2 + 3 ^ t := by positivity
  have hpow : (2 : ℚ) ^ (steps.take i).count true
      ≤ 2 ^ (steps.count true) :=
    pow_le_pow_right₀ (by norm_num) hcount
  nlinarith [h, hpow, hC, abs_nonneg ((steps.take i).foldl step z)]

/-- (3) Magnitude corollary: if `z = N / 2^a` with `a ≤ t`, `N ≠ 0`,
`(3:ℤ)^L ∣ N` (in particular `L = v₃ N`) and `|z| < 2^k * (2 + 3^t)`,
then `3^L ≤ |N|` and `|N| < 2^(t+k) * (2 + 3^t)`. -/
theorem magnitude_bound {N : ℤ} {a t k L : ℕ} (hN : N ≠ 0) (ha : a ≤ t)
    (hdvd : (3 : ℤ) ^ L ∣ N)
    (hz : |(N : ℚ) / 2 ^ a| < 2 ^ k * (2 + 3 ^ t)) :
    (3 : ℤ) ^ L ≤ |N| ∧ (|N| : ℚ) < 2 ^ (t + k) * (2 + 3 ^ t) := by
  refine ⟨pow_three_le_abs_of_dvd hN hdvd, ?_⟩
  have h2a : (0 : ℚ) < 2 ^ a := by positivity
  have habs : |(N : ℚ) / 2 ^ a| = (|N| : ℚ) / 2 ^ a := by
    rw [abs_div, abs_pow]
    norm_num
  rw [habs, div_lt_iff₀ h2a] at hz
  have hC : (0 : ℚ) < 2 + 3 ^ t := by positivity
  have hpow : (2 : ℚ) ^ a * (2 ^ k * (2 + 3 ^ t))
      ≤ 2 ^ (t + k) * (2 + 3 ^ t) := by
    have h1 : (2 : ℚ) ^ a ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ha
    have h2 : (0 : ℚ) ≤ 2 ^ k * (2 + 3 ^ t) := by positivity
    calc (2 : ℚ) ^ a * (2 ^ k * (2 + 3 ^ t))
        ≤ 2 ^ t * (2 ^ k * (2 + 3 ^ t)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = 2 ^ (t + k) * (2 + 3 ^ t) := by rw [pow_add]; ring
  linarith

end AnchorRunBound
