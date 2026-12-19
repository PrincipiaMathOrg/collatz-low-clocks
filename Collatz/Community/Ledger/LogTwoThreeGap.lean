import Mathlib
import Collatz.Community.Ledger.FareyCycleCertificate
import Collatz.Community.Ledger.PowerCompare
import Collatz.Community.Ledger.LogTwoThreeEnclosure

/-! # How close `2^k` and `3^e` can be

Let `p'/q' < log₂ 3 < p/q` be Farey neighbours (`p q' = p' q + 1`, `2^p' < 3^q'`, `3^q < 2^p`).
For `0 < e < q + q'` the pair `(k, e)` is a combination `a (p, q) - b (p', q')` or
`a (p', q') - b (p, q)` with `a ≥ 1`, `b ≥ 0`, so `2^k / 3^e` is at least as far from `1` as the
neighbour on its side:

* `3^e < 2^k` gives `2^p 3^e ≤ 2^k 3^q` (`ratio_ge`),
* `2^k < 3^e` gives `3^q' 2^k ≤ 3^e 2^p'` (`ratio_le`).

With the convergents of `log₂ 3` of denominators `397560349370386783` and `4242721909926539673`
(`LogTwoThreeEnclosure`) and the next two (checked here by `PowerCompare`), this gives for every
`k` and every `0 < e < 4640282259296926456`:

* `1/4640282259296926456 < k - e log₂ 3` if `3^e < 2^k` (`gap_above`),
* `4/22803850947114245497 < e log₂ 3 - k` if `2^k < 3^e` (`gap_below`),
* `|k - e log₂ 3| > 4/22803850947114245497` (`abs_gap`),
* `2^k ≥ 3^e (1 + 1/9280564518593852912)` resp. `3^e ≥ 2^k (1 + 2/22803850947114245497)`
  (`pow_gap_above`, `pow_gap_below`).

Both linear bounds are within a few percent of the true minima over this range of `e`, which
are attained at `e = 397560349370386783` and `e = 4242721909926539673`. The denominator `2^k - 3^e` of the cycle equation is therefore at least
`3^e / 9280564518593852912` for every `e` in this range. -/

namespace CollatzConjecture.LogTwoThreeGap

/-- Above `log₂ 3`, no `k/e` with `e < q + q'` beats the upper Farey neighbour `p/q`. -/
theorem ratio_ge {p q p' q' k e : ℕ} (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (hup : 3 ^ q < 2 ^ p) (he : 0 < e) (heQ : e < q + q') (h : 3 ^ e < 2 ^ k) :
    2 ^ p * 3 ^ e ≤ 2 ^ k * 3 ^ q := by
  have h1 : p' * e < k * q' := FareyCycleCertificate.exponent_ratio hlow h he
  have h2 : p * e ≤ k * q := FareyCycleCertificate.farey_gap hdet h1 heQ
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h2
  have hd : (p : ℤ) * q' = p' * q + 1 := by exact_mod_cast hdet
  have ha' : (k : ℤ) * q' = p' * e + a + 1 := by exact_mod_cast ha
  have hb' : (k : ℤ) * q = p * e + b := by exact_mod_cast hb
  have i1 : k + p' * b = p * (a + 1) := by
    have : (k : ℤ) + p' * b = p * (a + 1) := by
      linear_combination (-(k : ℤ)) * hd - (p' : ℤ) * hb' + (p : ℤ) * ha'
    exact_mod_cast this
  have i2 : e + q' * b = q * (a + 1) := by
    have : (e : ℤ) + q' * b = q * (a + 1) := by
      linear_combination (-(e : ℤ)) * hd - (q' : ℤ) * hb' + (q : ℤ) * ha'
    exact_mod_cast this
  have e1 : 2 ^ k * (2 ^ p') ^ b = (2 ^ p) ^ (a + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, i1]
  have e2 : 3 ^ e * (3 ^ q') ^ b = (3 ^ q) ^ (a + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, i2]
  have hA : (3 ^ q) ^ a ≤ (2 ^ p) ^ a := Nat.pow_le_pow_left hup.le a
  have hC : (2 ^ p') ^ b ≤ (3 ^ q') ^ b := Nat.pow_le_pow_left hlow.le b
  have key : 2 ^ p * 3 ^ e * ((2 ^ p') ^ b * (3 ^ q') ^ b) ≤
      2 ^ k * 3 ^ q * ((2 ^ p') ^ b * (3 ^ q') ^ b) := by
    calc 2 ^ p * 3 ^ e * ((2 ^ p') ^ b * (3 ^ q') ^ b)
        = 2 ^ p * (3 ^ e * (3 ^ q') ^ b) * (2 ^ p') ^ b := by ring
      _ = 2 ^ p * 3 ^ q * ((3 ^ q) ^ a * (2 ^ p') ^ b) := by rw [e2]; ring
      _ ≤ 2 ^ p * 3 ^ q * ((2 ^ p) ^ a * (3 ^ q') ^ b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hA hC)
      _ = (2 ^ p) ^ (a + 1) * 3 ^ q * (3 ^ q') ^ b := by ring
      _ = 2 ^ k * 3 ^ q * ((2 ^ p') ^ b * (3 ^ q') ^ b) := by rw [← e1]; ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- Below `log₂ 3`, no `k/e` with `e < q + q'` beats the lower Farey neighbour `p'/q'`. -/
theorem ratio_le {p q p' q' k e : ℕ} (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (hup : 3 ^ q < 2 ^ p) (he : 0 < e) (heQ : e < q + q') (h : 2 ^ k < 3 ^ e) :
    3 ^ q' * 2 ^ k ≤ 3 ^ e * 2 ^ p' := by
  have h1 : k * q < p * e := by
    have a1 : (2 ^ k) ^ q ≤ (3 ^ e) ^ q := Nat.pow_le_pow_left h.le q
    have a2 : (3 ^ q) ^ e < (2 ^ p) ^ e := Nat.pow_lt_pow_left hup (by omega)
    rw [← pow_mul] at a1 a2
    rw [← pow_mul] at a1 a2
    rw [mul_comm e q] at a1
    by_contra hc
    push Not at hc
    exact absurd (lt_of_le_of_lt a1 a2) (not_lt.2 (Nat.pow_le_pow_right (by norm_num) hc))
  have h2 : k * q' ≤ p' * e := by
    by_contra hc
    push Not at hc
    have := FareyCycleCertificate.farey_gap hdet hc heQ
    omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h2
  have hd : (p : ℤ) * q' = p' * q + 1 := by exact_mod_cast hdet
  have ha' : (p : ℤ) * e = k * q + a + 1 := by exact_mod_cast ha
  have hb' : (p' : ℤ) * e = k * q' + b := by exact_mod_cast hb
  have i1 : k + p * b = p' * (a + 1) := by
    have : (k : ℤ) + p * b = p' * (a + 1) := by
      linear_combination (-(k : ℤ)) * hd - (p : ℤ) * hb' + (p' : ℤ) * ha'
    exact_mod_cast this
  have i2 : e + q * b = q' * (a + 1) := by
    have : (e : ℤ) + q * b = q' * (a + 1) := by
      linear_combination (-(e : ℤ)) * hd - (q : ℤ) * hb' + (q' : ℤ) * ha'
    exact_mod_cast this
  have e1 : 2 ^ k * (2 ^ p) ^ b = (2 ^ p') ^ (a + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, i1]
  have e2 : 3 ^ e * (3 ^ q) ^ b = (3 ^ q') ^ (a + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, i2]
  have hA : (2 ^ p') ^ a ≤ (3 ^ q') ^ a := Nat.pow_le_pow_left hlow.le a
  have hC : (3 ^ q) ^ b ≤ (2 ^ p) ^ b := Nat.pow_le_pow_left hup.le b
  have key : 3 ^ q' * 2 ^ k * ((2 ^ p) ^ b * (3 ^ q) ^ b) ≤
      3 ^ e * 2 ^ p' * ((2 ^ p) ^ b * (3 ^ q) ^ b) := by
    calc 3 ^ q' * 2 ^ k * ((2 ^ p) ^ b * (3 ^ q) ^ b)
        = 3 ^ q' * (2 ^ k * (2 ^ p) ^ b) * (3 ^ q) ^ b := by ring
      _ = 3 ^ q' * 2 ^ p' * ((2 ^ p') ^ a * (3 ^ q) ^ b) := by rw [e1]; ring
      _ ≤ 3 ^ q' * 2 ^ p' * ((3 ^ q') ^ a * (2 ^ p) ^ b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hA hC)
      _ = (3 ^ q') ^ (a + 1) * 2 ^ p' * (2 ^ p) ^ b := by ring
      _ = 3 ^ e * 2 ^ p' * ((2 ^ p) ^ b * (3 ^ q) ^ b) := by rw [← e2]; ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- `ratio_ge` in logarithms: `k log 2 - e log 3 ≥ p log 2 - q log 3`. -/
theorem log_gap_ge {p q p' q' k e : ℕ} (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (hup : 3 ^ q < 2 ^ p) (he : 0 < e) (heQ : e < q + q') (h : 3 ^ e < 2 ^ k) :
    (p : ℝ) * Real.log 2 - q * Real.log 3 ≤ k * Real.log 2 - e * Real.log 3 := by
  have hR : (2 : ℝ) ^ p * 3 ^ e ≤ 2 ^ k * 3 ^ q := by
    exact_mod_cast ratio_ge hdet hlow hup he heQ h
  have := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at this
  simp only [Real.log_pow] at this
  linarith

/-- `ratio_le` in logarithms: `e log 3 - k log 2 ≥ q' log 3 - p' log 2`. -/
theorem log_gap_le {p q p' q' k e : ℕ} (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (hup : 3 ^ q < 2 ^ p) (he : 0 < e) (heQ : e < q + q') (h : 2 ^ k < 3 ^ e) :
    (q' : ℝ) * Real.log 3 - p' * Real.log 2 ≤ e * Real.log 3 - k * Real.log 2 := by
  have hR : (3 : ℝ) ^ q' * 2 ^ k ≤ 3 ^ e * 2 ^ p' := by
    exact_mod_cast ratio_le hdet hlow hup he heQ h
  have := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at this
  simp only [Real.log_pow] at this
  linarith

/-- The convergent of `log₂ 3` after those of `LogTwoThreeEnclosure`, from above. -/
theorem pow_upper_next : 3 ^ 4640282259296926456 < 2 ^ 7354673373747273033 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

/-- The next convergent of `log₂ 3` from below. -/
theorem pow_lower_next : 2 ^ 36143248623210700400 < 3 ^ 22803850947114245497 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

theorem logb_mul_log : Real.logb 2 3 * Real.log 2 = Real.log 3 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.logb, div_mul_cancel₀ _ h]

/-- For `e < 4640282259296926456`, a power `2^k` above `3^e` has
`k - e log₂ 3 > 1/4640282259296926456`. -/
theorem gap_above {k e : ℕ} (he : 0 < e) (heQ : e < 4640282259296926456) (h : 3 ^ e < 2 ^ k) :
    (1 : ℝ) / 4640282259296926456 < k - e * Real.logb 2 3 := by
  have hlog := log_gap_ge (p := 630118245525664765) (q := 397560349370386783)
    (p' := 6724555128221608268) (q' := 4242721909926539673) (by norm_num)
    LogTwoThreeEnclosure.pow_lower LogTwoThreeEnclosure.pow_upper he (by omega) h
  push_cast at hlog
  rw [← logb_mul_log] at hlog
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ((630118245525664765 : ℝ) - 397560349370386783 * Real.logb 2 3) * Real.log 2 ≤
      ((k : ℝ) - e * Real.logb 2 3) * Real.log 2 := by linarith
  have h2 := le_of_mul_le_mul_right h1 hL2
  have hup : Real.logb 2 3 < (7354673373747273033 : ℝ) / 4640282259296926456 := by
    exact_mod_cast LogTwoThreeEnclosure.logb_lt_div (by norm_num) pow_upper_next
  linarith

/-- For `e < 4640282259296926456`, a power `2^k` below `3^e` has
`e log₂ 3 - k > 4/22803850947114245497`. -/
theorem gap_below {k e : ℕ} (he : 0 < e) (heQ : e < 4640282259296926456) (h : 2 ^ k < 3 ^ e) :
    (4 : ℝ) / 22803850947114245497 < e * Real.logb 2 3 - k := by
  have hlog := log_gap_le (p := 630118245525664765) (q := 397560349370386783)
    (p' := 6724555128221608268) (q' := 4242721909926539673) (by norm_num)
    LogTwoThreeEnclosure.pow_lower LogTwoThreeEnclosure.pow_upper he (by omega) h
  push_cast at hlog
  rw [← logb_mul_log] at hlog
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ((4242721909926539673 : ℝ) * Real.logb 2 3 - 6724555128221608268) * Real.log 2 ≤
      ((e : ℝ) * Real.logb 2 3 - k) * Real.log 2 := by linarith
  have h2 := le_of_mul_le_mul_right h1 hL2
  have hlo : (36143248623210700400 : ℝ) / 22803850947114245497 < Real.logb 2 3 := by
    exact_mod_cast LogTwoThreeEnclosure.div_lt_logb (by norm_num) pow_lower_next
  linarith

theorem three_pow_ne_two_pow {k e : ℕ} (he : 0 < e) : 3 ^ e ≠ 2 ^ k := by
  intro h
  have h3 : 3 ^ e % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  cases k with
  | zero =>
    rw [pow_zero] at h
    have := Nat.one_lt_pow he.ne' (by norm_num : 1 < 3)
    omega
  | succ k =>
    rw [pow_succ] at h
    omega

/-- No multiple `e log₂ 3` with `0 < e < 4640282259296926456` is within
`4/22803850947114245497` of an integer. -/
theorem abs_gap (k : ℕ) {e : ℕ} (he : 0 < e) (heQ : e < 4640282259296926456) :
    (4 : ℝ) / 22803850947114245497 < |(k : ℝ) - e * Real.logb 2 3| := by
  rcases lt_trichotomy (3 ^ e) (2 ^ k) with h | h | h
  · have h1 := gap_above he heQ h
    have h2 : (4 : ℝ) / 22803850947114245497 < 1 / 4640282259296926456 := by norm_num
    exact lt_of_lt_of_le (h2.trans h1) (le_abs_self _)
  · exact absurd h (three_pow_ne_two_pow he)
  · have h1 := gap_below he heQ h
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- For `e < 4640282259296926456`, a power `2^k` above `3^e` exceeds it by at least
`3^e / 9280564518593852912`. -/
theorem pow_gap_above {k e : ℕ} (he : 0 < e) (heQ : e < 4640282259296926456)
    (h : 3 ^ e < 2 ^ k) : 3 ^ e * 9280564518593852913 ≤ 2 ^ k * 9280564518593852912 := by
  have hg := gap_above he heQ h
  have hL2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hm : (1 : ℝ) / 4640282259296926456 * (1 / 2) <
      ((k : ℝ) - e * Real.logb 2 3) * Real.log 2 :=
    mul_lt_mul'' hg hL2 (by norm_num) (by norm_num)
  have hd : (1 : ℝ) / 9280564518593852912 < k * Real.log 2 - e * Real.log 3 := by
    rw [← logb_mul_log]
    linarith
  have hexp : Real.exp (k * Real.log 2 - e * Real.log 3) = (2 : ℝ) ^ k / 3 ^ e := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have h1 := Real.add_one_le_exp ((k : ℝ) * Real.log 2 - e * Real.log 3)
  have h3 : (0 : ℝ) < 3 ^ e := by positivity
  rw [hexp, le_div_iff₀ h3] at h1
  have h4 := mul_pos (sub_pos.mpr hd) h3
  have : (3 : ℝ) ^ e * 9280564518593852913 ≤ 2 ^ k * 9280564518593852912 := by linarith
  exact_mod_cast this

/-- For `e < 4640282259296926456`, a power `3^e` above `2^k` exceeds it by more than
`2^k / 11401925473557122749`. -/
theorem pow_gap_below {k e : ℕ} (he : 0 < e) (heQ : e < 4640282259296926456)
    (h : 2 ^ k < 3 ^ e) : 2 ^ k * 22803850947114245499 ≤ 3 ^ e * 22803850947114245497 := by
  have hg := gap_below he heQ h
  have hL2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hm : (4 : ℝ) / 22803850947114245497 * (1 / 2) <
      ((e : ℝ) * Real.logb 2 3 - k) * Real.log 2 :=
    mul_lt_mul'' hg hL2 (by norm_num) (by norm_num)
  have hd : (2 : ℝ) / 22803850947114245497 < e * Real.log 3 - k * Real.log 2 := by
    rw [← logb_mul_log]
    linarith
  have hexp : Real.exp (e * Real.log 3 - k * Real.log 2) = (3 : ℝ) ^ e / 2 ^ k := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have h1 := Real.add_one_le_exp ((e : ℝ) * Real.log 3 - k * Real.log 2)
  have h3 : (0 : ℝ) < 2 ^ k := by positivity
  rw [hexp, le_div_iff₀ h3] at h1
  have h4 := mul_pos (sub_pos.mpr hd) h3
  have : (2 : ℝ) ^ k * 22803850947114245499 ≤ 3 ^ e * 22803850947114245497 := by linarith
  exact_mod_cast this

end CollatzConjecture.LogTwoThreeGap
