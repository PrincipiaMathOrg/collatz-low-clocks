import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# A synchronized tower-scale meeting forces an exponent tie

Staged slice for lean-17fa81c2cbce (source note n-d07d756e16).

For positive `V ≥ 3 ^ d * U` with `d > 0`, a synchronized meeting
`shortcutStep^[i] V = shortcutStep^[i] U ≥ n` at a clock `i ≤ J` whose
endpoint is at tower scale `n ≥ (J + 2) * 2 ^ J` forces an exponent tie
`d + shortcutOddCount l V = shortcutOddCount l U` at some `l ≤ i`.

Proof: put `y = x + 1`.  An odd shortcut step multiplies `y` by exactly
`3 / 2`; an even step sends `y` to `(y + 1) / 2`.  Hence, with `s` the
odd count, `3 ^ s * (x + 1) ≤ 2 ^ i * (T^[i] x + 1)`, and if every
intermediate `T^[j] x + 1` is at least `Y` then also
`2 ^ i * (T^[i] x + 1) ≤ 3 ^ s * (x + 1) * (1 + 1 / Y) ^ i`.
The tower-scale endpoint forces every intermediate value on the `U`
orbit to be at least `Y = (J + 2) * (4 / 3) ^ J`, for which
`(1 + 1 / Y) ^ J ≤ 3 / 2`.  If there were no tie, the integer
`d + shortcutOddCount l V - shortcutOddCount l U`, which starts at
`d > 0` and drops by at most one per step, would still be at least
one at `l = i`; comparing the two bounds then gives `U < 1`.

The combination with the first-tie counting bound on the tower grid
(the separate first-tie part) is not proved here.
-/

namespace CollatzConjecture.TowerMeetingTie

/-- One step on `y = x + 1`: odd steps multiply by `3 / 2` exactly. -/
theorem step_add_one_of_not_even {x : ℕ} (hx : ¬ Even x) :
    (shortcutStep x : ℝ) + 1 = 3 / 2 * (x + 1) := by
  have h := two_mul_shortcutStep_of_mod_two_eq_one (Nat.not_even_iff.mp hx)
  have h' : (2 : ℝ) * shortcutStep x = 3 * x + 1 := by exact_mod_cast h
  linarith

/-- One step on `y = x + 1`: even steps send `y` to `(y + 1) / 2`. -/
theorem step_add_one_of_even {x : ℕ} (hx : Even x) :
    (shortcutStep x : ℝ) + 1 = (x + 2) / 2 := by
  have h := two_mul_shortcutStep_of_mod_two_eq_zero (Nat.even_iff.mp hx)
  have h' : (2 : ℝ) * shortcutStep x = x := by exact_mod_cast h
  linarith

/-- Every step multiplies `y = x + 1` by at most `3 / 2`. -/
theorem step_add_one_le (x : ℕ) :
    (shortcutStep x : ℝ) + 1 ≤ 3 / 2 * (x + 1) := by
  by_cases hx : Even x
  · rw [step_add_one_of_even hx]
    have : (0 : ℝ) ≤ x := by positivity
    linarith
  · rw [step_add_one_of_not_even hx]

/-- Growth bound along an orbit segment. -/
theorem iterate_add_one_le (k z : ℕ) :
    (shortcutStep^[k] z : ℝ) + 1 ≤ (3 / 2) ^ k * (z + 1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
      have h1 : (shortcutStep^[k + 1] z : ℝ) + 1
          ≤ 3 / 2 * ((shortcutStep^[k] z : ℝ) + 1) := by
        rw [Function.iterate_succ_apply']
        exact step_add_one_le _
      calc (shortcutStep^[k + 1] z : ℝ) + 1
          ≤ 3 / 2 * ((shortcutStep^[k] z : ℝ) + 1) := h1
        _ ≤ 3 / 2 * ((3 / 2) ^ k * (z + 1)) := by
            apply mul_le_mul_of_nonneg_left (ih z) (by norm_num)
        _ = (3 / 2) ^ (k + 1) * (z + 1) := by ring

/-- Lower slope bound: `3 ^ s * (x + 1) ≤ 2 ^ i * (T^[i] x + 1)`. -/
theorem lower_slope (i x : ℕ) :
    (3 : ℝ) ^ shortcutOddCount i x * (x + 1)
      ≤ 2 ^ i * (shortcutStep^[i] x + 1) := by
  induction i generalizing x with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
      have hcount : shortcutOddCount (i + 1) x
          = shortcutOddCount i (shortcutStep x)
            + (if Even x then 0 else 1) := by
        simp [shortcutOddCount]
      have hiter : shortcutStep^[i + 1] x
          = shortcutStep^[i] (shortcutStep x) := by
        rw [Function.iterate_succ_apply]
      by_cases hx : Even x
      · rw [hcount, if_pos hx, add_zero, hiter]
        have hstep : (x : ℝ) + 1 ≤ 2 * ((shortcutStep x : ℝ) + 1) := by
          rw [step_add_one_of_even hx]
          have : (0 : ℝ) ≤ x := by positivity
          linarith
        calc (3 : ℝ) ^ shortcutOddCount i (shortcutStep x) * (x + 1)
            ≤ (3 : ℝ) ^ shortcutOddCount i (shortcutStep x)
                * (2 * ((shortcutStep x : ℝ) + 1)) := by
              apply mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 2 * ((3 : ℝ) ^ shortcutOddCount i (shortcutStep x)
                * ((shortcutStep x : ℝ) + 1)) := by ring
          _ ≤ 2 * (2 ^ i * (shortcutStep^[i] (shortcutStep x) + 1)) := by
              apply mul_le_mul_of_nonneg_left (ih (x := shortcutStep x))
                (by norm_num)
          _ = 2 ^ (i + 1) * (shortcutStep^[i] (shortcutStep x) + 1) := by
              ring
      · rw [hcount, if_neg hx, hiter]
        have hstep : (shortcutStep x : ℝ) + 1 = 3 / 2 * (x + 1) :=
          step_add_one_of_not_even hx
        calc (3 : ℝ) ^ (shortcutOddCount i (shortcutStep x) + 1) * (x + 1)
            = 2 * ((3 : ℝ) ^ shortcutOddCount i (shortcutStep x)
                * ((shortcutStep x : ℝ) + 1)) := by
              rw [hstep, pow_succ]
              ring
          _ ≤ 2 * (2 ^ i * (shortcutStep^[i] (shortcutStep x) + 1)) := by
              apply mul_le_mul_of_nonneg_left (ih (x := shortcutStep x))
                (by norm_num)
          _ = 2 ^ (i + 1) * (shortcutStep^[i] (shortcutStep x) + 1) := by
              ring

/-- Upper slope bound with the even-step correction factor, assuming
every intermediate `T^[j] x + 1` (for `j < i`) is at least `Y > 0`. -/
theorem upper_slope {Y : ℝ} (hY : 0 < Y) (i x : ℕ)
    (hmin : ∀ j < i, Y ≤ (shortcutStep^[j] x : ℝ) + 1) :
    2 ^ i * (shortcutStep^[i] x + 1)
      ≤ (3 : ℝ) ^ shortcutOddCount i x * (x + 1) * (1 + 1 / Y) ^ i := by
  induction i generalizing x with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
      have hcount : shortcutOddCount (i + 1) x
          = shortcutOddCount i (shortcutStep x)
            + (if Even x then 0 else 1) := by
        simp [shortcutOddCount]
      have hiter : shortcutStep^[i + 1] x
          = shortcutStep^[i] (shortcutStep x) := by
        rw [Function.iterate_succ_apply]
      have hmin' : ∀ j < i, Y ≤ (shortcutStep^[j] (shortcutStep x) : ℝ) + 1 := by
        intro j hj
        have h := hmin (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at h
      have hfac : (1 : ℝ) ≤ 1 + 1 / Y := by
        have : 0 ≤ 1 / Y := by positivity
        linarith
      by_cases hx : Even x
      · rw [hcount, if_pos hx, add_zero, hiter]
        have hxY : Y ≤ (x : ℝ) + 1 := by
          have h := hmin 0 (by omega)
          simpa using h
        have hstep : (shortcutStep x : ℝ) + 1 = (x + 2) / 2 :=
          step_add_one_of_even hx
        calc 2 ^ (i + 1) * (shortcutStep^[i] (shortcutStep x) + 1 : ℝ)
            = 2 * (2 ^ i * (shortcutStep^[i] (shortcutStep x) + 1)) := by
              ring
          _ ≤ 2 * ((3 : ℝ) ^ shortcutOddCount i (shortcutStep x)
                * ((shortcutStep x : ℝ) + 1) * (1 + 1 / Y) ^ i) := by
              apply mul_le_mul_of_nonneg_left (ih (x := shortcutStep x) hmin')
                (by norm_num)
          _ = (3 : ℝ) ^ shortcutOddCount i (shortcutStep x)
                * (x + 2) * (1 + 1 / Y) ^ i := by
              rw [hstep]; ring
          _ ≤ (3 : ℝ) ^ shortcutOddCount i (shortcutStep x)
                * ((x + 1) * (1 + 1 / Y)) * (1 + 1 / Y) ^ i := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have h1 : (x : ℝ) + 2 ≤ (x + 1) * (1 + 1 / Y) := by
                rw [mul_add, mul_one]
                have h2 : (1 : ℝ) ≤ (x + 1) / Y := by
                  rw [le_div_iff₀ hY]
                  linarith [hxY]
                have h3 : (x : ℝ) + 1 ≤ (x + 1) * (1 / Y) + (x + 1) := by
                  have : (0 : ℝ) ≤ (x + 1) * (1 / Y) := by positivity
                  linarith
                have h4 : (1 : ℝ) ≤ (x + 1) * (1 / Y) := by
                  rw [mul_one_div, le_div_iff₀ hY]
                  linarith [hxY]
                linarith
              linarith [h1]
          _ = (3 : ℝ) ^ shortcutOddCount i (shortcutStep x) * (x + 1)
                * (1 + 1 / Y) ^ (i + 1) := by
              rw [pow_succ]; ring
      · rw [hcount, if_neg hx, hiter]
        have hstep : (shortcutStep x : ℝ) + 1 = 3 / 2 * (x + 1) :=
          step_add_one_of_not_even hx
        calc 2 ^ (i + 1) * (shortcutStep^[i] (shortcutStep x) + 1 : ℝ)
            = 2 * (2 ^ i * (shortcutStep^[i] (shortcutStep x) + 1)) := by
              ring
          _ ≤ 2 * ((3 : ℝ) ^ shortcutOddCount i (shortcutStep x)
                * ((shortcutStep x : ℝ) + 1) * (1 + 1 / Y) ^ i) := by
              apply mul_le_mul_of_nonneg_left (ih (x := shortcutStep x) hmin')
                (by norm_num)
          _ = (3 : ℝ) ^ (shortcutOddCount i (shortcutStep x) + 1) * (x + 1)
                * (1 + 1 / Y) ^ i := by
              rw [hstep, pow_succ]; ring
          _ ≤ (3 : ℝ) ^ (shortcutOddCount i (shortcutStep x) + 1) * (x + 1)
                * (1 + 1 / Y) ^ (i + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [pow_succ]
              have hpos : (0 : ℝ) ≤ (1 + 1 / Y) ^ i := by positivity
              nlinarith [hfac, hpos]

/-- The correction factor at tower scale is at most `3 / 2`. -/
theorem factor_le (J : ℕ) :
    (1 + 1 / ((J + 2 : ℝ) * (4 / 3) ^ J)) ^ J ≤ 3 / 2 := by
  set Y : ℝ := (J + 2) * (4 / 3) ^ J with hYdef
  have h43 : (1 : ℝ) ≤ (4 / 3) ^ J := one_le_pow₀ (by norm_num)
  have hY2 : (2 : ℝ) ≤ Y := by
    rw [hYdef]
    have hJ : (2 : ℝ) ≤ J + 2 := by
      have : (0 : ℝ) ≤ J := by positivity
      linarith
    nlinarith [h43, hJ]
  have hY : 0 < Y := by linarith
  -- `3 * J ≤ Y`, via Bernoulli `(4/3)^J ≥ 1 + J/3`.
  have hbern : 1 + J * (1 / 3 : ℝ) ≤ (4 / 3) ^ J := by
    have h := one_add_mul_le_pow (a := (1 / 3 : ℝ)) (by norm_num) J
    have heq : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    rwa [heq] at h
  have h3J : 3 * (J : ℝ) ≤ Y := by
    rw [hYdef]
    have hJ : (0 : ℝ) ≤ J := by positivity
    have hmul : (J + 2 : ℝ) * (1 + J * (1 / 3)) ≤ (J + 2) * (4 / 3) ^ J := by
      apply mul_le_mul_of_nonneg_left hbern (by positivity)
    nlinarith [hmul, hJ, sq_nonneg ((J : ℝ) - 2)]
  -- Bernoulli for `(1 - 1/Y)^J ≥ 1 - J/Y ≥ 2/3`.
  have hbern2 : 1 + J * (-(1 / Y)) ≤ (1 + -(1 / Y)) ^ J :=
    one_add_mul_le_pow (by
      have : 1 / Y ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num) hY2
      linarith) J
  have hJY : (J : ℝ) / Y ≤ 1 / 3 := by
    rw [div_le_iff₀ hY]
    linarith [h3J]
  have hlow : (2 : ℝ) / 3 ≤ (1 - 1 / Y) ^ J := by
    have heq : (1 : ℝ) + -(1 / Y) = 1 - 1 / Y := by ring
    rw [heq] at hbern2
    have : (1 : ℝ) + J * (-(1 / Y)) = 1 - J / Y := by ring
    rw [this] at hbern2
    linarith [hbern2, hJY]
  -- `(1 + 1/Y)^J * (1 - 1/Y)^J = (1 - 1/Y^2)^J ≤ 1`.
  have hprod : (1 + 1 / Y) ^ J * (1 - 1 / Y) ^ J ≤ 1 := by
    rw [← mul_pow]
    have hbase : (1 + 1 / Y) * (1 - 1 / Y) = 1 - 1 / Y ^ 2 := by
      field_simp
      ring
    rw [hbase]
    apply pow_le_one₀
    · have h1 : 1 / Y ^ 2 ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith [hY2]
      linarith
    · have : (0 : ℝ) ≤ 1 / Y ^ 2 := by positivity
      linarith
  have hpos : (0 : ℝ) < (1 - 1 / Y) ^ J := by linarith [hlow]
  have hA : (0 : ℝ) ≤ (1 + 1 / Y) ^ J := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlow hA
  nlinarith [hprod, hmul]


/-- Odd count increments by the parity of the last departure. -/
theorem count_succ_end (i x : ℕ) :
    shortcutOddCount (i + 1) x
      = shortcutOddCount i x
        + (if Even (shortcutStep^[i] x) then 0 else 1) := by
  induction i generalizing x with
  | zero =>
      simp only [shortcutOddCount, Function.iterate_zero_apply, zero_add]
      rfl
  | succ i ih =>
      have h1 : shortcutOddCount (i + 1 + 1) x
          = shortcutOddCount (i + 1) (shortcutStep x)
            + (if Even x then 0 else 1) := by
        simp [shortcutOddCount]
      have h2 : shortcutOddCount (i + 1) x
          = shortcutOddCount i (shortcutStep x)
            + (if Even x then 0 else 1) := by
        simp [shortcutOddCount]
      rw [h1, ih (x := shortcutStep x), h2]
      have hiter : shortcutStep^[i + 1] x
          = shortcutStep^[i] (shortcutStep x) := by
        rw [Function.iterate_succ_apply]
      rw [hiter]
      omega

/-- Either an exponent tie occurs by clock `i`, or the exponent gap
`d + shortcutOddCount i V - shortcutOddCount i U` is still at least one. -/
theorem tie_or_gap (d i V U : ℕ) (hd : 0 < d) :
    (∃ l ≤ i, d + shortcutOddCount l V = shortcutOddCount l U)
      ∨ 1 ≤ (d : ℤ) + shortcutOddCount i V - shortcutOddCount i U := by
  induction i with
  | zero =>
      right
      simp [shortcutOddCount]
      omega
  | succ i ih =>
      rcases ih with ⟨l, hl, htie⟩ | hgap
      · left
        exact ⟨l, by omega, htie⟩
      · have hstep : ∀ x : ℕ, shortcutOddCount (i + 1) x
            = shortcutOddCount i x
              + (if Even (shortcutStep^[i] x) then 0 else 1) :=
          fun x => count_succ_end i x
        rw [hstep V, hstep U]
        by_cases hV : Even (shortcutStep^[i] V) <;> by_cases hU : Even (shortcutStep^[i] U)
        · rw [if_pos hV, if_pos hU]
          right
          push_cast
          linarith [hgap]
        · rw [if_pos hV, if_neg hU]
          by_cases hzero : (d : ℤ) + shortcutOddCount i V
              - shortcutOddCount i U = 1
          · left
            refine ⟨i + 1, le_refl _, ?_⟩
            have : (d : ℤ) + shortcutOddCount i V
                = shortcutOddCount i U + 1 := by linarith [hzero]
            have hnat : d + shortcutOddCount i V = shortcutOddCount i U + 1 := by
              exact_mod_cast this
            rw [hstep V, hstep U, if_pos hV, if_neg hU]
            omega
          · right
            push_cast
            omega
        · rw [if_neg hV, if_pos hU]
          right
          push_cast
          linarith [hgap]
        · rw [if_neg hV, if_neg hU]
          right
          push_cast
          linarith [hgap]

/-- **Meeting forces a tie at tower scale.**  Positive `V ≥ 3 ^ d * U`
with `d > 0` meeting synchronously at clock `i ≤ J` at an endpoint
`≥ n ≥ (J + 2) * 2 ^ J` have `d + shortcutOddCount l V =
shortcutOddCount l U` for some `l ≤ i`. -/
theorem exists_tie_of_meeting {V U d i J n : ℕ}
    (hU : 0 < U) (hd : 0 < d) (hVU : 3 ^ d * U ≤ V) (hiJ : i ≤ J)
    (hmeet : shortcutStep^[i] V = shortcutStep^[i] U)
    (hend : n ≤ shortcutStep^[i] U) (hn : (J + 2) * 2 ^ J ≤ n) :
    ∃ l ≤ i, d + shortcutOddCount l V = shortcutOddCount l U := by
  rcases tie_or_gap d i V U hd with htie | hgap
  · exact htie
  · exfalso
    set E := shortcutStep^[i] U with hEdef
    set Y : ℝ := (J + 2) * (4 / 3) ^ J with hYdef
    have h43 : (1 : ℝ) ≤ (4 / 3) ^ J := one_le_pow₀ (by norm_num)
    have hY : 0 < Y := by
      rw [hYdef]
      positivity
    -- Every intermediate value on the `U` orbit is at least `Y`.
    have hmin : ∀ j < i, Y ≤ (shortcutStep^[j] U : ℝ) + 1 := by
      intro j hj
      have htail : shortcutStep^[i] U
          = shortcutStep^[i - j] (shortcutStep^[j] U) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : j ≤ i)]
        rw [Function.iterate_add_apply]
      have hgrow := iterate_add_one_le (i - j) (shortcutStep^[j] U)
      rw [← htail] at hgrow
      have hE : ((J + 2 : ℝ) * 2 ^ J) < E + 1 := by
        have h1 : (J + 2) * 2 ^ J ≤ E := le_trans hn hend
        have h2 : ((J + 2) * 2 ^ J : ℕ) < E + 1 := by omega
        exact_mod_cast h2
      have hpow : (3 / 2 : ℝ) ^ (i - j) ≤ (3 / 2) ^ J :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℝ) ≤ (shortcutStep^[j] U : ℝ) + 1 := by positivity
      have hchain : (J + 2 : ℝ) * 2 ^ J
          < (3 / 2) ^ J * ((shortcutStep^[j] U : ℝ) + 1) :=
        lt_of_lt_of_le hE (le_trans hgrow
          (mul_le_mul_of_nonneg_right hpow hpos))
      have hdiv : (J + 2 : ℝ) * 2 ^ J / (3 / 2) ^ J
          < (shortcutStep^[j] U : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [hchain]
      have heq : (J + 2 : ℝ) * 2 ^ J / (3 / 2) ^ J = Y := by
        rw [hYdef, mul_div_assoc, ← div_pow]
        norm_num
      rw [heq] at hdiv
      exact le_of_lt hdiv
    have hlower := lower_slope i V
    have hupper := upper_slope hY i U hmin
    rw [hmeet] at hlower
    have hfac : (1 + 1 / Y) ^ i ≤ 3 / 2 :=
      le_trans (pow_le_pow_right₀ (by
        have : (0 : ℝ) ≤ 1 / Y := by positivity
        linarith) hiJ) (factor_le J)
    have hUpos : (0 : ℝ) < U := by exact_mod_cast hU
    have hsU : (0 : ℝ) < (3 : ℝ) ^ shortcutOddCount i U := by positivity
    -- Upper bound in terms of `U`.
    have hupper' : 2 ^ i * ((shortcutStep^[i] U : ℝ) + 1)
        ≤ (3 : ℝ) ^ shortcutOddCount i U * (U + 1) * (3 / 2) := by
      apply le_trans hupper
      apply mul_le_mul_of_nonneg_left hfac (by positivity)
    -- Lower bound in terms of `U`, using `V ≥ 3 ^ d * U` and the gap.
    have hgap' : shortcutOddCount i U + 1 ≤ d + shortcutOddCount i V := by
      have h : (shortcutOddCount i U : ℤ) + 1
          ≤ d + shortcutOddCount i V := by linarith [hgap]
      exact_mod_cast h
    have hlower' : (3 : ℝ) ^ (shortcutOddCount i U + 1) * U
        < 2 ^ i * ((shortcutStep^[i] U : ℝ) + 1) := by
      have hV : (3 : ℝ) ^ d * U < V + 1 := by
        have h1 : 3 ^ d * U < V + 1 := by omega
        have h2 : ((3 ^ d * U : ℕ) : ℝ) < V + 1 := by exact_mod_cast h1
        push_cast at h2
        linarith [h2]
      calc (3 : ℝ) ^ (shortcutOddCount i U + 1) * U
          ≤ (3 : ℝ) ^ (d + shortcutOddCount i V) * U := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hUpos)
            apply pow_le_pow_right₀ (by norm_num) hgap'
        _ = (3 : ℝ) ^ shortcutOddCount i V * ((3 : ℝ) ^ d * U) := by
            rw [pow_add]; ring
        _ < (3 : ℝ) ^ shortcutOddCount i V * (V + 1) := by
            apply mul_lt_mul_of_pos_left hV (by positivity)
        _ ≤ 2 ^ i * ((shortcutStep^[i] U : ℝ) + 1) := hlower
    -- Combine: `3 * 3^sU * U < (3/2) * 3^sU * (U + 1)`, so `U < 1`.
    have hcomb : (3 : ℝ) ^ (shortcutOddCount i U + 1) * U
        < (3 : ℝ) ^ shortcutOddCount i U * (U + 1) * (3 / 2) :=
      lt_of_lt_of_le hlower' hupper'
    rw [pow_succ] at hcomb
    have hU1 : (U : ℝ) < 1 := by
      have h := lt_of_mul_lt_mul_left (by
        calc (3 : ℝ) ^ shortcutOddCount i U * (3 * U)
            = (3 : ℝ) ^ shortcutOddCount i U * 3 * U := by ring
          _ < (3 : ℝ) ^ shortcutOddCount i U * (U + 1) * (3 / 2) := hcomb
          _ = (3 : ℝ) ^ shortcutOddCount i U * ((U + 1) * (3 / 2)) := by ring)
        (le_of_lt hsU)
      linarith [h]
    have : (1 : ℝ) ≤ U := by exact_mod_cast hU
    linarith

end CollatzConjecture.TowerMeetingTie

#print axioms CollatzConjecture.TowerMeetingTie.exists_tie_of_meeting
