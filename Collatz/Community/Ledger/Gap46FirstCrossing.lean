import Mathlib

/-!
# Gap46 first-crossing cap step and crossing bound (abstract)

Abstract formalization of the Gap46 crossing dichotomy from note
n-00f46ca41a.  `S O m = sum_{i=1}^m 2^(i-1) * (2/3)^(O i)` is defined
recursively.  The gap-parity estimate `|S O m - 8| >= (1/3)^(O m)` and
the terminal value `S O 46 = 8 + eps` with `0 < eps <= 10 * (2/3)^c`
are explicit hypotheses; no decoder identification is assumed.

Connection to Collatz: this is the abstract crossing step feeding the
PowerHeightReduction S-cover Below chain toward `noDivergentOrbit` and
`noNontrivialCycle`; the decoder identification, regime-B finite bound,
both Row314 callbacks and ChartAsk remain open.  Collatz is not proved
or claimed close.
-/

namespace Gap46FirstCrossing

/-- Partial sums `S O m = sum_{i=1}^m 2^(i-1) * (2/3)^(O i)`, recursively. -/
def S (O : ℕ → ℕ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => S O m + 2 ^ m * (2 / 3) ^ (O (m + 1))

theorem S_succ (O : ℕ → ℕ) (m : ℕ) :
    S O (m + 1) = S O m + 2 ^ m * (2 / 3) ^ (O (m + 1)) := rfl

/-- Partial sums are monotone in the number of terms. -/
theorem S_le_of_le (O : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : S O m ≤ S O n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
      refine le_trans ih ?_
      rw [S_succ]
      exact le_add_of_nonneg_right (by positivity)

/-- Tail bound: terms after `m` are controlled by the first tail
exponent `O (m + 1)`, using monotonicity of `O`. -/
theorem S_add_le (O : ℕ → ℕ) (hO : Monotone O) (m k : ℕ) :
    S O (m + k) ≤ S O m + (2 / 3) ^ (O (m + 1)) * (2 ^ (m + k) - 2 ^ m) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : m + (k + 1) = (m + k) + 1 := by ring
      rw [hstep, S_succ]
      have hexp : O (m + 1) ≤ O (m + k + 1) := hO (by omega)
      have hpow : (2 / 3 : ℚ) ^ (O (m + k + 1)) ≤ (2 / 3) ^ (O (m + 1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      have hterm : (2 : ℚ) ^ (m + k) * (2 / 3) ^ (O (m + k + 1))
          ≤ 2 ^ (m + k) * (2 / 3) ^ (O (m + 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have hgoal : S O m + (2 / 3) ^ (O (m + 1)) * (2 ^ (m + k + 1) - 2 ^ m)
          = (S O m + (2 / 3) ^ (O (m + 1)) * (2 ^ (m + k) - 2 ^ m))
            + 2 ^ (m + k) * (2 / 3) ^ (O (m + 1)) := by
        rw [pow_succ]
        ring
      rw [hgoal]
      exact add_le_add ih hterm

/-- Cap step: if `S O m < 8` for `m < 46`, the next exponent cannot be
too large: `(3/2)^(O (m+1)) < 2^46 * 3^(O m)`. -/
theorem cap_step (O : ℕ → ℕ) (hO : Monotone O)
    (hgap : ∀ m : ℕ, (1 / 3 : ℚ) ^ (O m) ≤ |S O m - 8|)
    {eps : ℚ} (heps : 0 < eps) (h46 : S O 46 = 8 + eps)
    {m : ℕ} (hm : m < 46) (hSm : S O m < 8) :
    (3 / 2 : ℚ) ^ (O (m + 1)) < 2 ^ 46 * 3 ^ (O m) := by
  have hgapm : (1 / 3 : ℚ) ^ (O m) ≤ 8 - S O m := by
    have h := hgap m
    rw [abs_of_neg (by linarith : S O m - 8 < 0)] at h
    linarith
  have htail := S_add_le O hO m (46 - m)
  rw [Nat.add_sub_cancel' (le_of_lt hm), h46] at htail
  have hlt : (1 / 3 : ℚ) ^ (O m) < 2 ^ 46 * (2 / 3) ^ (O (m + 1)) := by
    have hpos : (0 : ℚ) < (2 / 3) ^ (O (m + 1)) * 2 ^ m := by positivity
    have hsub : (2 / 3 : ℚ) ^ (O (m + 1)) * (2 ^ 46 - 2 ^ m)
        < 2 ^ 46 * (2 / 3) ^ (O (m + 1)) := by
      have : (2 / 3 : ℚ) ^ (O (m + 1)) * (2 ^ 46 - 2 ^ m)
          = 2 ^ 46 * (2 / 3) ^ (O (m + 1)) - (2 / 3) ^ (O (m + 1)) * 2 ^ m := by ring
      rw [this]
      linarith
    linarith
  -- Convert `(1/3)^a < 2^46 * (2/3)^b` to `(3/2)^b < 2^46 * 3^a`.
  rw [div_pow, one_pow, div_pow] at hlt
  rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℚ) < 2 ^ (O (m + 1)))]
  have hmul := mul_lt_mul_of_pos_right hlt
    (show (0 : ℚ) < 3 ^ (O m) * 3 ^ (O (m + 1)) by positivity)
  have e1 : 1 / (3 : ℚ) ^ (O m) * ((3 : ℚ) ^ (O m) * (3 : ℚ) ^ (O (m + 1)))
      = (3 : ℚ) ^ (O (m + 1)) := by
    calc 1 / (3 : ℚ) ^ (O m) * ((3 : ℚ) ^ (O m) * (3 : ℚ) ^ (O (m + 1)))
        = (1 / (3 : ℚ) ^ (O m) * (3 : ℚ) ^ (O m)) * (3 : ℚ) ^ (O (m + 1)) := by ring
      _ = (3 : ℚ) ^ (O (m + 1)) := by
          rw [one_div_mul_cancel (by positivity : (3 : ℚ) ^ (O m) ≠ 0), one_mul]
  have e2 : (2 : ℚ) ^ 46 * ((2 : ℚ) ^ (O (m + 1)) / (3 : ℚ) ^ (O (m + 1)))
        * ((3 : ℚ) ^ (O m) * (3 : ℚ) ^ (O (m + 1)))
      = (2 : ℚ) ^ 46 * (3 : ℚ) ^ (O m) * (2 : ℚ) ^ (O (m + 1)) := by
    field_simp [(by positivity : (3 : ℚ) ^ (O (m + 1)) ≠ 0)]
  rw [e1, e2] at hmul
  exact hmul

/-- Crossing bound: if `S O m > 8` for `m < 46`, then
`(1/3)^(O m) <= 10 * (2/3)^c`.  First-crossing minimality is not
needed; the bound holds at every crossing index. -/
theorem crossing_bound (O : ℕ → ℕ)
    (hgap : ∀ m : ℕ, (1 / 3 : ℚ) ^ (O m) ≤ |S O m - 8|)
    {eps : ℚ} {c : ℕ} (h46 : S O 46 = 8 + eps)
    (heps : eps ≤ 10 * (2 / 3 : ℚ) ^ c)
    {m : ℕ} (hm : m < 46) (hSm : 8 < S O m) :
    (1 / 3 : ℚ) ^ (O m) ≤ 10 * (2 / 3) ^ c := by
  have hle : S O m ≤ S O 46 := S_le_of_le O (le_of_lt hm)
  have hgapm : (1 / 3 : ℚ) ^ (O m) ≤ S O m - 8 := by
    have h := hgap m
    rw [abs_of_pos (by linarith : 0 < S O m - 8)] at h
    exact h
  rw [h46] at hle
  linarith

/-- Numeric consequence: a crossing with `c >= 256` forces
`O m >= 93`, via the exact integer inequality `10 * 2^256 < 3^164`. -/
theorem crossing_O_ge_93 (O : ℕ → ℕ)
    (hgap : ∀ m : ℕ, (1 / 3 : ℚ) ^ (O m) ≤ |S O m - 8|)
    {eps : ℚ} {c : ℕ} (h46 : S O 46 = 8 + eps)
    (heps : eps ≤ 10 * (2 / 3 : ℚ) ^ c)
    {m : ℕ} (hm : m < 46) (hSm : 8 < S O m) (hc : 256 ≤ c) :
    93 ≤ O m := by
  have hbound := crossing_bound O hgap h46 heps hm hSm
  by_contra hlt
  push Not at hlt
  have h1 : (1 / 3 : ℚ) ^ 92 ≤ (1 / 3) ^ (O m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (10 : ℚ) * (2 / 3) ^ c ≤ 10 * (2 / 3) ^ 256 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  have h3 : (10 : ℚ) * (2 / 3) ^ 256 < (1 / 3) ^ 92 := by
    norm_num [div_pow]
  linarith

/-- Packaged Gap46 crossing dichotomy under the stated hypotheses,
including `O 1 = 0`. -/
theorem gap46_crossing (O : ℕ → ℕ) (hO : Monotone O) (_hO1 : O 1 = 0)
    (hgap : ∀ m : ℕ, (1 / 3 : ℚ) ^ (O m) ≤ |S O m - 8|)
    {eps : ℚ} {c : ℕ} (heps0 : 0 < eps) (h46 : S O 46 = 8 + eps)
    (heps : eps ≤ 10 * (2 / 3 : ℚ) ^ c) :
    (∀ m : ℕ, m < 46 → S O m < 8 →
      (3 / 2 : ℚ) ^ (O (m + 1)) < 2 ^ 46 * 3 ^ (O m)) ∧
    (∀ m : ℕ, m < 46 → 8 < S O m →
      (1 / 3 : ℚ) ^ (O m) ≤ 10 * (2 / 3) ^ c) ∧
    (∀ m : ℕ, m < 46 → 8 < S O m → 256 ≤ c → 93 ≤ O m) := by
  exact ⟨fun m hm hSm => cap_step O hO hgap heps0 h46 hm hSm,
    fun m hm hSm => crossing_bound O hgap h46 heps hm hSm,
    fun m hm hSm hc => crossing_O_ge_93 O hgap h46 heps hm hSm hc⟩

end Gap46FirstCrossing
