import Mathlib

/-! Quantitative V-metric beat ratios (companion to landed
VMetricDominance lean-e534da77af2e + VMetricAlive14
lean-d0c88a20c109; source thinking-k n-8aab75f56f).

Exact stage equations as in VMetricDominance:
(0,1): 2V-1 = 3^r1*u1, V01 = 2^r1*u1;
(0,3): 8V-7 = 3^r3*u3, V03 = 2^r3*u3;
(1,2): 2V-1 = 3^q2*u2, V12 = 2^(q2+1)*u2;
(1,4): 8V-5 = 3^q4*u4, V14 = 2^(q4+1)*u4.
A beat (dr >= 4) saves a definite fraction: 81*V03 < 64*V01
and 81*V14 < 64*V12, since (8V-7) < 4*(2V-1) and
(8V-5) < 4*(2V-1) while (2/3)^4 = 16/81.
Conversely dr <= 3 loses at most a definite factor:
27*V03 >= 8*V01 (as 8V-7 >= 2V-1 for V >= 1) and
9*V14 >= 8*V12 (as 8V-5 >= 3*(2V-1) for V >= 1).
Below / cap / word-dominance NOT claimed; this quantifies the
V-pricing slice serving b3ba / think-0f73d2979b15 excursion
completeness toward a068 Path / S-cover. No axioms, no sorry.
Draft lean-a 2026-12-18. -/

namespace VMetricRatio

theorem pow_two_thirds_le_one (k : ℕ) : (2 / 3 : ℚ) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_right ih
        (show (0 : ℚ) ≤ 2 / 3 by norm_num)
      linarith [h1]

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [pow_add]
  have hpos : (0 : ℚ) ≤ (2 / 3) ^ m := by positivity
  have hk := pow_two_thirds_le_one k
  have h1 := mul_le_mul_of_nonneg_left hk hpos
  simpa using h1

/-- Generic beat ratio: A < 4B and m + 4 ≤ n give
c*(2/3)^n*A < (64/81) * (c*(2/3)^m*B). -/
theorem ratio_lt {c A B : ℚ} {m n : ℕ}
    (hc : 0 < c) (hB : 0 < B) (hApos : 0 < A) (hA : A < 4 * B)
    (hmn : m + 4 ≤ n) :
    c * (2 / 3 : ℚ) ^ n * A < 64 / 81 * (c * (2 / 3) ^ m * B) := by
  have hpow : (2 / 3 : ℚ) ^ n ≤ 16 / 81 * (2 / 3) ^ m := by
    have h1 : (2 / 3 : ℚ) ^ n ≤ (2 / 3) ^ (m + 4) :=
      pow_two_thirds_antitone hmn
    have h2 : (2 / 3 : ℚ) ^ (m + 4) = 16 / 81 * (2 / 3) ^ m := by
      rw [pow_add]; ring
    linarith [h1]
  have step1 : c * (2 / 3 : ℚ) ^ n * A
      ≤ c * (16 / 81 * (2 / 3) ^ m) * A := by
    have h1 : c * (2 / 3 : ℚ) ^ n ≤ c * (16 / 81 * (2 / 3) ^ m) :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hApos)
  have step2 : c * (16 / 81 * (2 / 3 : ℚ) ^ m) * A
      < 64 / 81 * (c * (2 / 3) ^ m * B) := by
    have hpos : (0 : ℚ) < c * (2 / 3) ^ m := by positivity
    have h2 : c * (2 / 3 : ℚ) ^ m * (16 / 81 * A)
        < c * (2 / 3) ^ m * (64 / 81 * B) := by
      apply mul_lt_mul_of_pos_left _ hpos
      linarith [hA]
    have h3 : c * (16 / 81 * (2 / 3 : ℚ) ^ m) * A
        = c * (2 / 3) ^ m * (16 / 81 * A) := by ring
    have h4 : c * (2 / 3 : ℚ) ^ m * (64 / 81 * B)
        = 64 / 81 * (c * (2 / 3) ^ m * B) := by ring
    rw [h3, ← h4]
    exact h2
  linarith [step1, step2]

/-- Generic non-beat ratio: f*B ≤ A and n ≤ m + 3 give
(8/27)*f*(c*(2/3)^m*B) ≤ c*(2/3)^n*A. -/
theorem ratio_ge {c A B f : ℚ} {m n : ℕ}
    (hc : 0 < c) (hB : 0 < B) (hf : 0 ≤ f) (hA : f * B ≤ A)
    (hmn : n ≤ m + 3) :
    8 / 27 * f * (c * (2 / 3 : ℚ) ^ m * B)
      ≤ c * (2 / 3) ^ n * A := by
  have hpow : (2 / 3 : ℚ) ^ (m + 3) ≤ (2 / 3) ^ n :=
    pow_two_thirds_antitone hmn
  have hApos : 0 ≤ A := le_trans (by positivity : (0:ℚ) ≤ f * B) hA
  have step1 : 8 / 27 * f * (c * (2 / 3 : ℚ) ^ m * B)
      = c * (2 / 3) ^ (m + 3) * (f * B) := by
    rw [pow_add]; ring
  have step2 : c * (2 / 3 : ℚ) ^ (m + 3) * (f * B)
      ≤ c * (2 / 3) ^ n * A := by
    have h1 : c * (2 / 3 : ℚ) ^ (m + 3) ≤ c * (2 / 3) ^ n :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
    have h2 : c * (2 / 3 : ℚ) ^ (m + 3) * (f * B)
        ≤ c * (2 / 3) ^ n * (f * B) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : c * (2 / 3 : ℚ) ^ n * (f * B)
        ≤ c * (2 / 3) ^ n * A := by
      apply mul_le_mul_of_nonneg_left hA
      positivity
    linarith [h2, h3]
  rw [step1]
  exact step2

/-- (0,3) beat ratio and non-beat ratio, exact stage equations. -/
theorem beats03_ratio {V r1 r3 u1 u3 : ℕ} (hV : 1 ≤ V)
    (h1 : 2 * V = 3 ^ r1 * u1 + 1)
    (h3 : 8 * V = 3 ^ r3 * u3 + 7) :
    (r1 + 4 ≤ r3 → 81 * (2 ^ r3 * u3) < 64 * (2 ^ r1 * u1)) ∧
    (r3 ≤ r1 + 3 → 8 * (2 ^ r1 * u1) ≤ 27 * (2 ^ r3 * u3)) := by
  have hVq : (1 : ℚ) ≤ V := by exact_mod_cast hV
  have e3 : ((2 ^ r3 * u3 : ℕ) : ℚ)
      = 1 * (2 / 3 : ℚ) ^ r3 * (8 * V - 7) := by
    have h3q : (8 : ℚ) * V - 7 = 3 ^ r3 * u3 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) h3
      push_cast at this
      linarith [this]
    push_cast
    rw [h3q, div_pow]
    have hne : (3 : ℚ) ^ r3 ≠ 0 := pow_ne_zero r3 (by norm_num)
    field_simp <;> ring
  have e1 : ((2 ^ r1 * u1 : ℕ) : ℚ)
      = 1 * (2 / 3 : ℚ) ^ r1 * (2 * V - 1) := by
    have h1q : (2 : ℚ) * V - 1 = 3 ^ r1 * u1 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) h1
      push_cast at this
      linarith [this]
    push_cast
    rw [h1q, div_pow]
    have hne : (3 : ℚ) ^ r1 ≠ 0 := pow_ne_zero r1 (by norm_num)
    field_simp <;> ring
  constructor
  · intro hmn
    have h := ratio_lt (c := (1 : ℚ)) (A := 8 * (V : ℚ) - 7)
      (B := 2 * V - 1) (m := r1) (n := r3)
      (by norm_num) (by linarith [hVq]) (by linarith [hVq]) (by linarith [hVq]) hmn
    rw [← e3, ← e1] at h
    have h' : (81 : ℚ) * ((2 ^ r3 * u3 : ℕ) : ℚ) < 64 * ((2 ^ r1 * u1 : ℕ) : ℚ) := by
      linarith [h]
    exact_mod_cast h'
  · intro hmn
    have h := ratio_ge (c := (1 : ℚ)) (A := 8 * (V : ℚ) - 7)
      (B := 2 * V - 1) (f := (1 : ℚ)) (m := r1) (n := r3)
      (by norm_num) (by linarith [hVq]) (by norm_num)
      (by linarith [hVq]) hmn
    rw [← e3, ← e1] at h
    have h' : (8 : ℚ) * ((2 ^ r1 * u1 : ℕ) : ℚ) ≤ 27 * ((2 ^ r3 * u3 : ℕ) : ℚ) := by
      linarith [h]
    exact_mod_cast h'

/-- (1,4) beat ratio and non-beat ratio, exact stage equations. -/
theorem beats14_ratio {V q2 q4 u2 u4 : ℕ} (hV : 2 ≤ V)
    (h2 : 2 * V = 3 ^ q2 * u2 + 1)
    (h4 : 8 * V = 3 ^ q4 * u4 + 5) :
    (q2 + 4 ≤ q4 →
      81 * (2 ^ (q4 + 1) * u4) < 64 * (2 ^ (q2 + 1) * u2)) ∧
    (q4 ≤ q2 + 3 →
      8 * (2 ^ (q2 + 1) * u2) ≤ 9 * (2 ^ (q4 + 1) * u4)) := by
  have hVq : (2 : ℚ) ≤ V := by exact_mod_cast hV
  have e4 : ((2 ^ (q4 + 1) * u4 : ℕ) : ℚ)
      = 2 * (2 / 3 : ℚ) ^ q4 * (8 * V - 5) := by
    have h4q : (8 : ℚ) * V - 5 = 3 ^ q4 * u4 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) h4
      push_cast at this
      linarith [this]
    push_cast
    rw [h4q, div_pow, pow_succ]
    have hne : (3 : ℚ) ^ q4 ≠ 0 := pow_ne_zero q4 (by norm_num)
    field_simp <;> ring
  have e2 : ((2 ^ (q2 + 1) * u2 : ℕ) : ℚ)
      = 2 * (2 / 3 : ℚ) ^ q2 * (2 * V - 1) := by
    have h2q : (2 : ℚ) * V - 1 = 3 ^ q2 * u2 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) h2
      push_cast at this
      linarith [this]
    push_cast
    rw [h2q, div_pow, pow_succ]
    have hne : (3 : ℚ) ^ q2 ≠ 0 := pow_ne_zero q2 (by norm_num)
    field_simp <;> ring
  constructor
  · intro hmn
    have h := ratio_lt (c := (2 : ℚ)) (A := 8 * (V : ℚ) - 5)
      (B := 2 * V - 1) (m := q2) (n := q4)
      (by norm_num) (by linarith [hVq]) (by linarith [hVq]) (by linarith [hVq]) hmn
    rw [← e4, ← e2] at h
    have h' : (81 : ℚ) * ((2 ^ (q4 + 1) * u4 : ℕ) : ℚ)
        < 64 * ((2 ^ (q2 + 1) * u2 : ℕ) : ℚ) := by
      linarith [h]
    exact_mod_cast h'
  · intro hmn
    have h := ratio_ge (c := (2 : ℚ)) (A := 8 * (V : ℚ) - 5)
      (B := 2 * V - 1) (f := (3 : ℚ)) (m := q2) (n := q4)
      (by norm_num) (by linarith [hVq]) (by norm_num)
      (by linarith [hVq]) hmn
    rw [← e4, ← e2] at h
    have h' : (8 : ℚ) * ((2 ^ (q2 + 1) * u2 : ℕ) : ℚ)
        ≤ 9 * ((2 ^ (q4 + 1) * u4 : ℕ) : ℚ) := by
      linarith [h]
    exact_mod_cast h'

end VMetricRatio
