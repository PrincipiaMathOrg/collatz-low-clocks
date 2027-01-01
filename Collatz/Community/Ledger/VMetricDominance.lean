import Mathlib

/-! V-metric stage formula and dr >= 4 dominance
(delegate lean-e534da77af2e; source thinking-k n-8aab75f56f).

Stage setup: e = 3^r * u with 3 ∤ u, V = 2^r * u.  An option
(s, d) applies O^(r-s) then D^d; writing t = r - s, r' = s + q
(so q = r' - s) and u' for the 3-free part of the output, the
exact stage equation is
  2^(t+d) * u - (2^d - 1) / 3^s = 3^q * u',
which is taken as the explicit hypothesis `hstage` below (it is
the definition of the stage output, not an outside result).
The four priced options are (s, d) ∈ {(0,1), (0,3), (1,2), (1,4)};
the formula and bound are proved for general s, t, d, q.

Comparisons use the exact integer stage equations, not only the
rational formula: for (0,3) vs (0,1),
  2V - 1 = 3^r1 * u1,  8V - 7 = 3^r3 * u3,  3 ∤ u1, 3 ∤ u3,
and V03 = 2^r3 * u3 beats V01 = 2^r1 * u1 iff r1 + 4 ≤ r3.
The exact equations are essential at V = 1, 2: the formula alone
with an abstract dr = 3 at V = 2 would give a spurious beat, but
the exact equations force (r1, r3) = (0, 0) at V = 1 and
(r1, r3) = (1, 2) at V = 2.  For V ≥ 3 the threshold is the
b-term bound (8/27)(8V - 7) ≥ 2V - 1 (i.e. 10V ≥ 29) against
(16/81)(8V - 7) < 2V - 1.
For (1,4) vs (1,2), with q2 = r'12 - 1, q4 = r'14 - 1,
  2V - 1 = 3^q2 * u2,  8V - 5 = 3^q4 * u4,  V ≥ 2
(r ≥ 1, u ≥ 1), and V14 = 2^(q4+1) * u4 beats
V12 = 2^(q2+1) * u2 iff q2 + 4 ≤ q4, i.e. r'14 - r'12 ≥ 4;
here (8/27)(8V - 5) ≥ 2V - 1 already at V ≥ 2 (10V ≥ 13).

Below / excursion cap / word-dominance are NOT claimed: this is
the V-metric pricing slice serving b3ba / think-0f73d2979b15
excursion completeness toward a068 Path / S-cover.  No axioms,
no sorry.  Draft lean-a 2026-12-18. -/

namespace VMetricDominance

/-- (2/3)^k ≤ 1, by induction (avoids name drift). -/
theorem pow_two_thirds_le_one (k : ℕ) : (2 / 3 : ℚ) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_right ih
        (show (0 : ℚ) ≤ 2 / 3 by norm_num)
      linarith [h1]

/-- (2/3)^n ≤ (2/3)^m when m ≤ n. -/
theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [pow_add]
  have hpos : (0 : ℚ) ≤ (2 / 3) ^ m := by positivity
  have hk := pow_two_thirds_le_one k
  have h1 := mul_le_mul_of_nonneg_left hk hpos
  simpa using h1

/-- Generic dr ≥ 4 comparison: c*(2/3)^n*A < c*(2/3)^m*B iff
m + 4 ≤ n, given the forward bound (16/81)*A < B and the reverse
bound B ≤ (8/27)*A. -/
theorem compare_iff {c A B : ℚ} {m n : ℕ}
    (hc : 0 < c) (hA : 0 < A)
    (hfwd : 16 / 81 * A < B) (hrev : B ≤ 8 / 27 * A) :
    c * (2 / 3 : ℚ) ^ n * A < c * (2 / 3) ^ m * B ↔ m + 4 ≤ n := by
  constructor
  · intro hlt
    by_contra hnot
    push_neg at hnot
    -- n ≤ m + 3, so (2/3)^n ≥ (2/3)^(m+3) = (8/27)*(2/3)^m
    have hn : n ≤ m + 3 := by omega
    have hpow : (2 / 3 : ℚ) ^ (m + 3) ≤ (2 / 3) ^ n :=
      pow_two_thirds_antitone hn
    have hpm : (0 : ℚ) < (2 / 3) ^ m := by positivity
    have step1 : c * (2 / 3 : ℚ) ^ (m + 3) * A
        ≤ c * (2 / 3) ^ n * A := by
      have h1 : c * (2 / 3 : ℚ) ^ (m + 3) ≤ c * (2 / 3) ^ n :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hA)
    have step2 : c * (2 / 3 : ℚ) ^ m * B
        ≤ c * (2 / 3) ^ (m + 3) * A := by
      have h2 : c * (2 / 3 : ℚ) ^ m * B
          ≤ c * (2 / 3) ^ m * (8 / 27 * A) := by
        apply mul_le_mul_of_nonneg_left hrev
        positivity
      have h3 : c * (2 / 3 : ℚ) ^ m * (8 / 27 * A)
          = c * (2 / 3) ^ (m + 3) * A := by
        rw [pow_add]
        ring
      rw [h3] at h2
      exact h2
    linarith [hlt, step1, step2]
  · intro hmn
    obtain ⟨k, rfl⟩ := Nat.le.dest hmn
    -- n = m + 4 + k; (2/3)^(m+4+k) ≤ (16/81)*(2/3)^m
    have hpm : (0 : ℚ) < (2 / 3) ^ m := by positivity
    have hpow : (2 / 3 : ℚ) ^ (m + 4 + k) ≤ 16 / 81 * (2 / 3) ^ m := by
      have hk := pow_two_thirds_le_one k
      have heq : (2 / 3 : ℚ) ^ (m + 4 + k)
          = (16 / 81 * (2 / 3) ^ m) * (2 / 3) ^ k := by
        rw [pow_add, pow_add]
        ring
      rw [heq]
      have hbase : (0 : ℚ) ≤ 16 / 81 * (2 / 3) ^ m := by positivity
      nlinarith [hk, hbase]
    have step1 : c * (2 / 3 : ℚ) ^ (m + 4 + k) * A
        ≤ c * (16 / 81 * (2 / 3) ^ m) * A := by
      have h1 : c * (2 / 3 : ℚ) ^ (m + 4 + k)
          ≤ c * (16 / 81 * (2 / 3) ^ m) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hA)
    have step2 : c * (16 / 81 * (2 / 3 : ℚ) ^ m) * A
        < c * (2 / 3) ^ m * B := by
      have hpos : (0 : ℚ) < c * (2 / 3) ^ m := by positivity
      have h2 : c * (2 / 3 : ℚ) ^ m * (16 / 81 * A)
          < c * (2 / 3) ^ m * B :=
        mul_lt_mul_of_pos_left hfwd hpos
      have h3 : c * (16 / 81 * (2 / 3 : ℚ) ^ m) * A
          = c * (2 / 3) ^ m * (16 / 81 * A) := by ring
      rw [h3]
      exact h2
    linarith [step1, step2]

/-- V-stage formula: V' = (2/3)^q * (2^d * V - 2^s * (2^d - 1)/3^s)
where V = 2^(s+t) * u, V' = 2^(s+q) * u', from the exact stage
equation 2^(t+d) * u - (2^d - 1)/3^s = 3^q * u'. -/
theorem v_stage_formula {s t d q : ℕ} {u u' : ℚ}
    (hstage : (2 : ℚ) ^ (t + d) * u - ((2 : ℚ) ^ d - 1) / 3 ^ s
      = 3 ^ q * u') :
    (2 : ℚ) ^ (s + q) * u'
      = (2 / 3) ^ q * ((2 : ℚ) ^ d * (2 ^ (s + t) * u)
          - 2 ^ s * (((2 : ℚ) ^ d - 1) / 3 ^ s)) := by
  have key : (2 : ℚ) ^ d * (2 ^ (s + t) * u)
        - 2 ^ s * (((2 : ℚ) ^ d - 1) / 3 ^ s)
      = 2 ^ s * ((2 : ℚ) ^ (t + d) * u - ((2 : ℚ) ^ d - 1) / 3 ^ s) := by
    rw [pow_add, pow_add]
    ring
  rw [key, hstage, div_pow, pow_add]
  have h3 : (3 : ℚ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
  field_simp <;> ring

/-- 1 ≤ 2^k over ℚ, by induction. -/
theorem one_le_two_pow (k : ℕ) : (1 : ℚ) ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      nlinarith [ih, pow_pos (show (0 : ℚ) < 2 by norm_num) k]

/-- V-growth bound: V' < 2^d * (2/3)^q * V for d ≥ 1, u > 0. -/
theorem v_stage_lt {s t d q : ℕ} {u u' : ℚ}
    (hu : 0 < u) (hd : 1 ≤ d)
    (hstage : (2 : ℚ) ^ (t + d) * u - ((2 : ℚ) ^ d - 1) / 3 ^ s
      = 3 ^ q * u') :
    (2 : ℚ) ^ (s + q) * u'
      < 2 ^ d * (2 / 3) ^ q * (2 ^ (s + t) * u) := by
  rw [v_stage_formula hstage]
  have h2d : (2 : ℚ) ≤ 2 ^ d := by
    obtain ⟨k, rfl⟩ := Nat.le.dest hd
    rw [pow_add]
    have hk : (1 : ℚ) ≤ 2 ^ k := one_le_two_pow k
    nlinarith [hk]
  have hsub : (0 : ℚ) < 2 ^ s * (((2 : ℚ) ^ d - 1) / 3 ^ s) := by
    apply mul_pos (by positivity)
    apply div_pos _ (by positivity)
    linarith [h2d]
  have hlt : (2 : ℚ) ^ d * (2 ^ (s + t) * u)
        - 2 ^ s * (((2 : ℚ) ^ d - 1) / 3 ^ s)
      < 2 ^ d * (2 ^ (s + t) * u) :=
    sub_lt_self _ hsub
  have hpos : (0 : ℚ) < (2 / 3) ^ q := by positivity
  have step := mul_lt_mul_of_pos_left hlt hpos
  have heq : (2 : ℚ) ^ d * (2 / 3) ^ q * (2 ^ (s + t) * u)
      = (2 / 3) ^ q * (2 ^ d * (2 ^ (s + t) * u)) := by ring
  rw [heq]
  exact step

/-- If 3^r * u = 3^m with 3 ∤ u then r = m and u = 1. -/
theorem eq_of_pow_three_mul {r u m : ℕ} (hu : ¬ 3 ∣ u)
    (h : 3 ^ r * u = 3 ^ m) : r = m ∧ u = 1 := by
  have hu1 : u = 1 := by
    by_contra hne
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hu (dvd_zero 3)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpdvd3 : p ∣ 3 ^ m := by
      rw [← h]
      exact dvd_mul_of_dvd_right hpdvd _
    have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow hpdvd3
    have hpeq : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp3
    exact hu (hpeq ▸ hpdvd)
  refine ⟨?_, hu1⟩
  rw [hu1, mul_one] at h
  have hlt : ∀ {a b : ℕ}, a < b → 3 ^ a < 3 ^ b := by
    intro a b hab
    obtain ⟨k, hk⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    rw [hk, pow_add]
    have h1 : (3 : ℕ) ≤ 3 ^ (k + 1) := by
      calc (3 : ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : 0 < 3 ^ a := pow_pos (by norm_num) a
    nlinarith [h1, hpos]
  rcases lt_trichotomy r m with hlt' | heq | hgt
  · exact absurd h (ne_of_lt (hlt hlt'))
  · exact heq
  · exact absurd h.symm (ne_of_lt (hlt hgt))

/-- (0,3) V-beats (0,1) iff r1 + 4 ≤ r3, from the exact stage
equations 2V - 1 = 3^r1 * u1 and 8V - 7 = 3^r3 * u3 with
3 ∤ u1, 3 ∤ u3 (alive hypotheses of n-8aab75f56f; V ≥ 1). -/
theorem beats03_iff {V r1 r3 u1 u3 : ℕ} (hV : 1 ≤ V)
    (hu1 : ¬ 3 ∣ u1) (hu3 : ¬ 3 ∣ u3)
    (h1 : 2 * V = 3 ^ r1 * u1 + 1)
    (h3 : 8 * V = 3 ^ r3 * u3 + 7) :
    2 ^ r3 * u3 < 2 ^ r1 * u1 ↔ r1 + 4 ≤ r3 := by
  -- Rational forms: 2^r3*u3 = (2/3)^r3*(8V-7), etc.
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
  by_cases hV3 : 3 ≤ V
  · have hV3q : (3 : ℚ) ≤ V := by exact_mod_cast hV3
    have hiff := compare_iff (c := (1 : ℚ)) (A := 8 * (V : ℚ) - 7)
      (B := 2 * V - 1) (m := r1) (n := r3)
      (by norm_num) (by linarith [hV3q])
      (by linarith [hV3q]) (by linarith [hV3q])
    constructor
    · intro hlt
      apply hiff.mp
      rw [← e3, ← e1]
      exact_mod_cast hlt
    · intro hle
      have := hiff.mpr hle
      rw [← e3, ← e1] at this
      exact_mod_cast this
  · -- V = 1 or V = 2: exact equations pin (r1, r3).
    have hV12 : V = 1 ∨ V = 2 := by omega
    rcases hV12 with rfl | rfl
    · have g1 : 3 ^ r1 * u1 = 3 ^ 0 := by
        simp only [pow_zero]
        omega
      have g3 : 3 ^ r3 * u3 = 3 ^ 0 := by
        simp only [pow_zero]
        omega
      obtain ⟨hr1, hu1'⟩ := eq_of_pow_three_mul hu1 g1
      obtain ⟨hr3, hu3'⟩ := eq_of_pow_three_mul hu3 g3
      rw [hr1, hr3, hu1', hu3']
      simp
    · have g1 : 3 ^ r1 * u1 = 3 ^ 1 := by norm_num; omega
      have g3 : 3 ^ r3 * u3 = 3 ^ 2 := by norm_num; omega
      obtain ⟨hr1, hu1'⟩ := eq_of_pow_three_mul hu1 g1
      obtain ⟨hr3, hu3'⟩ := eq_of_pow_three_mul hu3 g3
      rw [hr1, hr3, hu1', hu3']
      norm_num

/-- (1,4) V-beats (1,2) iff q2 + 4 ≤ q4 (q = r' - 1, so this is
r'14 - r'12 ≥ 4), from 2V - 1 = 3^q2 * u2, 8V - 5 = 3^q4 * u4
and V ≥ 2.  V14 = 2^(q4+1) * u4, V12 = 2^(q2+1) * u2. -/
theorem beats14_iff {V q2 q4 u2 u4 : ℕ} (hV : 2 ≤ V)
    (h2 : 2 * V = 3 ^ q2 * u2 + 1)
    (h4 : 8 * V = 3 ^ q4 * u4 + 5) :
    2 ^ (q4 + 1) * u4 < 2 ^ (q2 + 1) * u2 ↔ q2 + 4 ≤ q4 := by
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
  have hiff := compare_iff (c := (2 : ℚ)) (A := 8 * (V : ℚ) - 5)
    (B := 2 * V - 1) (m := q2) (n := q4)
    (by norm_num) (by linarith [hVq])
    (by linarith [hVq]) (by linarith [hVq])
  constructor
  · intro hlt
    apply hiff.mp
    rw [← e4, ← e2]
    exact_mod_cast hlt
  · intro hle
    have := hiff.mpr hle
    rw [← e4, ← e2] at this
    exact_mod_cast this

end VMetricDominance
