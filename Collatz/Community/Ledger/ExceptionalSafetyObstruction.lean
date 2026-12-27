import Mathlib
import Collatz.Community.Ledger.SparseBlockKraftCount

/-!
# Exceptional safety-`X` gate cancellation obstruction

Gate payment in the exceptional regime: `B(k) = 10 + 144k`,
`X(k) = 9B(k) - 1 = 89 + 1296k`, `t(v) = 17 + 243v`, helper `z` with
`z + 1 = 3^(q+2) * m`, `t(v) = 2^q * m`, `v < k`, `q ≥ 77`, and a forward
shortcut path `shortcutStep^[n] z = X(k)` with `i` odd steps that is
exceptional (`(3/2)^i > X(k)/2`, in integer form `X(k) * 2^i < 2 * 3^i`)
and safe at height `X(k)` (every intermediate `≥ X(k)`).

Conclusions are stated in exact integer/exponential form, with the decimal
forms `i > 1.7095 q + 2.419` and `e > 0.58496 i` proved over `ℝ` from the
exponential forms. The endpoint offset `a_W = offset(word) / 2^n` satisfies
`2 * offset(word) ≤ i * 2^n`, i.e. `a_W ≤ i/2`: cancellation is negligible
under safety `≥ X`, in contrast to safety `≥ 89` only.
-/

namespace CollatzConjecture.ExceptionalSafetyObstruction

open Function
open SparseBallot (shortcutWord shortcutWord_count)
open SparseBlockKraftCount (offset offset_eq)

/-- Offset is positive as soon as the word has an odd step. -/
theorem offset_pos_of_count_pos {w : List Bool} (h : 0 < w.count true) :
    0 < offset w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b with
    | false =>
      simp only [List.count_cons, Bool.false_eq_true, if_false] at h
      simp only [offset]
      exact Nat.mul_pos (by norm_num) (ih h)
    | true =>
      simp only [offset]
      positivity

/-- Safety at height `X` bounds the endpoint offset: `a_W ≤ i/2`.
Each odd step contributes `(1/2) / R'` where `R' ≥ 1` is the suffix ratio,
forced by safety applied to that suffix. -/
theorem two_mul_offset_le_of_safety {n z X : ℕ} (hX : 0 < X)
    (hend : shortcutStep^[n] z = X)
    (hsafe : ∀ s ≤ n, X ≤ shortcutStep^[s] z) :
    2 * offset (shortcutWord n z) ≤ shortcutOddCount n z * 2 ^ n := by
  induction n generalizing z with
  | zero => simp [shortcutWord, offset, shortcutOddCount]
  | succ n ih =>
    have hsafe' : ∀ s ≤ n, X ≤ shortcutStep^[s] (shortcutStep z) := by
      intro s hs
      have := hsafe (s + 1) (by omega)
      rwa [iterate_succ_apply] at this
    have hend' : shortcutStep^[n] (shortcutStep z) = X := by
      rwa [← iterate_succ_apply]
    have hih := ih hend' hsafe'
    rw [shortcutWord, shortcutOddCount]
    by_cases he : Even z
    · rw [show (decide (¬Even z) : Bool) = false by simp [he]]
      simp only [offset, if_pos he, add_zero]
      calc 2 * (2 * offset (shortcutWord n (shortcutStep z)))
          = 2 * (2 * offset (shortcutWord n (shortcutStep z))) := rfl
        _ ≤ 2 * (shortcutOddCount n (shortcutStep z) * 2 ^ n) :=
            Nat.mul_le_mul_left 2 hih
        _ = shortcutOddCount n (shortcutStep z) * 2 ^ (n + 1) := by
            rw [pow_succ]; ring
    · rw [show (decide (¬Even z) : Bool) = true by simp [he]]
      simp only [offset, if_neg he]
      rw [shortcutWord_count]
      -- Suffix ratio at least 1: `3 ^ i' ≤ 2 ^ n`.
      have hsuff : 3 ^ shortcutOddCount n (shortcutStep z) ≤ 2 ^ n := by
        have h1 : X ≤ shortcutStep z := by
          have := hsafe 1 (by omega)
          simpa using this
        have heq := offset_eq n (shortcutStep z)
        rw [hend'] at heq
        have hge : 3 ^ shortcutOddCount n (shortcutStep z) * X
            ≤ 2 ^ n * X := by
          calc 3 ^ shortcutOddCount n (shortcutStep z) * X
              ≤ 3 ^ shortcutOddCount n (shortcutStep z) * shortcutStep z :=
                Nat.mul_le_mul_left _ h1
            _ ≤ 3 ^ shortcutOddCount n (shortcutStep z) * shortcutStep z
                + offset (shortcutWord n (shortcutStep z)) :=
                Nat.le_add_right _ _
            _ = 2 ^ n * X := heq.symm
        exact Nat.le_of_mul_le_mul_right hge hX
      calc 2 * (3 ^ shortcutOddCount n (shortcutStep z)
              + 2 * offset (shortcutWord n (shortcutStep z)))
          = 2 * 3 ^ shortcutOddCount n (shortcutStep z)
            + 2 * (2 * offset (shortcutWord n (shortcutStep z))) := by ring
        _ ≤ 2 * 2 ^ n + 2 * (shortcutOddCount n (shortcutStep z) * 2 ^ n) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hsuff)
              (Nat.mul_le_mul_left 2 hih)
        _ = (shortcutOddCount n (shortcutStep z) + 1) * 2 ^ (n + 1) := by
            rw [pow_succ]; ring

/-- An initial odd run multiplies `z + 1` by `(3/2)^r`, exactly. -/
theorem odd_run (r z : ℕ)
    (h : ∀ s < r, ¬Even (shortcutStep^[s] z)) :
    2 ^ r * (shortcutStep^[r] z + 1) = 3 ^ r * (z + 1) := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    have h0 : ¬Even z := by
      have := h 0 (by omega)
      simpa using this
    have hstep : 2 * (shortcutStep z + 1) = 3 * (z + 1) := by
      simp only [shortcutStep, if_neg h0]
      rw [Nat.even_iff] at h0
      omega
    have h' : ∀ s < r, ¬Even (shortcutStep^[s] (shortcutStep z)) := by
      intro s hs
      have := h (s + 1) (by omega)
      rwa [iterate_succ_apply] at this
    have := ih (shortcutStep z) h'
    rw [iterate_succ_apply]
    calc 2 ^ (r + 1) * (shortcutStep^[r] (shortcutStep z) + 1)
        = 2 ^ r * (2 * (shortcutStep^[r] (shortcutStep z) + 1)) := by
          rw [pow_succ]; ring
      _ = 2 * (2 ^ r * (shortcutStep^[r] (shortcutStep z) + 1)) := by ring
      _ = 2 * (3 ^ r * (shortcutStep z + 1)) := by rw [this]
      _ = 3 ^ r * (2 * (shortcutStep z + 1)) := by ring
      _ = 3 ^ (r + 1) * (z + 1) := by
          rw [hstep, pow_succ]; ring

/-- Reverse `DI` padding in the coordinate `u = x + 1` is
`u ↦ (4u - 2)/3`, fixed only at `u = 2` (`x = 1`); safety `≥ 89`
therefore excludes padding at that node. -/
theorem di_fixed {u : ℕ} (h : 3 * u + 2 = 4 * u) : u = 2 := by omega

/-- Main obstruction bundle, exact integer/exponential form. -/
theorem exceptional_safety_obstruction {k v q z n m : ℕ}
    (hv : v < k) (hq : 77 ≤ q) (hm : 1 ≤ m)
    (ht : 17 + 243 * v = 2 ^ q * m)
    (hz : z + 1 = 3 ^ (q + 2) * m)
    (hend : shortcutStep^[n] z = 89 + 1296 * k)
    (hexc : (89 + 1296 * k) * 2 ^ shortcutOddCount n z
      < 2 * 3 ^ shortcutOddCount n z)
    (hsafe : ∀ s ≤ n, 89 + 1296 * k ≤ shortcutStep^[s] z) :
    -- clock locking
    2 ^ q + 226 ≤ 243 * k ∧
    16 * 2 ^ q < 3 * (89 + 1296 * k) ∧
    8 * 2 ^ (shortcutOddCount n z + q) < 3 ^ (shortcutOddCount n z + 1) ∧
    648 * k * 2 ^ shortcutOddCount n z < 3 ^ shortcutOddCount n z ∧
    -- endpoint cancellation negligible: `a_W ≤ i/2`
    2 * offset (shortcutWord n z) ≤ shortcutOddCount n z * 2 ^ n ∧
    -- near-balanced: `e > 0.58496 i` in exponential form
    3 ^ shortcutOddCount n z < 2 ^ n ∧
    -- trailing reverse `I`-run locking
    ∀ r < n, (∀ s < r, ¬Even (shortcutStep^[s] z)) →
      Even (shortcutStep^[r] z) →
      (∃ m', m = 2 ^ r * m' ∧ ¬Even m') ∧
      16 * 2 ^ (r + q) < 3 * (89 + 1296 * k) := by
  set i := shortcutOddCount n z with hi
  have hX : 0 < 89 + 1296 * k := by omega
  have hclock : 2 ^ q + 226 ≤ 243 * k := by
    have h1 : 2 ^ q ≤ 17 + 243 * v := by
      rw [ht]
      exact Nat.le_mul_of_pos_right _ hm
    omega
  have hXq : 16 * 2 ^ q < 3 * (89 + 1296 * k) := by
    have h2q : 0 < 2 ^ q := pow_pos (by norm_num) q
    omega
  have hclock_i : 8 * 2 ^ (i + q) < 3 ^ (i + 1) := by
    -- From `16 * 2^q < 3X` and `X * 2^i < 2 * 3^i`:
    -- `16 * 2^(i+q) < 3 * X * 2^i < 6 * 3^i`, and `8 * 2^(i+q) < 3^(i+1)`
    -- follows since `16 * 2^(i+q) < 6 * 3^i` gives `8 * 2^(i+q) < 3 * 3^i`.
    have h1 : 16 * 2 ^ q * 2 ^ i < 3 * (89 + 1296 * k) * 2 ^ i :=
      Nat.mul_lt_mul_of_pos_right hXq (pow_pos (by norm_num) i)
    have h2 : 3 * ((89 + 1296 * k) * 2 ^ i) < 3 * (2 * 3 ^ i) :=
      Nat.mul_lt_mul_of_pos_left hexc (by norm_num)
    rw [pow_add, pow_succ]
    nlinarith [h1, h2]
  have h648 : 648 * k * 2 ^ i < 3 ^ i := by
    have hpos : 0 < 2 ^ i := pow_pos (by norm_num) i
    nlinarith [hexc, hpos]
  refine ⟨hclock, hXq, hclock_i, h648,
    two_mul_offset_le_of_safety hX hend hsafe, ?_, ?_⟩
  · -- `3^i < 2^n` from safety at `s = 0` and positive offset.
    have hi0 : 0 < i := by
      by_contra hcon
      push_neg at hcon
      interval_cases i
      simp at hexc
      omega
    have hcount : 0 < (shortcutWord n z).count true := by
      rw [shortcutWord_count]; exact hi0
    have hoff : 0 < offset (shortcutWord n z) :=
      offset_pos_of_count_pos hcount
    have heq := offset_eq n z
    rw [hend] at heq
    have hzX : 89 + 1296 * k ≤ z := by
      have := hsafe 0 (Nat.zero_le n)
      simpa using this
    have hge : 3 ^ i * (89 + 1296 * k) < 2 ^ n * (89 + 1296 * k) := by
      rw [heq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hzX)
        (Nat.lt_add_of_pos_right hoff)
    exact Nat.lt_of_mul_lt_mul_right hge
  · intro r hr hodd heven
    have hrun := odd_run r z hodd
    -- `2^r * (y+1) = 3^(r+q+2) * m` with `y` even, so `v₂(m) = r`.
    have heq : 2 ^ r * (shortcutStep^[r] z + 1) = 3 ^ (r + q + 2) * m := by
      rw [hrun, hz]
      rw [pow_add, pow_add]
      ring
    have hdvd : 2 ^ r ∣ m := by
      have hcop : Nat.Coprime (2 ^ r) (3 ^ (r + q + 2)) :=
        Nat.Coprime.pow _ _ (by norm_num)
      have hd : 2 ^ r ∣ 3 ^ (r + q + 2) * m := ⟨_, heq.symm⟩
      exact hcop.dvd_of_dvd_mul_left hd
    obtain ⟨m', hm'⟩ := hdvd
    have hm'odd : ¬Even m' := by
      intro hme
      obtain ⟨t, ht'⟩ := hme
      obtain ⟨s, hs⟩ := heven
      rw [hm', ht'] at heq
      -- LHS `2^r * (2s+1)`, RHS divisible by `2^(r+1)`: contradiction.
      have h2r : 0 < 2 ^ r := pow_pos (by norm_num) r
      have : shortcutStep^[r] z + 1
          = 3 ^ (r + q + 2) * (2 * t) := by
        apply Nat.mul_left_cancel h2r
        rw [heq]; ring
      have hev : Even (shortcutStep^[r] z + 1) := by
        rw [this]
        exact ⟨3 ^ (r + q + 2) * t, by ring⟩
      obtain ⟨u, hu⟩ := hev
      omega
    refine ⟨⟨m', hm', hm'odd⟩, ?_⟩
    have h2r_le : 2 ^ r ≤ m := by
      rw [hm']
      exact Nat.le_mul_of_pos_right _ (by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · subst h0; simp at hm'; omega
        · exact h0)
    have h1 : 2 ^ (r + q) ≤ 17 + 243 * v := by
      rw [pow_add, ht, mul_comm (2 ^ r) (2 ^ q)]
      exact Nat.mul_le_mul_left _ h2r_le
    have h2q : 0 < 2 ^ (r + q) := pow_pos (by norm_num) _
    omega

/-- Decimal clock locking: `i > 1.7095 q + 2.419`, from
`8 * 2^(i+q) < 3^(i+1)` by taking logarithms. -/
theorem clock_decimal {i q : ℕ}
    (h : 8 * 2 ^ (i + q) < 3 ^ (i + 1)) :
    1.7095 * (q : ℝ) + 2.419 < (i : ℝ) := by
  have hlog : Real.log 8 + (i + q : ℕ) * Real.log 2
      < (i + 1 : ℕ) * Real.log 3 := by
    have h' : (8 : ℝ) * 2 ^ (i + q) < 3 ^ (i + 1) := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have h3' := Real.log_three_lt_d9
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h8] at hlog
  push_cast at hlog
  have key : (0.4054651085 : ℝ) * i
      > 0.6931471803 * q + 0.9808292521 := by
    nlinarith [hlog, h2, h3',
      mul_le_mul_of_nonneg_left h3'.le (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α := ℝ) q)]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith [key, hq0]

/-- Decimal near-balance: `e > 0.58496 i`, from `3^i < 2^(i+e)`. -/
theorem balance_decimal {i e : ℕ} (h : 3 ^ i < 2 ^ (i + e)) :
    0.58496 * (i : ℝ) < (e : ℝ) := by
  have hlog : (i : ℕ) * Real.log 3 < (i + e : ℕ) * Real.log 2 := by
    have h' : (3 : ℝ) ^ i < 2 ^ (i + e) := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rwa [Real.log_pow, Real.log_pow] at this
  have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  push_cast at hlog
  have key : (0.6931471808 : ℝ) * e > 0.4054651077 * i := by
    nlinarith [hlog, h2', h3,
      mul_le_mul_of_nonneg_left h3.le (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_left h2'.le (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_left h2'.le (Nat.cast_nonneg (α := ℝ) e)]
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith [key, hi0]

end CollatzConjecture.ExceptionalSafetyObstruction
