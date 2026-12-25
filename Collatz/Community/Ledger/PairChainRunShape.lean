import Mathlib
import Collatz.Community.Ledger.PairChainDescent

/-!
# Pair chain: the shape of even runs and the normalized size bound

Deterministic facts about one step of the folded pair chain `PairChainDescent.step`, used in
the proof (findings note on think-0c7fdc6880b3) that the uncovered share `u_j(p)` tends to `0`.

* `region`: if `3^m - 1 = 2^(W+1) y` with `y` odd and `b = 2^(W+1) x`, then the coin `false` sends
  `b` to `2^W (3x)` and the coin `true` sends it to `2^W (x - y)`, both at level `m`. Exactly one of
  the two stays divisible by `2^(W+1)` (`region_exactly_one`), and the other is `2^W` times an odd
  number. For odd `m` (`W = 0`, `three_pow_odd`) this says: from an even `b` exactly one coin keeps `b`
  even. For even `m ≥ 2` it is the region `v(b) ≥ v(3^m - 1)`.
* `free`: if `2^(k+2) ∣ 3^m - 1` and `b = 2^(k+1) x`, both coins give `2^k` times a number with the
  parity of `x`, at level `m`. So below the region both coins move the 2-adic valuation the same way.
  `m = 0` is always this case.
* `beta_bound`: with `(m', b') = step (m, b) c`,
  `2 |b'| 3^m ≤ A |b| 3^m' + 2 · 3^(m + m')` where `A = 3` for `c = false` and `A = 1` for `c = true`;
  that is, `|b'|/3^m' ≤ (A/2) |b|/3^m + 1`.
-/

namespace CollatzConjecture.PairChainRunShape

open PairChainDescent

theorem even_mul (W : ℕ) (x : ℤ) : (2 ^ (W + 1) * x) % 2 = 0 := by
  rw [show (2 : ℤ) ^ (W + 1) * x = 2 * (2 ^ W * x) by rw [pow_succ]; ring]
  exact Int.mul_emod_right _ _

/-- **The region step.** -/
theorem region (m W : ℕ) (y x : ℤ) (hy : (3 : ℤ) ^ m - 1 = 2 ^ (W + 1) * y) :
    step (m, 2 ^ (W + 1) * x) false = (m, 2 ^ W * (3 * x)) ∧
      step (m, 2 ^ (W + 1) * x) true = (m, 2 ^ W * (x - y)) := by
  have hb := even_mul W x
  constructor
  · simp only [step, hb]
    have h3 : (3 : ℤ) * (2 ^ (W + 1) * x) = 2 * (2 ^ W * (3 * x)) := by rw [pow_succ]; ring
    simp only [ite_true, h3, Int.mul_ediv_cancel_left _ two_ne_zero]
  · simp only [step, hb]
    have h3 : 2 ^ (W + 1) * x + 1 - (3 : ℤ) ^ m = 2 * (2 ^ W * (x - y)) := by
      rw [pow_succ] at hy ⊢; linear_combination (-1 : ℤ) * hy
    simp only [Bool.true_eq_false, ite_false, h3, Int.mul_ediv_cancel_left _ two_ne_zero, ite_true]

theorem pow_dvd_pow_mul_iff (W : ℕ) (z : ℤ) : (2 : ℤ) ^ (W + 1) ∣ 2 ^ W * z ↔ 2 ∣ z := by
  rw [pow_succ]
  exact mul_dvd_mul_iff_left (pow_ne_zero W two_ne_zero)

/-- **Exactly one coin stays in the region**, and the other lands at `2^W` times an odd number. -/
theorem region_exactly_one (m W : ℕ) (y x : ℤ) (hy : (3 : ℤ) ^ m - 1 = 2 ^ (W + 1) * y)
    (hyodd : y % 2 = 1) :
    ((2 : ℤ) ^ (W + 1) ∣ (step (m, 2 ^ (W + 1) * x) false).2 ↔
        ¬ (2 : ℤ) ^ (W + 1) ∣ (step (m, 2 ^ (W + 1) * x) true).2) ∧
      (∀ c : Bool, ¬ (2 : ℤ) ^ (W + 1) ∣ (step (m, 2 ^ (W + 1) * x) c).2 →
        ∃ o : ℤ, o % 2 = 1 ∧ (step (m, 2 ^ (W + 1) * x) c).2 = 2 ^ W * o) := by
  obtain ⟨h0, h1⟩ := region m W y x hy
  refine ⟨?_, ?_⟩
  · rw [h0, h1]; simp only [pow_dvd_pow_mul_iff]; omega
  · intro c hc
    cases c
    · rw [h0] at hc ⊢; rw [pow_dvd_pow_mul_iff] at hc
      exact ⟨3 * x, by omega, rfl⟩
    · rw [h1] at hc ⊢; rw [pow_dvd_pow_mul_iff] at hc
      exact ⟨x - y, by omega, rfl⟩

/-- **Below the region the coin is free**: both coins divide by `2` keeping the parity of `x`. -/
theorem free (m k : ℕ) (z x : ℤ) (hz : (3 : ℤ) ^ m - 1 = 2 ^ (k + 2) * z) :
    step (m, 2 ^ (k + 1) * x) false = (m, 2 ^ k * (3 * x)) ∧
      step (m, 2 ^ (k + 1) * x) true = (m, 2 ^ k * (x - 2 * z)) := by
  have hy : (3 : ℤ) ^ m - 1 = 2 ^ (k + 1) * (2 * z) := by rw [hz, pow_succ 2 (k + 1)]; ring
  exact region m k (2 * z) x hy

/-- At level `0` every even `b` is in the free case. -/
theorem level_zero (k : ℕ) : (3 : ℤ) ^ 0 - 1 = 2 ^ (k + 2) * 0 := by norm_num

/-- For odd `m`, `3^m - 1 = 2 y` with `y` odd (the region is "all even `b`"). -/
theorem three_pow_odd (n : ℕ) : ∃ y : ℤ, (3 : ℤ) ^ (2 * n + 1) - 1 = 2 ^ (0 + 1) * y ∧ y % 2 = 1 := by
  have h : ((3 : ℤ) ^ (2 * n + 1)) % 4 = 3 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]
      norm_num; omega
  refine ⟨((3 : ℤ) ^ (2 * n + 1) - 1) / 2, ?_, ?_⟩ <;> omega

/-- Every positive natural is `2^V` times an odd number. -/
theorem two_pow_mul_odd : ∀ n : ℕ, 0 < n → ∃ V y : ℕ, n = 2 ^ V * y ∧ y % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
    · obtain ⟨V, y, hy, hyo⟩ := ih k (by omega) (by omega)
      exact ⟨V + 1, y, by rw [hk, hy, pow_succ]; ring, hyo⟩
    · exact ⟨0, n, by simp, Nat.odd_iff.mp ho⟩

/-- For `m ≥ 1`, `3^m - 1 = 2^(W+1) y` for some `W` and odd `y`. -/
theorem three_pow_val (m : ℕ) (hm : 1 ≤ m) :
    ∃ W : ℕ, ∃ y : ℤ, (3 : ℤ) ^ m - 1 = 2 ^ (W + 1) * y ∧ y % 2 = 1 := by
  have hpos : (0 : ℤ) < 3 ^ m - 1 := by
    have : (3 : ℤ) ≤ 3 ^ m := by
      calc (3 : ℤ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  set n : ℕ := (3 ^ m - 1 : ℤ).toNat with hn
  have hnz : (n : ℤ) = 3 ^ m - 1 := by rw [hn]; exact Int.toNat_of_nonneg hpos.le
  have hn0 : n ≠ 0 := by omega
  have heven : 2 ∣ n := by
    have : ((3 : ℤ) ^ m) % 2 = 1 := by
      exact Int.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℤ)))
    omega
  obtain ⟨V, y, hy, hyo⟩ := two_pow_mul_odd n (Nat.pos_of_ne_zero hn0)
  have hV1 : 1 ≤ V := by
    rcases Nat.eq_zero_or_pos V with h | h
    · subst h; simp at hy; omega
    · exact h
  refine ⟨V - 1, (y : ℤ), ?_, ?_⟩
  · rw [← hnz, show V - 1 + 1 = V by omega]; exact_mod_cast hy
  · omega

/-- **Normalized size bound**: `|b'|/3^m' ≤ (A/2)|b|/3^m + 1`, with `A = 3` (coin `false`) or `1`. -/
theorem beta_bound (m : ℕ) (b : ℤ) (c : Bool) :
    2 * |(step (m, b) c).2| * 3 ^ m ≤
      (if c then 1 else 3) * |b| * 3 ^ (step (m, b) c).1 + 2 * 3 ^ (m + (step (m, b) c).1) := by
  have hP : (1 : ℤ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hb0 : 0 ≤ |b| := abs_nonneg b
  rcases Int.emod_two_eq_zero_or_one b with he | ho
  · cases c
    · -- b' = 3b/2
      have hs : step (m, b) false = (m, 3 * b / 2) := by simp [step, he]
      rw [hs]
      have h2 : 2 * (3 * b / 2) = 3 * b := by omega
      have : 2 * |3 * b / 2| = 3 * |b| := by
        rw [show (2 : ℤ) * |3 * b / 2| = |2 * (3 * b / 2)| by rw [abs_mul, abs_two], h2, abs_mul]; norm_num
      simp only [Bool.false_eq_true, ite_false]
      rw [this, pow_add]; nlinarith
    · have hs : step (m, b) true = (m, (b + 1 - 3 ^ m) / 2) := by simp [step, he]
      rw [hs]
      have hpar : ((3 : ℤ) ^ m) % 2 = 1 := by exact Int.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℤ)))
      have h2 : 2 * ((b + 1 - 3 ^ m) / 2) = b + 1 - 3 ^ m := by omega
      have : 2 * |(b + 1 - 3 ^ m) / 2| ≤ |b| + 3 ^ m := by
        rw [show (2 : ℤ) * |(b + 1 - 3 ^ m) / 2| = |2 * ((b + 1 - 3 ^ m) / 2)| by
          rw [abs_mul, abs_two], h2]
        rw [show b + 1 - (3 : ℤ) ^ m = b - (3 ^ m - 1) by ring]
        have := abs_sub b ((3 : ℤ) ^ m - 1)
        rw [abs_of_nonneg (by linarith : (0 : ℤ) ≤ 3 ^ m - 1)] at this
        linarith
      simp only [ite_true, one_mul]
      rw [pow_add]; nlinarith
  · cases c
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have hs : step (0, b) false = (1, -3 * (b + 1) / 2) := by
          simp [step, ho]
        rw [hs]
        have h2 : 2 * (-3 * (b + 1) / 2) = -3 * (b + 1) := by omega
        have : 2 * |-3 * (b + 1) / 2| ≤ 3 * |b| + 3 := by
          rw [show (2 : ℤ) * |-3 * (b + 1) / 2| = |2 * (-3 * (b + 1) / 2)| by
            rw [abs_mul, abs_two], h2, abs_mul]
          have := abs_add_le b 1
          norm_num at *; linarith
        simp only [Bool.false_eq_true, ite_false, pow_zero, mul_one, zero_add, pow_one]
        nlinarith
      · have hs : step (m, b) false = (m - 1, (b + 1) / 2) := by
          have hne : ¬ b % 2 = 0 := by omega
          simp [step, hne, Nat.one_le_iff_ne_zero.mpr (by omega : m ≠ 0)]
        rw [hs]
        have h2 : 2 * ((b + 1) / 2) = b + 1 := by omega
        have : 2 * |(b + 1) / 2| ≤ |b| + 1 := by
          rw [show (2 : ℤ) * |(b + 1) / 2| = |2 * ((b + 1) / 2)| by rw [abs_mul, abs_two], h2]
          have := abs_add_le b 1; norm_num at *; linarith
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
        have hk : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
        rw [show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_succ, pow_mul] at *
        rw [show ((3 : ℤ) ^ 2) ^ k = 3 ^ k * 3 ^ k by rw [← pow_mul, mul_comm, pow_mul]; ring]
        nlinarith
    · have hs : step (m, b) true = (m + 1, 3 * (b - 3 ^ m) / 2) := by
        have hne : ¬ b % 2 = 0 := by omega
        simp [step, hne]
      rw [hs]
      have hpar : ((3 : ℤ) ^ m) % 2 = 1 := by exact Int.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℤ)))
      have h2 : 2 * (3 * (b - 3 ^ m) / 2) = 3 * (b - 3 ^ m) := by omega
      have : 2 * |3 * (b - 3 ^ m) / 2| ≤ 3 * |b| + 3 * 3 ^ m := by
        rw [show (2 : ℤ) * |3 * (b - 3 ^ m) / 2| = |2 * (3 * (b - 3 ^ m) / 2)| by
          rw [abs_mul, abs_two], h2, abs_mul]
        have := abs_sub b (3 ^ m)
        rw [abs_of_pos (by positivity : (0 : ℤ) < 3 ^ m)] at this
        norm_num; linarith
      simp only [ite_true, one_mul]
      rw [show m + (m + 1) = m + m + 1 by ring, pow_succ, pow_succ, pow_add]
      nlinarith

end CollatzConjecture.PairChainRunShape
