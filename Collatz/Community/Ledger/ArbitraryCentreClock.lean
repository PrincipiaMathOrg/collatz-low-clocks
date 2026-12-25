import Mathlib
import Collatz.Community.Ledger.ArbitraryCentreReduction

/-!
# Clock classification for the arbitrary-centre reduction

Slice of note n-f3b8f89f73 (part lean-1bdc31e94ffe), on top of the landed
abstract core `ArbitraryCentreReduction`.

Slopes of affine labels are `2 ^ d * 3 ^ t` with *signed* integer exponents:
before release `d = J - j ≥ 0`, after release (`j = J + s`) `d = -s`. This
file proves:

* `two_three_zpow_inj`: `2 ^ m * 3 ^ n = 2 ^ m' * 3 ^ n'` in `ℚ` (integer
  exponents) forces `m = m'` and `n = n'` (via `padicValRat` at 2 and 3).
* `clock_classify`, `clock_pre`, `clock_post`, `clock_mixed`: equal slopes at
  clocks `j, l` against release clocks `J, r` force `J - j = r - l` and equal
  3-exponents; a pre-release clock meets only a pre-release clock with the
  same lag, a post-release clock only a post-release clock with the same
  overshoot `s`, and the mixed cases collapse to the boundary `j = J, l = r`.
* `post_release_slopes`: `3 ^ t / 2 ^ s = 3 ^ t' / 2 ^ s'` forces `s = s'`,
  `t = t'`.
* `case_one_unique`: case (I) of the note. If `x + 3 ^ e U = β + 3 ^ c U`
  with `e, c ≥ -2` and `|U| > 9 (|β| + |x|) / 2`, then `c = e` and `β = x`.

The affine-label instantiation for the seven shells, the general-`s`
classification of the exceptional equation, transient constants and
exotic-cycle exclusion are NOT proved here. Neither open step is discharged.
-/

namespace ArbitraryCentreClock

-- Landing of dry run 17924fc184b8471a942f0fc50d73471f.

private lemma pvr_zpow (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (k : ℤ) :
    padicValRat p (q ^ k) = k * padicValRat p q := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, padicValRat.pow]
    all_goals (try exact hq)
  · rw [zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow]
    all_goals (try exact hq)
    all_goals (push_cast; ring)

private lemma pvr_self (p : ℕ) [hp : Fact p.Prime] : padicValRat p (p : ℚ) = 1 :=
  padicValRat.self hp.out.one_lt

private lemma pvr_other (p n : ℕ) [Fact p.Prime] (h : ¬ p ∣ n) :
    padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]
  rfl

instance fact_prime_three' : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- 2-adic valuation of `2 ^ m * 3 ^ n`. -/
theorem val_two (m n : ℤ) : padicValRat 2 ((2 : ℚ) ^ m * 3 ^ n) = m := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast pvr_self 2
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by exact_mod_cast pvr_other 2 3 (by norm_num)
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    pvr_zpow 2 (by norm_num) m, pvr_zpow 2 (by norm_num) n, h2, h3]
  ring

/-- 3-adic valuation of `2 ^ m * 3 ^ n`. -/
theorem val_three (m n : ℤ) : padicValRat 3 ((2 : ℚ) ^ m * 3 ^ n) = n := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by exact_mod_cast pvr_other 3 2 (by norm_num)
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by exact_mod_cast pvr_self 3
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    pvr_zpow 3 (by norm_num) m, pvr_zpow 3 (by norm_num) n, h2, h3]
  ring

/-- Unique factorisation of `2 ^ m * 3 ^ n` with integer exponents. -/
theorem two_three_zpow_inj {m n m' n' : ℤ}
    (h : (2 : ℚ) ^ m * 3 ^ n = 2 ^ m' * 3 ^ n') : m = m' ∧ n = n' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (padicValRat 2) h
    rwa [val_two, val_two] at this
  · have := congrArg (padicValRat 3) h
    rwa [val_three, val_three] at this

/-- **Clock classification.** Slopes `2 ^ (J - j) 3 ^ t` and
`2 ^ (r - l) 3 ^ t'` (signed lags) are equal only when the signed lags agree
and the 3-exponents agree. -/
theorem clock_classify {J j r l : ℕ} {t t' : ℤ}
    (h : (2 : ℚ) ^ ((J : ℤ) - j) * 3 ^ t = 2 ^ ((r : ℤ) - l) * 3 ^ t') :
    (J : ℤ) - j = (r : ℤ) - l ∧ t = t' :=
  two_three_zpow_inj h

/-- Pre-release meeting: `j ≤ J` forces `l ≤ r` with the same lag. -/
theorem clock_pre {J j r l : ℕ} {t t' : ℤ}
    (h : (2 : ℚ) ^ ((J : ℤ) - j) * 3 ^ t = 2 ^ ((r : ℤ) - l) * 3 ^ t')
    (hj : j ≤ J) : l ≤ r ∧ J - j = r - l ∧ t = t' := by
  obtain ⟨h1, h2⟩ := clock_classify h
  exact ⟨by omega, by omega, h2⟩

/-- Post-release meeting: `J ≤ j` forces `r ≤ l` with the same overshoot. -/
theorem clock_post {J j r l : ℕ} {t t' : ℤ}
    (h : (2 : ℚ) ^ ((J : ℤ) - j) * 3 ^ t = 2 ^ ((r : ℤ) - l) * 3 ^ t')
    (hj : J ≤ j) : r ≤ l ∧ j - J = l - r ∧ t = t' := by
  obtain ⟨h1, h2⟩ := clock_classify h
  exact ⟨by omega, by omega, h2⟩

/-- Mixed cases collapse to the boundary. -/
theorem clock_mixed {J j r l : ℕ} {t t' : ℤ}
    (h : (2 : ℚ) ^ ((J : ℤ) - j) * 3 ^ t = 2 ^ ((r : ℤ) - l) * 3 ^ t')
    (hj : j ≤ J) (hl : r ≤ l) : j = J ∧ l = r := by
  obtain ⟨h1, -⟩ := clock_classify h
  exact ⟨by omega, by omega⟩

/-- Post-release slopes `3 ^ t / 2 ^ s`: equality forces equal overshoot and
equal 3-exponent. -/
theorem post_release_slopes {s s' : ℕ} {t t' : ℤ}
    (h : (3 : ℚ) ^ t / 2 ^ s = 3 ^ t' / 2 ^ s') : s = s' ∧ t = t' := by
  have h' : (2 : ℚ) ^ (-(s : ℤ)) * 3 ^ t = 2 ^ (-(s' : ℤ)) * 3 ^ t' := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_mul_eq_div, inv_mul_eq_div]
    exact h
  obtain ⟨h1, h2⟩ := two_three_zpow_inj h'
  exact ⟨by omega, h2⟩

/-- Distinct powers `3 ^ e`, `3 ^ c` with `e, c ≥ -2` differ by at least `2/9`. -/
theorem three_zpow_gap {e c : ℤ} (he : -2 ≤ e) (hc : -2 ≤ c) (hne : c ≠ e) :
    (2 : ℚ) / 9 ≤ |(3 : ℚ) ^ e - 3 ^ c| := by
  have key : ∀ a b : ℤ, -2 ≤ a → a < b → (2 : ℚ) / 9 ≤ (3 : ℚ) ^ b - 3 ^ a := by
    intro a b ha hab
    have hsplit : (3 : ℚ) ^ b = 3 ^ a * 3 ^ (b - a) := by
      rw [← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
      congr 1
      ring
    have h3 : (3 : ℚ) ≤ 3 ^ (b - a) := by
      have : (3 : ℚ) ^ (1 : ℤ) ≤ 3 ^ (b - a) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa using this
    have h9 : (1 : ℚ) / 9 ≤ 3 ^ a :=
      calc (1 : ℚ) / 9 = 3 ^ (-2 : ℤ) := by norm_num
        _ ≤ 3 ^ a := zpow_le_zpow_right₀ (by norm_num) ha
    rw [hsplit]
    nlinarith [mul_nonneg (sub_nonneg.mpr h9) (sub_nonneg.mpr h3)]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := key c e hc hlt
    rw [abs_of_nonneg (by linarith)]
    exact this
  · have := key e c he hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this

/-- **Case (I) uniqueness.** A pre-release meeting at the release clocks,
`x + 3 ^ e U = β + 3 ^ c U` with `e, c ≥ -2`, at an address with
`9 (|β| + |x|) < 2 |U|`, forces `c = e` (i.e. `b + o_r = e`) and `β = x`
(i.e. `β_r = x`). -/
theorem case_one_unique {x β U : ℚ} {e c : ℤ} (he : -2 ≤ e) (hc : -2 ≤ c)
    (hcontact : x + (3 : ℚ) ^ e * U = β + 3 ^ c * U)
    (hU : 9 * (|β| + |x|) < 2 * |U|) : c = e ∧ β = x := by
  have hce : c = e := by
    by_contra hne
    have hgap := three_zpow_gap he hc hne
    have heq : ((3 : ℚ) ^ e - 3 ^ c) * U = β - x := by linear_combination hcontact
    have h1 : |(3 : ℚ) ^ e - 3 ^ c| * |U| = |β - x| := by rw [← abs_mul, heq]
    have h2 : |β - x| ≤ |β| + |x| := abs_sub β x
    have h3 : (2 : ℚ) / 9 * |U| ≤ |(3 : ℚ) ^ e - 3 ^ c| * |U| :=
      mul_le_mul_of_nonneg_right hgap (abs_nonneg U)
    linarith
  subst hce
  exact ⟨rfl, by linarith⟩

end ArbitraryCentreClock
