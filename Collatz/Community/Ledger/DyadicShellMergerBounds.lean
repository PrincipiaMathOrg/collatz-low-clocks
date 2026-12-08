import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.DyadicPrefixBounds

open Function

/-- A sharper universal affine bound; equality occurs at one odd step. -/
theorem scaled_iterate_six_le_slope_mul (t n : ℕ) :
    6 * 2 ^ t * shortcutStep^[t] n ≤
      shortcutSlope t n * (6 * n + 2 ^ t) := by
  induction t generalizing n with
  | zero => simp [shortcutSlope]
  | succ t ih =>
    cases t with
    | zero =>
      change 6 * 2 * shortcutStep n ≤
        ((if Even n then 1 else 3) * 1) * (6 * n + 2)
      by_cases hn : Even n
      · have hm : 2 * shortcutStep n = n := by
          rw [shortcutStep, ite_eq_left hn]
          rw [Nat.even_iff] at hn
          omega
        simp only [hn, ite_true, one_mul]
        nlinarith only [hm]
      · have hm : 2 * shortcutStep n = 3 * n + 1 := by
          rw [shortcutStep, ite_eq_right hn]
          rw [Nat.even_iff] at hn
          omega
        simp only [hn, ite_false, mul_one]
        nlinarith only [hm]
    | succ r =>
      let m := shortcutStep n
      let s := shortcutSlope (r + 1) m
      have him : 2 * (6 * 2 ^ (r + 1) * shortcutStep^[r + 1] m) ≤
          2 * (s * (6 * m + 2 ^ (r + 1))) :=
        Nat.mul_le_mul_left 2 (ih m)
      have hleft : 6 * 2 ^ (r + 1 + 1) * shortcutStep^[r + 1 + 1] n =
          2 * (6 * 2 ^ (r + 1) * shortcutStep^[r + 1] m) := by
        rw [pow_succ, iterate_succ_apply]
        dsimp [m]
        ring
      rw [hleft]
      by_cases hn : Even n
      · have hm : 2 * m = n := by
          dsimp [m]
          rw [shortcutStep, ite_eq_left hn]
          rw [Nat.even_iff] at hn
          omega
        have hsl : shortcutSlope (r + 1 + 1) n = s := by
          change (if Even n then 1 else 3) * s = s
          simp [hn]
        have hsm := congrArg (fun q : ℕ => s * q) hm
        rw [hsl, show (2 : ℕ) ^ (r + 1 + 1) = 2 ^ (r + 1) * 2 from pow_succ 2 (r + 1)]
        nlinarith only [him, hsm]
      · have hm : 2 * m = 3 * n + 1 := by
          dsimp [m]
          rw [shortcutStep, ite_eq_right hn]
          rw [Nat.even_iff] at hn
          omega
        have hsl : shortcutSlope (r + 1 + 1) n = 3 * s := by
          change (if Even n then 1 else 3) * s = 3 * s
          simp [hn]
        have hsm := congrArg (fun q : ℕ => s * q) hm
        have hp : 2 ≤ (2 : ℕ) ^ (r + 1) := by
          rw [pow_succ]
          have hpos : 0 < (2 : ℕ) ^ r := by positivity
          omega
        have hsp := Nat.mul_le_mul_left s hp
        rw [hsl, show (2 : ℕ) ^ (r + 1 + 1) = 2 ^ (r + 1) * 2 from pow_succ 2 (r + 1)]
        nlinarith only [him, hsm, hsp]

/-- The strict normalized bound used in the original shell-horizon argument. -/
theorem scaled_iterate_lt_slope_mul_add_pow (t n : ℕ) :
    2 ^ t * shortcutStep^[t] n <
      shortcutSlope t n * (n + 2 ^ t) := by
  have h := scaled_iterate_six_le_slope_mul t n
  have hpos : 0 < shortcutSlope t n * 2 ^ t :=
    Nat.mul_pos (shortcutSlope_pos t n) (by positivity)
  nlinarith only [h, hpos]

end CollatzConjecture.DyadicPrefixBounds



namespace CollatzConjecture.DyadicShellBalance

open Function

/-- Two half-open consecutive-power shells cannot contain the same value. -/
theorem exponent_eq_of_common_power_shell {P q a b : ℕ}
    (ha₀ : 3 ^ a * P ≤ q) (ha₁ : q < 3 ^ (a + 1) * P)
    (hb₀ : 3 ^ b * P ≤ q) (hb₁ : q < 3 ^ (b + 1) * P) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hp : 3 ^ (a + 1) ≤ 3 ^ b :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hq : 3 ^ (a + 1) * P ≤ q :=
      le_trans (Nat.mul_le_mul_right P hp) hb₀
    omega
  · have hp : 3 ^ (b + 1) ≤ 3 ^ a :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hq : 3 ^ (b + 1) * P ≤ q :=
      le_trans (Nat.mul_le_mul_right P hp) ha₀
    omega

/-- Shell-balanced collisions through the binary clock plus two.
The needed uniform prefix estimate is proved in this module. -/
theorem oddCount_eq_of_same_shell_le_add_two
    {k t n m : ℕ} (hn₀ : 2 ^ k ≤ n) (hn₁ : n < 2 ^ (k + 1))
    (hm₀ : 2 ^ k ≤ m) (hm₁ : m < 2 ^ (k + 1))
    (ht : t ≤ k + 2) (hmeet : shortcutStep^[t] n = shortcutStep^[t] m) :
    shortcutOddCount t n = shortcutOddCount t m := by
  let P := 2 ^ k
  have hP : 0 < P := by dsimp [P]; positivity
  have htop : 2 ^ (k + 1) = 2 * P := by dsimp [P]; ring
  have hpow : 2 ^ t ≤ 4 * P := by
    calc
      2 ^ t ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) ht
      _ = 4 * P := by dsimp [P]; ring
  have bounds (x : ℕ) (hx₀ : P ≤ x) (hx₁ : x < 2 * P) :
      3 ^ shortcutOddCount t x * (6 * P) ≤ 6 * 2 ^ t * shortcutStep^[t] x ∧
      6 * 2 ^ t * shortcutStep^[t] x <
        3 ^ (shortcutOddCount t x + 1) * (6 * P) := by
    have hsmall : 6 * x + 2 ^ t < 18 * P := by omega
    constructor
    · calc
        3 ^ shortcutOddCount t x * (6 * P) =
            6 * (shortcutSlope t x * P) := by
          rw [shortcutSlope_eq_three_pow]
          ring
        _ ≤ 6 * (shortcutSlope t x * x) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hx₀)
        _ ≤ 6 * (2 ^ t * shortcutStep^[t] x) :=
          Nat.mul_le_mul_left 6 (shortcutSlope_mul_le_shortcutIterate t x)
        _ = _ := by ring
    · calc
        6 * 2 ^ t * shortcutStep^[t] x ≤ shortcutSlope t x * (6 * x + 2 ^ t) :=
          DyadicPrefixBounds.scaled_iterate_six_le_slope_mul t x
        _ < shortcutSlope t x * (18 * P) :=
          Nat.mul_lt_mul_of_pos_left hsmall (shortcutSlope_pos t x)
        _ = 3 ^ (shortcutOddCount t x + 1) * (6 * P) := by
          rw [shortcutSlope_eq_three_pow, pow_succ]
          ring
  have hn := bounds n hn₀ (by simpa only [htop] using hn₁)
  have hm := bounds m hm₀ (by simpa only [htop] using hm₁)
  rw [← hmeet] at hm
  exact exponent_eq_of_common_power_shell hn.1 hn.2 hm.1 hm.2

/-- In particular, collisions at or before the shell's binary clock are balanced. -/
theorem oddCount_eq_of_same_shell
    {k t n m : ℕ} (hn₀ : 2 ^ k ≤ n) (hn₁ : n < 2 ^ (k + 1))
    (hm₀ : 2 ^ k ≤ m) (hm₁ : m < 2 ^ (k + 1))
    (ht : t ≤ k) (hmeet : shortcutStep^[t] n = shortcutStep^[t] m) :
    shortcutOddCount t n = shortcutOddCount t m :=
  oddCount_eq_of_same_shell_le_add_two hn₀ hn₁ hm₀ hm₁ (by omega) hmeet

/-- Later synchronous mergers need not be balanced, even within one dyadic shell. -/
theorem late_unbalanced_merger_example :
    (2 : ℕ) ^ 3 ≤ 8 ∧ 8 < 2 ^ (3 + 1) ∧
    (2 : ℕ) ^ 3 ≤ 9 ∧ 9 < 2 ^ (3 + 1) ∧
    shortcutStep^[12] 8 = 2 ∧ shortcutStep^[12] 9 = 2 ∧
    shortcutOddCount 12 8 = 5 ∧ shortcutOddCount 12 9 = 6 := by
  decide

end CollatzConjecture.DyadicShellBalance
