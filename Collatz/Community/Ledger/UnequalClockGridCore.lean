import Collatz.Community.Ledger.CommonPeriod31Core

/- Unequal-clock exclusion on the expanding
   rational grid, arithmetic core
   (lean-aca38d59d447, section 3 of
   n-4ee0ace044). Proved here: the residual
   bound |3^o c + d J| <= d (2 * 3^i - 2^i)
   from |c| <= d, o <= i, 0 <= J <= 3^i - 2^i;
   slope separation (an integer multiple of w
   with absolute value below w is zero), so
   7 d 3^r < w forces slope and constant to
   match separately once the residual is
   bounded by 7 d 3^r; and the shifted-exit
   exclusion: x + 1 = 2^a 3^b w with
   a + b in {E - 1, E} cannot equal
   3^(E - j) w for 2 <= j <= E, w > 0.
   NOT proved here: the word identity
   2^i T^i x = 3^o x + J with its J bound,
   the upper-arm vertex list, the formal
   trace F >= -1 analysis, and the resulting
   classification a + b in {E - 1, E} itself;
   those enter as explicit hypotheses in the
   package theorem. -/

namespace UnequalClockGridCore

/-- Residual bound: the cleared constant
    `3^o c + d J` is at most `d (2 * 3^i - 2^i)`
    in absolute value. -/
theorem residual_bound (c d J : Int) (o i : Nat)
    (hd : 0 < d) (hc : |c| <= d) (ho : o <= i)
    (hJ0 : 0 <= J)
    (hJ : J <= 3 ^ i - 2 ^ i) :
    |3 ^ o * c + d * J|
      <= d * (2 * 3 ^ i - 2 ^ i) := by
  have hpow : (3 : Int) ^ o <= 3 ^ i := by
    apply pow_le_pow_right₀ (by norm_num) ho
  have h1 : |(3 : Int) ^ o * c| <= d * 3 ^ i := by
    rw [abs_mul]
    have h3o : |(3 : Int) ^ o| = 3 ^ o := by
      rw [abs_pow]; norm_num
    rw [h3o]
    calc 3 ^ o * |c| <= 3 ^ i * d := by
          apply mul_le_mul hpow hc (abs_nonneg c)
            (by positivity)
      _ = d * 3 ^ i := by ring
  have h2 : |d * J| <= d * (3 ^ i - 2 ^ i) := by
    rw [abs_mul, abs_of_pos hd, abs_of_nonneg hJ0]
    exact mul_le_mul_of_nonneg_left hJ hd.le
  calc |3 ^ o * c + d * J|
      <= |(3 : Int) ^ o * c| + |d * J| :=
        abs_add_le _ _
    _ <= d * 3 ^ i + d * (3 ^ i - 2 ^ i) :=
        add_le_add h1 h2
    _ = d * (2 * 3 ^ i - 2 ^ i) := by ring

/-- Slope separation: an integer multiple of
    `w` strictly below `w` in absolute value
    is zero. -/
theorem slope_separation (m w R : Int)
    (hw : 0 < w) (h : m * w = R) (hR : |R| < w) :
    m = 0 ∧ R = 0 := by
  constructor
  · by_contra hm
    have h1 : 1 <= |m| := Int.one_le_abs hm
    have h2 : w <= |R| := by
      rw [← h, abs_mul, abs_of_pos hw]
      calc w = 1 * w := by ring
        _ <= |m| * w :=
            mul_le_mul_of_nonneg_right h1 hw.le
    omega
  · rw [← h]
    simp [show m = 0 from by
      by_contra hm
      have h1 : 1 <= |m| := Int.one_le_abs hm
      have h2 : w <= |R| := by
        rw [← h, abs_mul, abs_of_pos hw]
        calc w = 1 * w := by ring
          _ <= |m| * w :=
              mul_le_mul_of_nonneg_right h1 hw.le
      omega]

/-- With `7 d 3^r < w`, any residual bounded
    by `7 d 3^r` that is an integer multiple
    of `w` vanishes: slope and constant match
    separately. -/
theorem residual_vanishes (m w R d : Int) (r : Nat)
    (hw : 0 < w) (hgrid : 7 * d * 3 ^ r < w)
    (h : m * w = R) (hR : |R| <= 7 * d * 3 ^ r) :
    m = 0 ∧ R = 0 :=
  slope_separation m w R hw h (lt_of_le_of_lt hR hgrid)

/-- Shifted exits are excluded: `2^a 3^b w`
    with `a + b` in `{E - 1, E}` cannot equal
    `3^(E - j) w` for `2 <= j <= E`, `w > 0`.
    Parity forces `a = 0`, then `b = E - j`,
    contradicting `a + b >= E - 1`. -/
theorem shifted_exit_excluded (a b E j w : Nat)
    (hw : 0 < w) (hj : 2 <= j) (hjE : j <= E)
    (hab : a + b = E - 1 ∨ a + b = E)
    (h : 2 ^ a * 3 ^ b * w = 3 ^ (E - j) * w) :
    False := by
  have hcancel : 2 ^ a * 3 ^ b = 3 ^ (E - j) :=
    Nat.mul_right_cancel hw h
  have ha : a = 0 := by
    by_contra ha
    have hEven : Even (2 ^ a * 3 ^ b) := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 :=
        ⟨a - 1, by omega⟩
      rw [pow_succ]
      exact Even.mul_right (even_two.mul_left _)
        _
    rw [hcancel] at hEven
    have hOdd : Odd (3 ^ (E - j)) :=
      Odd.pow (by norm_num)
    exact Nat.not_even_iff_odd.mpr hOdd hEven
  subst ha
  simp at hcancel
  have hb : b = E - j := by
    by_contra hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have := pow_lt_pow_right₀
        (by norm_num : 1 < 3) hlt
      omega
    · have := pow_lt_pow_right₀
        (by norm_num : 1 < 3) hgt
      omega
  omega

/-- Package: given the word-identity residual
    data and the classification as explicit
    hypotheses, shifted exits `3^(E-j) w - 1`
    (2 <= j <= E) admit no grid meeting, and
    the slope residual vanishes. The word
    identity, upper-arm list, trace analysis
    and classification remain unproved inputs. -/
theorem package (a b E j w : Nat) (m R d : Int)
    (r : Nat) (hw : 0 < w) (hj : 2 <= j)
    (hjE : j <= E)
    (hab : a + b = E - 1 ∨ a + b = E)
    (hgrid : 7 * d * 3 ^ r < (w : Int))
    (hres : m * (w : Int) = R)
    (hR : |R| <= 7 * d * 3 ^ r)
    (hmeet : 2 ^ a * 3 ^ b * w
      = 3 ^ (E - j) * w) :
    m = 0 ∧ R = 0 ∧ False :=
  ⟨(residual_vanishes m (w : Int) R d r
      (by exact_mod_cast hw) hgrid hres hR).1,
   (residual_vanishes m (w : Int) R d r
      (by exact_mod_cast hw) hgrid hres hR).2,
   shifted_exit_excluded a b E j w hw hj hjE
     hab hmeet⟩

end UnequalClockGridCore
