import Mathlib.Tactic

/-
q=14 A^3 receiver, guard-coupled `Small(c)`: arithmetic core.

Context (REPORT_RECEIVER.md §4.3–4.4, part lean-2fdbce0e9a69):
`k = 89591314 (mod 3^18)`, helper `v = (2^28 k - 8601859) / 3^18`,
`c = B(v) = 10 + 144v`, `B = B(k)`.  Under the guard `2^77 ∣ t(k)`
the class parametrises as `c = c_g + 144 * 2^105 * s` with
`c_g = 679102734039140367301724022328282`, the length-81 parity word
of `c` is constant with `o = 40` odd steps, and
`T^81(c) = (3^40 c + r) / 2^81`, `r = 2417853795154304520530150`.
Since `K * 3^40 < 2^81` for `K = 196609`, `K * T^81(c) ≤ c` holds
once `c ≥ 17257888`, in particular on the whole guard progression:
that is `Small(c)` at clock 81.

This file proves the arithmetic: integrality/parametrisation of `v`
on the class, `v < k` (hence `c < B`), the slope inequality, the
threshold, and the `Small(c)` inequality conditional on the affine
`T^81` formula, taken as an explicit hypothesis.  The bridge,
oor-transport, phase and interval interfaces are separate.
-/

namespace Q14ReceiverSmall

/-- Helper value at the class representative. -/
theorem v0_value : (2 ^ 28 * 89591314 - 8601859) / 3 ^ 18 = 62075925 ∧
    (2 ^ 28 * 89591314 - 8601859) % 3 ^ 18 = 0 := by
  decide

/-- Parametrisation: on `k = 89591314 + 3^18 * t` the helper is
integral with `v = 62075925 + 2^28 * t`. -/
theorem v_parametrisation (t : ℕ) :
    8601859 + 3 ^ 18 * (62075925 + 2 ^ 28 * t) =
      2 ^ 28 * (89591314 + 3 ^ 18 * t) := by
  ring

/-- Slope `alpha = 2^28 / 3^18 < 1`, cleared form. -/
theorem alpha_lt_one : 2 ^ 28 < 3 ^ 18 := by norm_num

/-- `v < k` on the whole class, hence `c = B(v) < B(k) = B`. -/
theorem v_lt_k (t : ℕ) :
    62075925 + 2 ^ 28 * t < 89591314 + 3 ^ 18 * t := by
  have h : 2 ^ 28 * t ≤ 3 ^ 18 * t :=
    Nat.mul_le_mul_right t (by norm_num)
  omega

theorem c_lt_B (t : ℕ) :
    10 + 144 * (62075925 + 2 ^ 28 * t) <
      10 + 144 * (89591314 + 3 ^ 18 * t) := by
  have h := v_lt_k t
  omega

/-- Clock-81 slope inequality: `K * 3^40 < 2^81` for `K = 196609`. -/
theorem slope_lt : 196609 * 3 ^ 40 < 2 ^ 81 := by norm_num

/-- Threshold arithmetic: `K * r ≤ (2^81 - K * 3^40) * 17257888`,
so `c ≥ 17257888` suffices for `K * (3^40 c + r) ≤ 2^81 * c`. -/
theorem threshold :
    196609 * 2417853795154304520530150 ≤
      (2 ^ 81 - 196609 * 3 ^ 40) * 17257888 := by
  norm_num

/-- `Small(c)` at clock 81, cleared form: given the affine formula
`2^81 * T81 = 3^40 * c + r` (the constant parity word on the guard
progression, explicit hypothesis), `K * T81 ≤ c` for `c ≥ 17257888`. -/
theorem small_c_of_affine {c T81 : ℕ} (hc : 17257888 ≤ c)
    (hT : 2 ^ 81 * T81 = 3 ^ 40 * c + 2417853795154304520530150) :
    196609 * T81 ≤ c := by
  have hslope := slope_lt
  have hthr := threshold
  nlinarith [hT, hc, hslope, hthr,
    Nat.mul_le_mul_left 196609 hT.le]

/-- The guard representative already exceeds the threshold, and the
progression `c = c_g + 144 * 2^105 * s` stays above it. -/
theorem guard_progression_above (s : ℕ) :
    17257888 ≤ 679102734039140367301724022328282 + 144 * 2 ^ 105 * s := by
  have h : 0 ≤ 144 * 2 ^ 105 * s := Nat.zero_le _
  omega

/-- `c_g = B(v_g)` at the guard representative. -/
theorem cg_value :
    10 + 144 * 4715991208605141439595305710613 =
      679102734039140367301724022328282 := by
  norm_num

end Q14ReceiverSmall
