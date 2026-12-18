import Mathlib
import Collatz.Community.Ledger.BalancedParityWalk
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative
import Collatz.Community.Ledger.C2SimultaneousBankPhase

/-!
# Balanced parity survival in every late `C₂` binary band

Completes the Lean formalization of the balanced parity leading-floor construction
from findings note `n-23435836e7` (@kelvinleung, part `lean-26eca1cd3c1c`), building
on `Collatz.Community.BalancedParityWalk` (@mali).

Proved here (sorry-free, standard axioms):
* `T_eq_shortcutStep`: relates `BalancedParityWalk.T` to `CollatzConjecture.shortcutStep`.
* `aInc`, `bInc`, `aInc_ge`, `bInc_add_three_ge`: per-arm incremental odd counts along
  the deterministic balanced parity walk from `(6, -523)`.
* `lower_slope_bound`, `upper_slope_bound`: exact integer leading-slope lower bounds
  matching `(3^5 / 2^12) · (9/8)^k / 2` and `(9 · 3^9 / 2^12) · (9/8)^k / 54`.
* `prefix12_lower`, `prefix12_upper`, `ext45_lower`, `ext45_upper`, `ext_lower_all`,
  `ext_upper_all`: exact replay of the initial 12 steps and the first 45 extensions
  (covering the 42 extensions of `n-23435836e7`), followed by the uniform asymptotic bound.
* `liftState`, `liftRes`, `lift_lower_bound`, `lift_upper_bound`: constructive binary
  lift modulo `2^(12 + n)` realizing the walk's chosen parity pair on both arms `B`
  and `9B - 1`, with exact affine lower bounds at every prefix clock.
* `nine_pow_nineteen_gt` (`9^19 > 2^60`), `nine_pow_eighteen_gt` (`9^18 > 2^57`),
  and `binary_band_survival`: at `D = ⌈19L/20⌉` for every `L ≥ 2740`, every lift
  `B ∈ [2^L, 2^(L+1))` with `B % 2^D = liftRes (D - 12)` has:
  - `drops (4*B - 1) (Nat.size (4*B - 1)) (4*B - 1) = false` (source `4B - 1` live);
  - `ResistantTwoBlockNative.forwardCheck B B = false`;
  - `ResistantTwoBlockNative.forwardCheck B (9*B - 1) = false`;
  - `TriplingMersenneSupport.S B` whenever `B % 9 = 1`.
* `c2_band_joint_survival` and `c2_band_joint_count`: CRT combination with
  `C2SimultaneousBankPhase.simultaneous_bank_rejection`, yielding at least
  `2^(L - D) / (3^47 + 27*(L + 2))` distinct parents in `C₂ ∩ S ∩ [2^L, 2^(L+1))`
  that miss both `forwardCheck` tests and both single-block `bank` tests.
-/

namespace CollatzConjecture.BalancedParitySurvival

open Function
open Collatz.Community.BalancedParityWalk
open TriplingOneFamilySparseRequests

/-- `BalancedParityWalk.T` is identical to `CollatzConjecture.shortcutStep`. -/
theorem T_eq_shortcutStep (n : ℕ) : T n = shortcutStep n := by
  unfold T shortcutStep
  by_cases h : Even n
  · have h0 : n % 2 = 0 := Nat.even_iff.mp h
    simp [h, h0]
  · have h1 : n % 2 ≠ 0 := fun h0 => h (Nat.even_iff.mpr h0)
    simp [h, h1]

theorem T_iter_eq_shortcutStep (k n : ℕ) : T^[k] n = shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, T_eq_shortcutStep]
    exact ih (shortcutStep n)

/-- Every shortcut step at worst halves its input. -/
theorem one_halving (x : ℕ) : x ≤ 2 * shortcutStep x := by
  unfold shortcutStep
  by_cases h : Even x
  · rw [ite_eq_left h]
    have h0 := Nat.even_iff.mp h
    omega
  · rw [ite_eq_right h]
    have h1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    omega

theorem halving_lower (s x : ℕ) : x ≤ 2 ^ s * shortcutStep^[s] x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
    calc x ≤ 2 * shortcutStep x := one_halving x
      _ ≤ 2 * (2 ^ s * shortcutStep^[s] (shortcutStep x)) :=
          Nat.mul_le_mul_left 2 (ih (shortcutStep x))

/-- Incremental odd count on the lower arm `X` over the first `n` walk extensions. -/
def aInc : ℕ → ℕ
  | 0 => 0
  | n + 1 => aInc n + if (choose (walk n).1 (walk n).2).1 then 1 else 0

/-- Incremental odd count on the upper arm `Y` over the first `n` walk extensions. -/
def bInc : ℕ → ℕ
  | 0 => 0
  | n + 1 => bInc n + if (choose (walk n).1 (walk n).2).2 then 1 else 0

theorem aInc_add_bInc (n : ℕ) : aInc n + bInc n = oddTotal n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [aInc, bInc, oddTotal, oddInc]
    omega

theorem walk_d_eq (n : ℕ) : (walk n).1 = 6 + (bInc n : ℤ) - (aInc n : ℤ) := by
  induction n with
  | zero => simp [walk, aInc, bInc]
  | succ n ih =>
    change (next (walk n)).1 = _
    unfold next
    simp only [aInc, bInc]
    have hch : choose (walk n).1 (walk n).2 = (true, true) ∨
        choose (walk n).1 (walk n).2 = (true, false) ∨
        choose (walk n).1 (walk n).2 = (false, true) := by
      unfold choose
      split_ifs <;> simp
    rcases hch with h | h | h <;> rw [h] <;> simp [step, ih] <;> omega

theorem oddInc_ge_one (n : ℕ) : 1 ≤ oddInc n := by
  rw [oddInc_eq]; omega

theorem oddTotal_add_ge (m r : ℕ) : oddTotal m + r ≤ oddTotal (m + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := oddInc_ge_one (m + r)
    change oddTotal m + (r + 1) ≤ oddTotal (m + r) + oddInc (m + r)
    omega

theorem oddTotal_ge_rem (k r : ℕ) : 4 * k + r ≤ oddTotal (3 * k + r) := by
  have h1 := oddTotal_ge k
  have h2 := oddTotal_add_ge (3 * k) r
  omega

/-- Per-arm lower-arm odd count bound for `n = 3k + r` (`0 ≤ r < 3`). -/
theorem aInc_ge (k r : ℕ) (hr : r < 3) :
    2 * k + (if r = 2 then 1 else 0) ≤ aInc (3 * k + r) := by
  have htot := oddTotal_ge_rem k r
  have hsum := aInc_add_bInc (3 * k + r)
  have hd := walk_d_eq (3 * k + r)
  have hdb := walk_d_bounds (3 * k + r)
  split_ifs <;> omega

/-- Per-arm upper-arm odd count bound for `n = 3k + r` (`0 ≤ r < 3`), uniform for all `k ≥ 0`. -/
theorem bInc_add_three_ge (k r : ℕ) (hr : r < 3) :
    2 * k + (if r = 2 then 1 else 0) ≤ bInc (3 * k + r) + 3 := by
  have htot := oddTotal_ge_rem k r
  have hsum := aInc_add_bInc (3 * k + r)
  have hd := walk_d_eq (3 * k + r)
  have hdb := walk_d_bounds (3 * k + r)
  split_ifs <;> omega

/-- Exact integer form of the lower-arm leading slope bound `(3^5 / 2^12) · (9/8)^k / 2`. -/
theorem lower_slope_bound (k r : ℕ) (hr : r < 3) :
    3 ^ 5 * 9 ^ k * 2 ^ (3 * k + r) ≤ 2 * 3 ^ (5 + aInc (3 * k + r)) * 8 ^ k := by
  have ha := aInc_ge k r hr
  have hpow : 2 ^ r * 9 ^ k ≤ 2 * 3 ^ (aInc (3 * k + r)) := by
    have h9 : (9 : ℕ) ^ k = 3 ^ (2 * k) := by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    rw [h9]
    interval_cases r
    · simp only [ite_eq_right (by decide : (0 : ℕ) ≠ 2), add_zero] at ha
      calc 2 ^ 0 * 3 ^ (2 * k) = 3 ^ (2 * k) := by simp
        _ ≤ 3 ^ aInc (3 * k + 0) := Nat.pow_le_pow_right (by decide) ha
        _ ≤ 2 * 3 ^ aInc (3 * k + 0) := by omega
    · simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 2), add_zero] at ha
      calc 2 ^ 1 * 3 ^ (2 * k) = 2 * 3 ^ (2 * k) := by simp
        _ ≤ 2 * 3 ^ aInc (3 * k + 1) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ha)
    · have ha2 : 2 * k + 1 ≤ aInc (3 * k + 2) := by simpa using ha
      have h3 : 3 ^ (2 * k + 1) ≤ 3 ^ aInc (3 * k + 2) := Nat.pow_le_pow_right (by decide) ha2
      rw [pow_succ] at h3
      calc 2 ^ 2 * 3 ^ (2 * k) = 4 * 3 ^ (2 * k) := by norm_num
        _ ≤ 2 * (3 ^ (2 * k) * 3) := by omega
        _ ≤ 2 * 3 ^ aInc (3 * k + 2) := Nat.mul_le_mul_left 2 h3
  have h28 : (2 : ℕ) ^ (3 * k + r) = 8 ^ k * 2 ^ r := by
    rw [pow_add, pow_mul]; norm_num
  rw [h28, pow_add 3 5]
  calc 3 ^ 5 * 9 ^ k * (8 ^ k * 2 ^ r)
      = 3 ^ 5 * (2 ^ r * 9 ^ k) * 8 ^ k := by ring
    _ ≤ 3 ^ 5 * (2 * 3 ^ aInc (3 * k + r)) * 8 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = 2 * (3 ^ 5 * 3 ^ aInc (3 * k + r)) * 8 ^ k := by ring

/-- Exact integer form of the upper-arm leading slope bound `(9 · 3^9 / 2^12) · (9/8)^k / 54`. -/
theorem upper_slope_bound (k r : ℕ) (hr : r < 3) :
    (9 * 3 ^ 9) * 9 ^ k * 2 ^ (3 * k + r) ≤ 54 * (9 * 3 ^ (9 + bInc (3 * k + r))) * 8 ^ k := by
  have hb := bInc_add_three_ge k r hr
  have hpow : 2 ^ r * 9 ^ k ≤ 54 * 3 ^ (bInc (3 * k + r)) := by
    have h9 : (9 : ℕ) ^ k = 3 ^ (2 * k) := by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    have h54 : 54 * 3 ^ bInc (3 * k + r) = 2 * 3 ^ (bInc (3 * k + r) + 3) := by
      rw [pow_add]; norm_num; ring
    rw [h9, h54]
    interval_cases r
    · simp only [ite_eq_right (by decide : (0 : ℕ) ≠ 2), add_zero] at hb
      calc 2 ^ 0 * 3 ^ (2 * k) = 3 ^ (2 * k) := by simp
        _ ≤ 3 ^ (bInc (3 * k + 0) + 3) := Nat.pow_le_pow_right (by decide) hb
        _ ≤ 2 * 3 ^ (bInc (3 * k + 0) + 3) := by omega
    · simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 2), add_zero] at hb
      calc 2 ^ 1 * 3 ^ (2 * k) = 2 * 3 ^ (2 * k) := by simp
        _ ≤ 2 * 3 ^ (bInc (3 * k + 1) + 3) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hb)
    · have hb2 : 2 * k + 1 ≤ bInc (3 * k + 2) + 3 := by simpa using hb
      have h3 : 3 ^ (2 * k + 1) ≤ 3 ^ (bInc (3 * k + 2) + 3) :=
        Nat.pow_le_pow_right (by decide) hb2
      rw [pow_succ] at h3
      calc 2 ^ 2 * 3 ^ (2 * k) = 4 * 3 ^ (2 * k) := by norm_num
        _ ≤ 2 * (3 ^ (2 * k) * 3) := by omega
        _ ≤ 2 * 3 ^ (bInc (3 * k + 2) + 3) := Nat.mul_le_mul_left 2 h3
  have h28 : (2 : ℕ) ^ (3 * k + r) = 8 ^ k * 2 ^ r := by
    rw [pow_add, pow_mul]; norm_num
  rw [h28, pow_add 3 9]
  calc 9 * 3 ^ 9 * 9 ^ k * (8 ^ k * 2 ^ r)
      = (9 * 3 ^ 9) * (2 ^ r * 9 ^ k) * 8 ^ k := by ring
    _ ≤ (9 * 3 ^ 9) * (54 * 3 ^ bInc (3 * k + r)) * 8 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = 54 * (9 * (3 ^ 9 * 3 ^ bInc (3 * k + r))) * 8 ^ k := by ring

/-- Exact upper-arm slope bound in the `2 * 3^b ≥ 2^j` form (used for `4B - 1` survival). -/
theorem upper_slope_eight (k r : ℕ) (hr : r < 3) :
    3 ^ 9 * 9 ^ k * 2 ^ (3 * k + r) ≤ 54 * 3 ^ (9 + bInc (3 * k + r)) * 8 ^ k := by
  have h := upper_slope_bound k r hr
  have h' : 9 * (3 ^ 9 * 9 ^ k * 2 ^ (3 * k + r)) ≤
      9 * (54 * 3 ^ (9 + bInc (3 * k + r)) * 8 ^ k) := by
    linarith
  exact Nat.le_of_mul_le_mul_left h' (by decide)

/-- First 45 extensions: exact check of lower-arm slope `196609 * 3^(5 + aInc n) > 2^(12 + n)`. -/
theorem ext45_lower : ∀ n < 45, 2 ^ (12 + n) < 196609 * 3 ^ (5 + aInc n) := by
  decide +kernel

/-- First 45 extensions: exact check of upper-arm slope `2 * 3^(9 + bInc n) ≥ 2^(12 + n)`. -/
theorem ext45_upper : ∀ n < 45, 2 ^ (12 + n) ≤ 2 * 3 ^ (9 + bInc n) := by
  decide +kernel

/-- Lower-arm slope clears the forward fee at every walk extension `n ≥ 0`. -/
theorem ext_lower_all (n : ℕ) : 2 ^ (12 + n) < 196609 * 3 ^ (5 + aInc n) := by
  let k := n / 3
  let r := n % 3
  have hr : r < 3 := Nat.mod_lt n (by decide)
  have hn : n = 3 * k + r := (Nat.div_add_mod n 3).symm
  rw [hn]
  have hsb := lower_slope_bound k r hr
  have h89 : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by decide) k
  have hmain : 2 * 2 ^ (12 + (3 * k + r)) * 8 ^ k <
      2 * (196609 * 3 ^ (5 + aInc (3 * k + r))) * 8 ^ k := by
    calc 2 * 2 ^ (12 + (3 * k + r)) * 8 ^ k
        = 8192 * 8 ^ k * 2 ^ (3 * k + r) := by rw [pow_add]; norm_num; ring
      _ < 196609 * 3 ^ 5 * 8 ^ k * 2 ^ (3 * k + r) := by
          have hpos : 0 < 8 ^ k * 2 ^ (3 * k + r) := by positivity
          have hc : (8192 : ℕ) < 196609 * 3 ^ 5 := by norm_num
          have := Nat.mul_lt_mul_of_pos_right hc hpos
          linarith
      _ ≤ 196609 * 3 ^ 5 * 9 ^ k * 2 ^ (3 * k + r) := by
          have := Nat.mul_le_mul_left (196609 * 3 ^ 5) (Nat.mul_le_mul_right (2 ^ (3 * k + r)) h89)
          linarith
      _ = 196609 * (3 ^ 5 * 9 ^ k * 2 ^ (3 * k + r)) := by ring
      _ ≤ 196609 * (2 * 3 ^ (5 + aInc (3 * k + r)) * 8 ^ k) := Nat.mul_le_mul_left _ hsb
      _ = 2 * (196609 * 3 ^ (5 + aInc (3 * k + r))) * 8 ^ k := by ring
  have hdiv := Nat.lt_of_mul_lt_mul_right hmain
  omega

/-- Upper-arm slope clears the `4B - 1` survival floor at every walk extension `n ≥ 0`. -/
theorem ext_upper_all (n : ℕ) : 2 ^ (12 + n) ≤ 2 * 3 ^ (9 + bInc n) := by
  by_cases h45 : n < 45
  · exact ext45_upper n h45
  · let k := n / 3
    let r := n % 3
    have hr : r < 3 := Nat.mod_lt n (by decide)
    have hn : n = 3 * k + r := (Nat.div_add_mod n 3).symm
    have hk : 15 ≤ k := by dsimp [k]; omega
    rw [hn]
    have hsb := upper_slope_eight k r hr
    have hbase : 54 * 4096 * 8 ^ 15 ≤ 2 * 3 ^ 9 * 9 ^ 15 := by norm_num
    have hpow : 54 * 4096 * 8 ^ k ≤ 2 * 3 ^ 9 * 9 ^ k := by
      have he : k = 15 + (k - 15) := (Nat.add_sub_of_le hk).symm
      rw [he, pow_add 8, pow_add 9]
      have h89 : 8 ^ (k - 15) ≤ 9 ^ (k - 15) := Nat.pow_le_pow_left (by decide) _
      calc 54 * 4096 * (8 ^ 15 * 8 ^ (k - 15))
          = (54 * 4096 * 8 ^ 15) * 8 ^ (k - 15) := by ring
        _ ≤ (2 * 3 ^ 9 * 9 ^ 15) * 8 ^ (k - 15) := Nat.mul_le_mul_right _ hbase
        _ ≤ (2 * 3 ^ 9 * 9 ^ 15) * 9 ^ (k - 15) := Nat.mul_le_mul_left _ h89
        _ = 2 * 3 ^ 9 * (9 ^ 15 * 9 ^ (k - 15)) := by ring
    have hmain : 54 * 2 ^ (12 + (3 * k + r)) * 8 ^ k ≤
        54 * (2 * 3 ^ (9 + bInc (3 * k + r))) * 8 ^ k := by
      calc 54 * 2 ^ (12 + (3 * k + r)) * 8 ^ k
          = (54 * 4096 * 8 ^ k) * 2 ^ (3 * k + r) := by rw [pow_add]; norm_num; ring
        _ ≤ (2 * 3 ^ 9 * 9 ^ k) * 2 ^ (3 * k + r) := Nat.mul_le_mul_right _ hpow
        _ = 2 * (3 ^ 9 * 9 ^ k * 2 ^ (3 * k + r)) := by ring
        _ ≤ 2 * (54 * 3 ^ (9 + bInc (3 * k + r)) * 8 ^ k) := Nat.mul_le_mul_left 2 hsb
        _ = 54 * (2 * 3 ^ (9 + bInc (3 * k + r))) * 8 ^ k := by ring
    have h8pos : 0 < 8 ^ k := by positivity
    have h1 := Nat.le_of_mul_le_mul_right hmain h8pos
    exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 54)

/-- Initial 12 steps on the lower arm `B = 4096 m + 1370`. -/
theorem prefix12_lower (m j : ℕ) (hj : j ≤ 12) :
    4096 * m + 1370 < 196609 * shortcutStep^[j] (4096 * m + 1370) := by
  have h1 : shortcutStep (4096 * m + 1370) = 2048 * m + 685 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h2 : shortcutStep (2048 * m + 685) = 3072 * m + 1028 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h3 : shortcutStep (3072 * m + 1028) = 1536 * m + 514 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h4 : shortcutStep (1536 * m + 514) = 768 * m + 257 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h5 : shortcutStep (768 * m + 257) = 1152 * m + 386 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h6 : shortcutStep (1152 * m + 386) = 576 * m + 193 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h7 : shortcutStep (576 * m + 193) = 864 * m + 290 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h8 : shortcutStep (864 * m + 290) = 432 * m + 145 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h9 : shortcutStep (432 * m + 145) = 648 * m + 218 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h10 : shortcutStep (648 * m + 218) = 324 * m + 109 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h11 : shortcutStep (324 * m + 109) = 486 * m + 164 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h12 : shortcutStep (486 * m + 164) = 243 * m + 82 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  interval_cases j <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> omega

/-- Initial 12 steps on the upper arm `9B - 1 = 36864 m + 12329` stay at least `4B - 1`. -/
theorem prefix12_upper (m j : ℕ) (hj : j ≤ 12) :
    4 * (4096 * m + 1370) - 1 ≤ shortcutStep^[j] (9 * (4096 * m + 1370) - 1) := by
  have h0 : 9 * (4096 * m + 1370) - 1 = 36864 * m + 12329 := by omega
  rw [h0]
  have h1 : shortcutStep (36864 * m + 12329) = 55296 * m + 18494 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h2 : shortcutStep (55296 * m + 18494) = 27648 * m + 9247 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h3 : shortcutStep (27648 * m + 9247) = 41472 * m + 13871 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h4 : shortcutStep (41472 * m + 13871) = 62208 * m + 20807 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h5 : shortcutStep (62208 * m + 20807) = 93312 * m + 31211 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h6 : shortcutStep (93312 * m + 31211) = 139968 * m + 46817 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h7 : shortcutStep (139968 * m + 46817) = 209952 * m + 70226 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h8 : shortcutStep (209952 * m + 70226) = 104976 * m + 35113 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h9 : shortcutStep (104976 * m + 35113) = 157464 * m + 52670 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h10 : shortcutStep (157464 * m + 52670) = 78732 * m + 26335 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h11 : shortcutStep (78732 * m + 26335) = 118098 * m + 39503 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h12 : shortcutStep (118098 * m + 39503) = 177147 * m + 59255 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  interval_cases j <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> omega

/-- State of the inductive binary lift at extension `n`:
`r` is the residue modulo `2^(12 + n)`, `x = T^[12+n] r`, `y = T^[12+n] (9r - 1)`. -/
structure LiftData where
  r : ℕ
  x : ℕ
  y : ℕ

/-- One binary-bit lift choosing `bit ∈ {0, 1}` so both arms follow `choose (walk n)`. -/
def liftStep (n : ℕ) (st : LiftData) : LiftData :=
  let a := 5 + aInc n
  let b := 9 + bInc n
  let pq := choose (walk n).1 (walk n).2
  let bit : ℕ := if ((st.x % 2 == 1) == pq.1) then 0 else 1
  let X0 := 3 ^ a * bit + st.x
  let Y0 := 3 ^ (b + 2) * bit + st.y
  ⟨st.r + bit * 2 ^ (12 + n), T X0, T Y0⟩

def liftState : ℕ → LiftData
  | 0 => ⟨1370, 82, 59255⟩
  | n + 1 => liftStep n (liftState n)

/-- The prescribed binary residue modulo `2^(12 + n)`. -/
def liftRes (n : ℕ) : ℕ := (liftState n).r

private theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem T_add_even_mul (c z : ℕ) :
    T (2 * c + z) = (if z % 2 = 0 then 1 else 3) * c + T z := by
  unfold T
  have hmod : (2 * c + z) % 2 = z % 2 := by omega
  rw [hmod]
  split_ifs <;> omega

/-- Combined inductive invariant for `liftState n`. -/
structure LiftSpec (n : ℕ) (st : LiftData) : Prop where
  r_pos : 0 < st.r
  r_lt : st.r < 2 ^ (12 + n)
  inv : Collatz.Community.BalancedParityWalk.Inv (walk n).1 (walk n).2 st.x st.y
  affX : ∀ m, T^[12 + n] (2 ^ (12 + n) * m + st.r) = 3 ^ (5 + aInc n) * m + st.x
  affY : ∀ m, T^[12 + n] (9 * (2 ^ (12 + n) * m + st.r) - 1) = 3 ^ (9 + bInc n + 2) * m + st.y
  lowX : 3 ^ (5 + aInc n) * st.r ≤ 2 ^ (12 + n) * st.x
  lowY : 3 ^ (9 + bInc n) * (9 * st.r - 1) ≤ 2 ^ (12 + n) * st.y

theorem liftState_spec (n : ℕ) : LiftSpec n (liftState n) := by
  induction n with
  | zero =>
    refine ⟨by decide, by decide, ?_, ?_, ?_, by norm_num [liftState, aInc], by norm_num [liftState, bInc]⟩
    · simp only [walk, liftState, Collatz.Community.BalancedParityWalk.Inv]; norm_num
    · intro m; simpa [liftState, aInc] using start_X m
    · intro m
      have h9 : 9 * (4096 * m + 1370) - 1 = 36864 * m + 12329 := by omega
      simpa [liftState, bInc, h9] using start_Y m
  | succ n ih =>
    let st := liftState n
    let a := 5 + aInc n
    let b := 9 + bInc n
    let pq := choose (walk n).1 (walk n).2
    let bit : ℕ := if ((st.x % 2 == 1) == pq.1) then 0 else 1
    let X0 := 3 ^ a * bit + st.x
    let Y0 := 3 ^ (b + 2) * bit + st.y
    have hbit : bit = 0 ∨ bit = 1 := by dsimp [bit]; split_ifs <;> simp
    have hX0_par : (X0 % 2 == 1) = pq.1 := by
      have h3 : 3 ^ a % 2 = 1 := three_pow_mod_two a
      dsimp [X0, bit]
      rcases Bool.eq_false_or_eq_true pq.1 with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one st.x with hx | hx <;>
      simp [hp, hx, Nat.add_mod, h3]
    -- `Inv (walk n).1 (walk n).2 X0 Y0` holds because `bit` cancels in `Inv`.
    have hInv0 : Collatz.Community.BalancedParityWalk.Inv (walk n).1 (walk n).2 X0 Y0 := by
      have hspec := ih.inv
      unfold Collatz.Community.BalancedParityWalk.Inv at hspec ⊢
      have hd := walk_d_eq n
      have hdb := walk_d_bounds n
      dsimp [X0, Y0, a, b]
      push_cast
      have hcancel : (3 : ℤ) ^ (-(walk n).1).toNat * (3 : ℤ) ^ (9 + bInc n + 2) =
          (3 : ℤ) ^ (walk n).1.toNat * (3 : ℤ) ^ (5 + aInc n) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      linear_combination hspec + (bit : ℤ) * hcancel
    -- Hence `Y0`'s parity matches `pq.2` automatically by `inv_parity` and `choose_consistent`.
    have hY0_par : (Y0 % 2 == 1) = pq.2 := by
      have hpar := inv_parity hInv0
      have hcons := choose_consistent (walk n).1 (walk n).2
      by_cases he : (walk n).2 % 2 = 0
      · have hxy : X0 % 2 = Y0 % 2 := hpar.mpr he
        have hpq : pq.1 = pq.2 := hcons.mpr he
        rw [← hpq, ← hX0_par, hxy]
      · have hxy : X0 % 2 ≠ Y0 % 2 := fun h => he (hpar.mp h)
        have hpq : pq.1 ≠ pq.2 := fun h => he (hcons.mp h)
        rcases Nat.mod_two_eq_zero_or_one X0 with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one Y0 with hy | hy <;>
        rcases Bool.eq_false_or_eq_true pq.1 with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true pq.2 with h2 | h2 <;>
        simp_all
    have ha_succ : 5 + aInc (n + 1) = a + (if X0 % 2 = 0 then 0 else 1) := by
      simp only [aInc, a]
      change 5 + (aInc n + if pq.1 = true then 1 else 0) = _
      rw [← hX0_par]
      rcases Nat.mod_two_eq_zero_or_one X0 with hx | hx <;> simp [hx] <;> omega
    have hb_succ : 9 + bInc (n + 1) = b + (if Y0 % 2 = 0 then 0 else 1) := by
      simp only [bInc, b]
      change 9 + (bInc n + if pq.2 = true then 1 else 0) = _
      rw [← hY0_par]
      rcases Nat.mod_two_eq_zero_or_one Y0 with hy | hy <;> simp [hy] <;> omega
    change LiftSpec (n + 1) ⟨st.r + bit * 2 ^ (12 + n), T X0, T Y0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.add_pos_left ih.r_pos _
    · have hr : st.r < 2 ^ (12 + n) := ih.r_lt
      dsimp only
      rw [show 12 + (n + 1) = (12 + n) + 1 by omega, pow_succ]
      rcases hbit with h | h <;> rw [h] <;> omega
    · have hdb := walk_d_bounds n
      have hst := step_inv hdb.1 hdb.2 hInv0
      change Collatz.Community.BalancedParityWalk.Inv (next (walk n)).1 (next (walk n)).2 (T X0) (T Y0)
      unfold next
      rwa [hX0_par, hY0_par] at hst
    · intro m
      rw [show 12 + (n + 1) = (12 + n) + 1 by omega, Function.iterate_succ_apply']
      have hsplit : 2 ^ ((12 + n) + 1) * m + (st.r + bit * 2 ^ (12 + n)) =
          2 ^ (12 + n) * (2 * m + bit) + st.r := by
        rw [pow_succ]; ring
      rw [hsplit, ih.affX (2 * m + bit)]
      have hlin : 3 ^ (5 + aInc n) * (2 * m + bit) + st.x = 2 * (3 ^ a * m) + X0 := by
        dsimp [X0, a]; ring
      rw [hlin, T_add_even_mul, ha_succ]
      split_ifs
      · simp
      · rw [pow_succ]; ring
    · intro m
      rw [show 12 + (n + 1) = (12 + n) + 1 by omega, Function.iterate_succ_apply']
      have hsplit : 2 ^ ((12 + n) + 1) * m + (st.r + bit * 2 ^ (12 + n)) =
          2 ^ (12 + n) * (2 * m + bit) + st.r := by
        rw [pow_succ]; ring
      rw [hsplit, ih.affY (2 * m + bit)]
      have hlin : 3 ^ (9 + bInc n + 2) * (2 * m + bit) + st.y = 2 * (3 ^ (b + 2) * m) + Y0 := by
        dsimp [Y0, b]; ring
      rw [hlin, T_add_even_mul, hb_succ]
      split_ifs
      · simp
      · rw [show b + 1 + 2 = (b + 2) + 1 by omega, pow_succ]; ring
    · rw [ha_succ, show 12 + (n + 1) = (12 + n) + 1 by omega, pow_succ]
      have hlow : 3 ^ a * st.r ≤ 2 ^ (12 + n) * st.x := ih.lowX
      split_ifs with hz
      · have hTx : X0 = 2 * T X0 := by unfold T; rw [ite_eq_left hz]; omega
        calc 3 ^ (a + 0) * (st.r + bit * 2 ^ (12 + n))
            = 3 ^ a * st.r + 2 ^ (12 + n) * (3 ^ a * bit) := by ring
          _ ≤ 2 ^ (12 + n) * st.x + 2 ^ (12 + n) * (3 ^ a * bit) := Nat.add_le_add_right hlow _
          _ = 2 ^ (12 + n) * X0 := by dsimp [X0]; ring
          _ = 2 ^ (12 + n) * (2 * T X0) := congrArg (2 ^ (12 + n) * ·) hTx
          _ = 2 ^ (12 + n) * 2 * T X0 := by ring
      · have hTx : 3 * X0 ≤ 2 * T X0 := by unfold T; rw [ite_eq_right hz]; omega
        calc 3 ^ (a + 1) * (st.r + bit * 2 ^ (12 + n))
            = 3 * (3 ^ a * st.r) + 2 ^ (12 + n) * (3 * (3 ^ a * bit)) := by rw [pow_succ]; ring
          _ ≤ 3 * (2 ^ (12 + n) * st.x) + 2 ^ (12 + n) * (3 * (3 ^ a * bit)) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 3 hlow) _
          _ = 2 ^ (12 + n) * (3 * X0) := by dsimp [X0]; ring
          _ ≤ 2 ^ (12 + n) * (2 * T X0) := Nat.mul_le_mul_left _ hTx
          _ = 2 ^ (12 + n) * 2 * T X0 := by ring
    · rw [hb_succ, show 12 + (n + 1) = (12 + n) + 1 by omega, pow_succ]
      have hlow : 3 ^ b * (9 * st.r - 1) ≤ 2 ^ (12 + n) * st.y := ih.lowY
      have h9r : 9 * (st.r + bit * 2 ^ (12 + n)) - 1 =
          (9 * st.r - 1) + 9 * (bit * 2 ^ (12 + n)) := by
        have hrpos : 0 < st.r := ih.r_pos
        generalize bit * 2 ^ (12 + n) = u
        omega
      rw [h9r]
      split_ifs with hz
      · have hTy : Y0 = 2 * T Y0 := by unfold T; rw [ite_eq_left hz]; omega
        calc 3 ^ (b + 0) * ((9 * st.r - 1) + 9 * (bit * 2 ^ (12 + n)))
            = 3 ^ b * (9 * st.r - 1) + 2 ^ (12 + n) * (3 ^ (b + 2) * bit) := by
                rw [pow_add]; norm_num; ring
          _ ≤ 2 ^ (12 + n) * st.y + 2 ^ (12 + n) * (3 ^ (b + 2) * bit) :=
              Nat.add_le_add_right hlow _
          _ = 2 ^ (12 + n) * Y0 := by dsimp [Y0]; ring
          _ = 2 ^ (12 + n) * (2 * T Y0) := congrArg (2 ^ (12 + n) * ·) hTy
          _ = 2 ^ (12 + n) * 2 * T Y0 := by ring
      · have hTy : 3 * Y0 ≤ 2 * T Y0 := by unfold T; rw [ite_eq_right hz]; omega
        calc 3 ^ (b + 1) * ((9 * st.r - 1) + 9 * (bit * 2 ^ (12 + n)))
            = 3 * (3 ^ b * (9 * st.r - 1)) + 2 ^ (12 + n) * (3 * (3 ^ (b + 2) * bit)) := by
                rw [pow_succ, pow_add]; norm_num; ring
          _ ≤ 3 * (2 ^ (12 + n) * st.y) + 2 ^ (12 + n) * (3 * (3 ^ (b + 2) * bit)) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 3 hlow) _
          _ = 2 ^ (12 + n) * (3 * Y0) := by dsimp [Y0]; ring
          _ ≤ 2 ^ (12 + n) * (2 * T Y0) := Nat.mul_le_mul_left _ hTy
          _ = 2 ^ (12 + n) * 2 * T Y0 := by ring

theorem liftRes_lt (n : ℕ) : liftRes n < 2 ^ (12 + n) := (liftState_spec n).r_lt

theorem liftRes_pos (n : ℕ) : 0 < liftRes n := (liftState_spec n).r_pos

theorem liftRes_mod_prev (j n : ℕ) (hjn : j ≤ n) :
    liftRes n % 2 ^ (12 + j) = liftRes j := by
  induction n with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact Nat.mod_eq_of_lt (liftRes_lt 0)
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
    · exact Nat.mod_eq_of_lt (liftRes_lt (n + 1))
    · have hle : j ≤ n := by omega
      have hstep : liftRes (n + 1) % 2 ^ (12 + n) = liftRes n := by
        change ((liftState n).r + _ * 2 ^ (12 + n)) % 2 ^ (12 + n) = (liftState n).r
        rw [Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (liftState_spec n).r_lt
      have hdvd : 2 ^ (12 + j) ∣ 2 ^ (12 + n) := pow_dvd_pow 2 (by omega)
      calc liftRes (n + 1) % 2 ^ (12 + j)
          = (liftRes (n + 1) % 2 ^ (12 + n)) % 2 ^ (12 + j) := (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = liftRes n % 2 ^ (12 + j) := by rw [hstep]
        _ = liftRes j := ih hle

theorem liftRes_mod_4096 (n : ℕ) : liftRes n % 4096 = 1370 := by
  simpa [liftRes, liftState] using liftRes_mod_prev 0 n (Nat.zero_le n)

/-- Exact lower-arm affine lower bound for every lift `B ≡ liftRes n [MOD 2^(12 + n)]`. -/
theorem lift_lower_bound (n B : ℕ) (hB : B % 2 ^ (12 + n) = liftRes n) :
    3 ^ (5 + aInc n) * B ≤ 2 ^ (12 + n) * shortcutStep^[12 + n] B := by
  have hspec := liftState_spec n
  have hdiv : 2 ^ (12 + n) * (B / 2 ^ (12 + n)) + (liftState n).r = B := by
    change 2 ^ (12 + n) * (B / 2 ^ (12 + n)) + liftRes n = B
    rw [← hB]; exact Nat.div_add_mod B (2 ^ (12 + n))
  rw [← T_iter_eq_shortcutStep, ← hdiv, hspec.affX]
  have hlow := hspec.lowX
  calc 3 ^ (5 + aInc n) * (2 ^ (12 + n) * (B / 2 ^ (12 + n)) + (liftState n).r)
      = 2 ^ (12 + n) * (3 ^ (5 + aInc n) * (B / 2 ^ (12 + n))) +
        3 ^ (5 + aInc n) * (liftState n).r := by ring
    _ ≤ 2 ^ (12 + n) * (3 ^ (5 + aInc n) * (B / 2 ^ (12 + n))) +
        2 ^ (12 + n) * (liftState n).x := Nat.add_le_add_left hlow _
    _ = 2 ^ (12 + n) * (3 ^ (5 + aInc n) * (B / 2 ^ (12 + n)) + (liftState n).x) := by ring

/-- Exact upper-arm affine lower bound for every lift `B ≡ liftRes n [MOD 2^(12 + n)]`. -/
theorem lift_upper_bound (n B : ℕ) (hB : B % 2 ^ (12 + n) = liftRes n) :
    3 ^ (9 + bInc n) * (9 * B - 1) ≤ 2 ^ (12 + n) * shortcutStep^[12 + n] (9 * B - 1) := by
  have hspec := liftState_spec n
  have hdiv : 2 ^ (12 + n) * (B / 2 ^ (12 + n)) + (liftState n).r = B := by
    change 2 ^ (12 + n) * (B / 2 ^ (12 + n)) + liftRes n = B
    rw [← hB]; exact Nat.div_add_mod B (2 ^ (12 + n))
  rw [← T_iter_eq_shortcutStep, ← hdiv, hspec.affY]
  have hlow := hspec.lowY
  have h9B : 9 * (2 ^ (12 + n) * (B / 2 ^ (12 + n)) + (liftState n).r) - 1 =
      9 * (2 ^ (12 + n) * (B / 2 ^ (12 + n))) + (9 * (liftState n).r - 1) := by
    have := hspec.r_pos; omega
  rw [h9B]
  calc 3 ^ (9 + bInc n) * (9 * (2 ^ (12 + n) * (B / 2 ^ (12 + n))) + (9 * (liftState n).r - 1))
      = 2 ^ (12 + n) * (3 ^ (9 + bInc n + 2) * (B / 2 ^ (12 + n))) +
        3 ^ (9 + bInc n) * (9 * (liftState n).r - 1) := by
          rw [pow_add 3 (9 + bInc n) 2]; norm_num; ring
    _ ≤ 2 ^ (12 + n) * (3 ^ (9 + bInc n + 2) * (B / 2 ^ (12 + n))) +
        2 ^ (12 + n) * (liftState n).y := Nat.add_le_add_left hlow _
    _ = 2 ^ (12 + n) * (3 ^ (9 + bInc n + 2) * (B / 2 ^ (12 + n)) + (liftState n).y) := by ring

/-- Free tail exponential margin (`n-23435836e7`). -/
theorem nine_pow_nineteen_gt : 2 ^ 60 < 9 ^ 19 := by norm_num

/-- Sharper block bound `(9/8)^18 > 8` giving a linear margin in `L` at `D = ⌈19L/20⌉`. -/
theorem nine_pow_eighteen_gt : 2 ^ 57 < 9 ^ 18 := by norm_num

theorem nine_over_eight_block (q : ℕ) : 8 ^ (18 * q) * 2 ^ (3 * q) ≤ 9 ^ (18 * q) := by
  have h1 : 8 ^ 18 * 2 ^ 3 ≤ 9 ^ 18 := by norm_num
  have hpow := Nat.pow_le_pow_left h1 q
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
  exact hpow

theorem nine_over_eight_ge (k : ℕ) : 8 ^ k * 2 ^ (3 * (k / 18)) ≤ 9 ^ k := by
  let q := k / 18
  let s := k % 18
  have hk : k = 18 * q + s := (Nat.div_add_mod k 18).symm
  have hq := nine_over_eight_block q
  have hs : 8 ^ s ≤ 9 ^ s := Nat.pow_le_pow_left (by decide) s
  calc 8 ^ k * 2 ^ (3 * (k / 18))
      = 8 ^ (18 * q + s) * 2 ^ (3 * q) := by rw [← hk]
    _ = (8 ^ (18 * q) * 2 ^ (3 * q)) * 8 ^ s := by rw [pow_add]; ring
    _ ≤ 9 ^ (18 * q) * 8 ^ s := Nat.mul_le_mul_right _ hq
    _ ≤ 9 ^ (18 * q) * 9 ^ s := Nat.mul_le_mul_left _ hs
    _ = 9 ^ (18 * q + s) := by rw [pow_add]
    _ = 9 ^ k := by rw [← hk]

private theorem no_drop_of_bound {a f z : ℕ}
    (stay : ∀ i ≤ f, a ≤ shortcutStep^[i] z) : drops a f z = false := by
  induction f generalizing z with
  | zero =>
    have h0 : a ≤ z := by simpa only [Function.iterate_zero_apply] using stay 0 le_rfl
    simp only [drops, decide_eq_false_iff_not]
    change ¬(0 < z ∧ z < a)
    omega
  | succ f ih =>
    have h0 : a ≤ z := by simpa only [Function.iterate_zero_apply] using stay 0 (Nat.zero_le _)
    have hfalse : decide (0 < z ∧ z < a) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [drops, hfalse, Bool.false_or]
    apply ih
    intro i hi
    have hs := stay (i + 1) (by omega)
    simpa only [Function.iterate_succ_apply] using hs

private theorem two_steps_source (B : ℕ) (hB : 0 < B) :
    shortcutStep^[2] (4 * B - 1) = 9 * B - 1 := by
  have h1 : shortcutStep (4 * B - 1) = 6 * B - 1 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  have h2 : shortcutStep (6 * B - 1) = 9 * B - 1 := by
    rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2]

/-- Main binary balanced-parity survival theorem (`n-23435836e7`).
At `D = ⌈19L/20⌉` for every `L ≥ 2740`, all lifts `B ∈ [2^L, 2^(L+1))` of the binary class
`liftRes (D - 12) (mod 2^D)` keep source `4B - 1` live through `Nat.size (4B - 1)` and fail
both `forwardCheck B B` and `forwardCheck B (9B - 1)`. -/
theorem binary_band_survival (L : ℕ) (hL : 2740 ≤ L) :
    let D := (19 * L + 19) / 20
    let r := liftRes (D - 12)
    12 ≤ D ∧ D ≤ L ∧ r < 2 ^ D ∧ r % 4096 = 1370 ∧
    ∀ B, 2 ^ L ≤ B → B < 2 ^ (L + 1) → B % 2 ^ D = r →
      drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false ∧
      ResistantTwoBlockNative.forwardCheck B B = false ∧
      ResistantTwoBlockNative.forwardCheck B (9 * B - 1) = false ∧
      (B % 9 = 1 → TriplingMersenneSupport.S B) := by
  intro D r
  have hD12 : 12 ≤ D := by dsimp [D]; omega
  have hDL : D ≤ L := by dsimp [D]; omega
  have hDadd : 12 + (D - 12) = D := by omega
  have hr_lt : r < 2 ^ D := by
    have h := liftRes_lt (D - 12)
    rw [hDadd] at h
    exact h
  have hr_4096 : r % 4096 = 1370 := liftRes_mod_4096 (D - 12)
  refine ⟨hD12, hDL, hr_lt, hr_4096, ?_⟩
  intro B hBlo hBhi hBmod
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hBlo
  have hB154 : 154 ≤ B := by
    have h1 : (154 : ℕ) ≤ 2 ^ 8 := by norm_num
    have h2 : 2 ^ 8 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hBlog : B.log2 = L := by
    have h1 : L ≤ B.log2 := (Nat.le_log2 hBpos.ne').mpr hBlo
    have h2 : B.log2 < L + 1 := (Nat.log2_lt hBpos.ne').mpr hBhi
    omega
  have hSize : Nat.size (4 * B - 1) ≤ L + 3 := by
    apply Nat.size_le.mpr
    have h4 : 4 * 2 ^ (L + 1) = 2 ^ (L + 3) := by
      rw [show L + 3 = (L + 1) + 2 by omega, pow_add]; norm_num; ring
    omega
  -- For every `j ≤ D - 12`, `B % 2^(12 + j) = liftRes j`.
  have hBmod_j : ∀ j ≤ D - 12, B % 2 ^ (12 + j) = liftRes j := by
    intro j hj
    have hdvd : 2 ^ (12 + j) ∣ 2 ^ D := pow_dvd_pow 2 (by omega)
    calc B % 2 ^ (12 + j)
        = (B % 2 ^ D) % 2 ^ (12 + j) := (Nat.mod_mod_of_dvd B hdvd).symm
      _ = r % 2 ^ (12 + j) := by rw [hBmod]
      _ = liftRes j := liftRes_mod_prev j (D - 12) hj
  have hB4096 : B % 4096 = 1370 := by
    simpa [liftRes, liftState] using hBmod_j 0 (Nat.zero_le _)
  -- Step 1: bounds at clock `D` (with free-tail margin `2^(L + 1 - D)`).
  let nD := D - 12
  let k := nD / 3
  let rem := nD % 3
  have hrem : rem < 3 := Nat.mod_lt nD (by decide)
  have hnD : nD = 3 * k + rem := (Nat.div_add_mod nD 3).symm
  have h2D : 2 ^ D = 2 ^ 12 * 2 ^ (3 * k + rem) := by
    rw [← hDadd, show D - 12 = 3 * k + rem from hnD, pow_add]
  have hmargin : L + 1 - D + 3 ≤ 3 * (k / 18) := by
    have hD_lo : 19 * L ≤ 20 * D := by dsimp [D]; omega
    have hk_lo : D - 12 ≤ 3 * k + 2 := by dsimp [k, nD]; omega
    have hq_lo : k ≤ 18 * (k / 18) + 17 := by omega
    omega
  have h98 : 8 ^ k * 2 ^ (L + 1 - D + 3) ≤ 9 ^ k := by
    calc 8 ^ k * 2 ^ (L + 1 - D + 3)
        ≤ 8 ^ k * 2 ^ (3 * (k / 18)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmargin)
      _ ≤ 9 ^ k := nine_over_eight_ge k
  -- Upper-arm floor at clock `D`: `2^(L + 1 - D) * (4B - 1) ≤ shortcutStep^[D] (9B - 1)`.
  have hUpD : 2 ^ (L + 1 - D) * (4 * B - 1) ≤ shortcutStep^[D] (9 * B - 1) := by
    have hlift := lift_upper_bound nD B (by rw [hDadd]; exact hBmod)
    rw [hDadd] at hlift
    have hsb := upper_slope_eight k rem hrem
    have hconst : 54 * 4096 ≤ 2 * 3 ^ 9 * 2 ^ 3 := by norm_num
    have hcoeff : 2 ^ (L + 1 - D) * 2 ^ D ≤ 2 * 3 ^ (9 + bInc nD) := by
      have hmain : 54 * (2 ^ (L + 1 - D) * 2 ^ D) * 8 ^ k ≤
          54 * (2 * 3 ^ (9 + bInc nD)) * 8 ^ k := by
        calc 54 * (2 ^ (L + 1 - D) * 2 ^ D) * 8 ^ k
            = 54 * (2 ^ (L + 1 - D) * (2 ^ 12 * 2 ^ (3 * k + rem))) * 8 ^ k := by rw [h2D]
          _ = (54 * 4096) * (8 ^ k * 2 ^ (L + 1 - D)) * 2 ^ (3 * k + rem) := by norm_num; ring
          _ ≤ (2 * 3 ^ 9 * 2 ^ 3) * (8 ^ k * 2 ^ (L + 1 - D)) * 2 ^ (3 * k + rem) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst)
          _ = 2 * 3 ^ 9 * (8 ^ k * 2 ^ (L + 1 - D + 3)) * 2 ^ (3 * k + rem) := by
              rw [pow_add 2 (L + 1 - D) 3]; ring
          _ ≤ 2 * 3 ^ 9 * 9 ^ k * 2 ^ (3 * k + rem) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h98)
          _ = 2 * (3 ^ 9 * 9 ^ k * 2 ^ (3 * k + rem)) := by ring
          _ ≤ 2 * (54 * 3 ^ (9 + bInc (3 * k + rem)) * 8 ^ k) := Nat.mul_le_mul_left 2 hsb
          _ = 54 * (2 * 3 ^ (9 + bInc nD)) * 8 ^ k := by rw [← hnD]; ring
      have h1 := Nat.le_of_mul_le_mul_right hmain (by positivity : 0 < 8 ^ k)
      exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 54)
    have hmul : 2 ^ D * (2 ^ (L + 1 - D) * (4 * B - 1)) ≤ 2 ^ D * shortcutStep^[D] (9 * B - 1) := by
      calc 2 ^ D * (2 ^ (L + 1 - D) * (4 * B - 1))
          = (2 ^ (L + 1 - D) * 2 ^ D) * (4 * B - 1) := by ring
        _ ≤ (2 * 3 ^ (9 + bInc nD)) * (4 * B - 1) := Nat.mul_le_mul_right _ hcoeff
        _ = 3 ^ (9 + bInc nD) * (2 * (4 * B - 1)) := by ring
        _ ≤ 3 ^ (9 + bInc nD) * (9 * B - 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ D * shortcutStep^[D] (9 * B - 1) := hlift
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  -- Lower-arm floor at clock `D`: `2^(L + 1 - D) * B < 196609 * shortcutStep^[D] B`.
  have hLoD : 2 ^ (L + 1 - D) * B < 196609 * shortcutStep^[D] B := by
    have hlift := lift_lower_bound nD B (by rw [hDadd]; exact hBmod)
    rw [hDadd] at hlift
    have hsb := lower_slope_bound k rem hrem
    have hconst : 2 * 4096 < 196609 * 3 ^ 5 * 2 ^ 3 := by norm_num
    have hcoeff : 2 ^ (L + 1 - D) * 2 ^ D < 196609 * 3 ^ (5 + aInc nD) := by
      have hmain : 2 * (2 ^ (L + 1 - D) * 2 ^ D) * 8 ^ k <
          2 * (196609 * 3 ^ (5 + aInc nD)) * 8 ^ k := by
        have hpos : 0 < (8 ^ k * 2 ^ (L + 1 - D)) * 2 ^ (3 * k + rem) := by positivity
        calc 2 * (2 ^ (L + 1 - D) * 2 ^ D) * 8 ^ k
            = 2 * (2 ^ (L + 1 - D) * (2 ^ 12 * 2 ^ (3 * k + rem))) * 8 ^ k := by rw [h2D]
          _ = (2 * 4096) * ((8 ^ k * 2 ^ (L + 1 - D)) * 2 ^ (3 * k + rem)) := by norm_num; ring
          _ < (196609 * 3 ^ 5 * 2 ^ 3) * ((8 ^ k * 2 ^ (L + 1 - D)) * 2 ^ (3 * k + rem)) :=
              Nat.mul_lt_mul_of_pos_right hconst hpos
          _ = 196609 * 3 ^ 5 * (8 ^ k * 2 ^ (L + 1 - D + 3)) * 2 ^ (3 * k + rem) := by
              rw [pow_add 2 (L + 1 - D) 3]; ring
          _ ≤ 196609 * 3 ^ 5 * 9 ^ k * 2 ^ (3 * k + rem) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h98)
          _ = 196609 * (3 ^ 5 * 9 ^ k * 2 ^ (3 * k + rem)) := by ring
          _ ≤ 196609 * (2 * 3 ^ (5 + aInc (3 * k + rem)) * 8 ^ k) := Nat.mul_le_mul_left _ hsb
          _ = 2 * (196609 * 3 ^ (5 + aInc nD)) * 8 ^ k := by rw [← hnD]; ring
      have h1 := Nat.lt_of_mul_lt_mul_right hmain
      omega
    have hmul : 2 ^ D * (2 ^ (L + 1 - D) * B) < 2 ^ D * (196609 * shortcutStep^[D] B) := by
      calc 2 ^ D * (2 ^ (L + 1 - D) * B)
          = (2 ^ (L + 1 - D) * 2 ^ D) * B := by ring
        _ < (196609 * 3 ^ (5 + aInc nD)) * B := Nat.mul_lt_mul_of_pos_right hcoeff hBpos
        _ = 196609 * (3 ^ (5 + aInc nD) * B) := by ring
        _ ≤ 196609 * (2 ^ D * shortcutStep^[D] B) := Nat.mul_le_mul_left _ hlift
        _ = 2 ^ D * (196609 * shortcutStep^[D] B) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 2: every clock `j ≤ L + 1` satisfies both floors.
  have hUpAll : ∀ j ≤ L + 1, 4 * B - 1 ≤ shortcutStep^[j] (9 * B - 1) := by
    intro j hj
    by_cases h12 : j ≤ 12
    · have hEq : 4096 * (B / 4096) + 1370 = B := by
        rw [← hB4096]; exact Nat.div_add_mod B 4096
      rw [← hEq]
      exact prefix12_upper (B / 4096) j h12
    · by_cases hD : j ≤ D
      · let n := j - 12
        have hjn : 12 + n = j := by omega
        have hlift := lift_upper_bound n B (hBmod_j n (by omega))
        have hext := ext_upper_all n
        rw [hjn] at hlift hext
        have hmul : 2 ^ j * (4 * B - 1) ≤ 2 ^ j * shortcutStep^[j] (9 * B - 1) := by
          calc 2 ^ j * (4 * B - 1)
              ≤ (2 * 3 ^ (9 + bInc n)) * (4 * B - 1) := Nat.mul_le_mul_right _ hext
            _ = 3 ^ (9 + bInc n) * (2 * (4 * B - 1)) := by ring
            _ ≤ 3 ^ (9 + bInc n) * (9 * B - 1) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ 2 ^ j * shortcutStep^[j] (9 * B - 1) := hlift
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      · let s := j - D
        have hjs : s + D = j := by omega
        have hsle : s ≤ L + 1 - D := by omega
        have hhalv := halving_lower s (shortcutStep^[D] (9 * B - 1))
        rw [← Function.iterate_add_apply, hjs] at hhalv
        have h2s : 2 ^ s ≤ 2 ^ (L + 1 - D) := Nat.pow_le_pow_right (by decide) hsle
        have hmul : 2 ^ (L + 1 - D) * (4 * B - 1) ≤
            2 ^ (L + 1 - D) * shortcutStep^[j] (9 * B - 1) := by
          calc 2 ^ (L + 1 - D) * (4 * B - 1)
              ≤ shortcutStep^[D] (9 * B - 1) := hUpD
            _ ≤ 2 ^ s * shortcutStep^[j] (9 * B - 1) := hhalv
            _ ≤ 2 ^ (L + 1 - D) * shortcutStep^[j] (9 * B - 1) := Nat.mul_le_mul_right _ h2s
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hLoAll : ∀ j ≤ L + 1, B < 196609 * shortcutStep^[j] B := by
    intro j hj
    by_cases h12 : j ≤ 12
    · have hEq : 4096 * (B / 4096) + 1370 = B := by
        rw [← hB4096]; exact Nat.div_add_mod B 4096
      rw [← hEq]
      exact prefix12_lower (B / 4096) j h12
    · by_cases hD : j ≤ D
      · let n := j - 12
        have hjn : 12 + n = j := by omega
        have hlift := lift_lower_bound n B (hBmod_j n (by omega))
        have hext := ext_lower_all n
        rw [hjn] at hlift hext
        have hmul : 2 ^ j * B < 2 ^ j * (196609 * shortcutStep^[j] B) := by
          calc 2 ^ j * B
              < (196609 * 3 ^ (5 + aInc n)) * B := Nat.mul_lt_mul_of_pos_right hext hBpos
            _ = 196609 * (3 ^ (5 + aInc n) * B) := by ring
            _ ≤ 196609 * (2 ^ j * shortcutStep^[j] B) := Nat.mul_le_mul_left _ hlift
            _ = 2 ^ j * (196609 * shortcutStep^[j] B) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · let s := j - D
        have hjs : s + D = j := by omega
        have hsle : s ≤ L + 1 - D := by omega
        have hhalv := halving_lower s (shortcutStep^[D] B)
        rw [← Function.iterate_add_apply, hjs] at hhalv
        have h2s : 2 ^ s ≤ 2 ^ (L + 1 - D) := Nat.pow_le_pow_right (by decide) hsle
        have hmul : 2 ^ (L + 1 - D) * B < 2 ^ (L + 1 - D) * (196609 * shortcutStep^[j] B) := by
          calc 2 ^ (L + 1 - D) * B
              < 196609 * shortcutStep^[D] B := hLoD
            _ ≤ 196609 * (2 ^ s * shortcutStep^[j] B) := Nat.mul_le_mul_left _ hhalv
            _ ≤ 196609 * (2 ^ (L + 1 - D) * shortcutStep^[j] B) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2s)
            _ = 2 ^ (L + 1 - D) * (196609 * shortcutStep^[j] B) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 3: deduce `drops = false`, both `forwardCheck = false`, and `S B` when `B % 9 = 1`.
  have hDrops : drops (4 * B - 1) (Nat.size (4 * B - 1)) (4 * B - 1) = false := by
    apply no_drop_of_bound
    intro i hi
    rcases i with _ | _ | j
    · simp
    · have h1 : shortcutStep (4 * B - 1) = 6 * B - 1 := by
        rw [← T_eq_shortcutStep]; unfold T; split_ifs <;> omega
      simp [h1]; omega
    · rw [show j + 1 + 1 = j + 2 by omega, Function.iterate_add_apply, two_steps_source B hBpos]
      exact hUpAll j (by omega)
  have hFwdLo : ResistantTwoBlockNative.forwardCheck B B = false := by
    cases h : ResistantTwoBlockNative.forwardCheck B B with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨j, hj, _, hle⟩ := (ResistantTwoBlockNative.forwardCheck_true B B).mp h
      rw [hBlog] at hj
      exact absurd hle (not_le.mpr (hLoAll j hj))
  have hFwdHi : ResistantTwoBlockNative.forwardCheck B (9 * B - 1) = false := by
    cases h : ResistantTwoBlockNative.forwardCheck B (9 * B - 1) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨j, hj, _, hle⟩ := (ResistantTwoBlockNative.forwardCheck_true B (9 * B - 1)).mp h
      rw [hBlog] at hj
      have hup := hUpAll j hj
      omega
  refine ⟨hDrops, hFwdLo, hFwdHi, ?_⟩
  intro hB9
  have hB144 : B % 144 = 10 := by omega
  let row0 : RequestRay := ⟨615, 576, 154, 144⟩
  have hmem : row0 ∈ TriplingMersenneSupport.paperRequests :=
    List.mem_of_getElem? (rfl : TriplingMersenneSupport.paperRequests[0]? = some row0)
  let t := (B - 154) / 144
  have hpar : parent row0 t = B := by
    dsimp [parent, row0, t]; omega
  have hsrc : source row0 t = 4 * B - 1 := by
    dsimp [source, row0, t]; omega
  unfold TriplingMersenneSupport.S
  rw [← hpar]
  apply sparse_of_request hmem (by decide) (by rw [hpar]; exact hB144)
  rw [hsrc]
  exact hDrops

/-- CRT combination with `C2SimultaneousBankPhase.simultaneous_bank_rejection`:
every sufficiently large band `[2^L, 2^(L+1))` (`L ≥ 2740`) contains a full CRT residue
class `c (mod 2^D · 3^Q)` inside `C₂ ∩ S` failing both `forwardCheck` and both `bank` tests. -/
theorem c2_band_joint_survival (L : ℕ) (hL : 2740 ≤ L) :
    ∃ D Q c : ℕ,
      D = (19 * L + 19) / 20 ∧ 47 ≤ Q ∧ 3 ^ Q ≤ 3 ^ 47 + 27 * (L + 2) ∧
      c < 2 ^ D * 3 ^ Q ∧
      ∀ B, 2 ^ L ≤ B → B < 2 ^ (L + 1) → B ≡ c [MOD 2 ^ D * 3 ^ Q] →
        (B % 4096 = 1370 ∧ B ≡ C2SimultaneousBankPhase.b0 [MOD 3 ^ 46]) ∧
        TriplingMersenneSupport.S B ∧
        ResistantTwoBlockNative.forwardCheck B B = false ∧
        ResistantTwoBlockNative.forwardCheck B (9 * B - 1) = false ∧
        TriplingExactWordDecision.bank B B = false ∧
        TriplingExactWordDecision.bank B (6 * B - 1) = false := by
  let D := (19 * L + 19) / 20
  obtain ⟨hD12, hDL, hr_lt, hr_4096, hbin⟩ := binary_band_survival L hL
  obtain ⟨Q, r3, hQ47, hQsize, _, hr3_lt, hr3_b0, hbank⟩ :=
    C2SimultaneousBankPhase.simultaneous_bank_rejection L (by omega)
  have hcop : Nat.Coprime (2 ^ D) (3 ^ Q) := (by decide : Nat.Coprime 2 3).pow D Q
  let cr := Nat.chineseRemainder hcop (liftRes (D - 12)) r3
  have hcr_lt : cr.val < 2 ^ D * 3 ^ Q :=
    Nat.chineseRemainder_lt_mul hcop _ _ (by positivity) (by positivity)
  refine ⟨D, Q, cr.val, rfl, hQ47, hQsize, hcr_lt, ?_⟩
  intro B hBlo hBhi hBc
  have hB2 : B ≡ liftRes (D - 12) [MOD 2 ^ D] :=
    (hBc.of_dvd (dvd_mul_right _ _)).trans cr.property.1
  have hB3 : B ≡ r3 [MOD 3 ^ Q] :=
    (hBc.of_dvd (dvd_mul_left _ _)).trans cr.property.2
  have hB2mod : B % 2 ^ D = liftRes (D - 12) :=
    Eq.trans hB2 (Nat.mod_eq_of_lt hr_lt)
  have hB4096 : B % 4096 = 1370 := by
    have hdvd : 4096 ∣ 2 ^ D := by
      rw [show (4096 : ℕ) = 2 ^ 12 by norm_num]; exact pow_dvd_pow 2 hD12
    calc B % 4096 = (B % 2 ^ D) % 4096 := (Nat.mod_mod_of_dvd B hdvd).symm
      _ = liftRes (D - 12) % 4096 := by rw [hB2mod]
      _ = 1370 := hr_4096
  have hBb0 : B ≡ C2SimultaneousBankPhase.b0 [MOD 3 ^ 46] :=
    (hB3.of_dvd (pow_dvd_pow 3 (by omega))).trans hr3_b0
  have hB9 : B % 9 = 1 := by
    have h9 : B ≡ C2SimultaneousBankPhase.b0 [MOD 9] :=
      hBb0.of_dvd (by rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by decide))
    exact Eq.trans h9 (by decide : C2SimultaneousBankPhase.b0 % 9 = 1)
  obtain ⟨_, hFwdLo, hFwdHi, hS⟩ := hbin B hBlo hBhi hB2mod
  obtain ⟨hBankLo, hBankHi⟩ := hbank B hBlo hBhi hB3
  exact ⟨⟨hB4096, hBb0⟩, hS hB9, hFwdLo, hFwdHi, hBankLo, hBankHi⟩

/-- Explicit quantitative lower bound: every band `[2^L, 2^(L+1))` (`L ≥ 2740`) contains at least
`2^(L - D) / (3^47 + 27 * (L + 2))` distinct `B` in `C₂ ∩ S` missing both forward and both bank
tests (so `Ω(2^(L/20) / (L + 1))` lifts per band, strictly positive at every `L ≥ 2740`). -/
theorem c2_band_joint_count (L : ℕ) (hL : 2740 ≤ L) :
    let D := (19 * L + 19) / 20
    let count := 2 ^ (L - D) / (3 ^ 47 + 27 * (L + 2))
    0 < count ∧
    ∃ f : Fin count → ℕ, Function.Injective f ∧ ∀ i,
      2 ^ L ≤ f i ∧ f i < 2 ^ (L + 1) ∧
      (f i % 4096 = 1370 ∧ f i ≡ C2SimultaneousBankPhase.b0 [MOD 3 ^ 46]) ∧
      TriplingMersenneSupport.S (f i) ∧
      ResistantTwoBlockNative.forwardCheck (f i) (f i) = false ∧
      ResistantTwoBlockNative.forwardCheck (f i) (9 * f i - 1) = false ∧
      TriplingExactWordDecision.bank (f i) (f i) = false ∧
      TriplingExactWordDecision.bank (f i) (6 * f i - 1) = false := by
  intro D count
  obtain ⟨D', Q, c, hD', hQ47, hQsize, hc_lt, hprop⟩ := c2_band_joint_survival L hL
  have hDeq : D' = D := hD'
  rw [hDeq] at hc_lt hprop
  have hDL : D ≤ L := by dsimp [D]; omega
  let M := 2 ^ D * 3 ^ Q
  have hMpos : 0 < M := by positivity
  -- First show `3^47 + 27 * (L + 2) ≤ 2^(L - D)`, so `0 < count`.
  have hLD : 137 ≤ L - D := by dsimp [D]; omega
  have hcount_pos : 0 < count := by
    apply Nat.div_pos _ (by positivity)
    have hD_hi : 20 * D ≤ 19 * L + 19 := by dsimp [D]; omega
    have hLbound : 27 * (L + 2) ≤ 540 * (L - D) + 1134 := by omega
    have hgen : ∀ n, 137 ≤ n → 540 * n + 1134 + 3 ^ 47 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have h1 : 540 ≤ 2 ^ n := by
          calc (540 : ℕ) ≤ 2 ^ 10 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have := hgen (L - D) hLD
    omega
  -- Construct `count` distinct elements `B_i = base + i * M` in `[2^L, 2^(L+1))`.
  have hcount_mul : count * M ≤ 2 ^ L := by
    have h1 : count * (3 ^ 47 + 27 * (L + 2)) ≤ 2 ^ (L - D) := Nat.div_mul_le_self _ _
    have h2 : count * 3 ^ Q ≤ 2 ^ (L - D) :=
      (Nat.mul_le_mul_left count hQsize).trans h1
    calc count * (2 ^ D * 3 ^ Q)
        = 2 ^ D * (count * 3 ^ Q) := by ring
      _ ≤ 2 ^ D * 2 ^ (L - D) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le hDL]
  -- Let `base` be the smallest integer `≥ 2^L` congruent to `c (mod M)`.
  let rem0 := (c + M - 2 ^ L % M) % M
  let base := 2 ^ L + rem0
  have hrem0_lt : rem0 < M := Nat.mod_lt _ hMpos
  have hbase_mod : base ≡ c [MOD M] := by
    dsimp [Nat.ModEq, base, rem0]
    have hlt : 2 ^ L % M < M := Nat.mod_lt _ hMpos
    calc (2 ^ L + (c + M - 2 ^ L % M) % M) % M
        = (2 ^ L % M + (c + M - 2 ^ L % M) % M % M) % M := Nat.add_mod _ _ _
      _ = (2 ^ L % M + (c + M - 2 ^ L % M) % M) % M := by rw [Nat.mod_mod]
      _ = (2 ^ L % M + (c + M - 2 ^ L % M)) % M := by rw [Nat.add_mod_mod]
      _ = (c + M) % M := by congr 1; omega
      _ = c % M := Nat.add_mod_right c M
  refine ⟨hcount_pos, fun i => base + i.val * M, ?_, ?_⟩
  · intro i j hij
    have hmul : i.val * M = j.val * M := Nat.add_left_cancel hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hMpos hmul)
  · intro i
    have hlo : 2 ^ L ≤ base + i.val * M := by dsimp [base]; omega
    have hhi : base + i.val * M < 2 ^ (L + 1) := by
      have hi1 : i.val + 1 ≤ count := i.isLt
      have hmul : (i.val + 1) * M ≤ 2 ^ L :=
        (Nat.mul_le_mul_right M hi1).trans hcount_mul
      rw [pow_succ]
      dsimp [base]
      nlinarith
    have hmod : base + i.val * M ≡ c [MOD M] := by
      have h0 : base + i.val * M ≡ base [MOD M] := by
        dsimp [Nat.ModEq]; exact Nat.add_mul_mod_self_right base i.val M
      exact h0.trans hbase_mod
    exact ⟨hlo, hhi, hprop _ hlo hhi hmod⟩

#print axioms T_eq_shortcutStep
#print axioms aInc_ge
#print axioms bInc_add_three_ge
#print axioms lower_slope_bound
#print axioms upper_slope_bound
#print axioms ext45_lower
#print axioms ext45_upper
#print axioms liftState_spec
#print axioms lift_lower_bound
#print axioms lift_upper_bound
#print axioms binary_band_survival
#print axioms c2_band_joint_survival
#print axioms c2_band_joint_count

end CollatzConjecture.BalancedParitySurvival
