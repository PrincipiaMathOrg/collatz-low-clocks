import Mathlib
import Collatz.Community.Ledger.AlignedBlockSuffixGain

/-!
# Aligned blocks: equal coefficients cannot meet (normalized-intercept gap)

Support for lean-cfc4e90e5bbf, the equal-coefficient half of the four-arm nonmeeting of
n-b7df0be760. The unequal-coefficient half is `AlignedBlockNonmeet.meet_coeff_eq_r600`.

Each arm is a `LiveAffineTrace.Trace`, whose value at time `i` is `a i + s i * j` on the
progression. Equal `B`-coefficients mean equal `j`-slopes at the meeting.

* `trace_shift`: restart a trace at time `k`.
* `segment_rise`: `3 s_k (a_i/s_i - a_k/s_k) ≤ 2^(i-k) - 1`, from `AlignedBlock.gain_bound`.
* `rise_le_sum`: `a_i/s_i - a_0/s_0 ≤ ∑_{k<i} 1/(3 s_k)`.
* `odd_run_rise`: on an all-odd run `s_0 (a_r/s_r - a_0/s_0) ≤ 1`.
* `rise_split`: rises over consecutive segments add.
* `equal_slope_nonmeet`: suppose the upper ratio at the meeting is at most `U` and the lower
  start ratio exceeds `U`. Then equal-slope values cannot coincide, because the lower ratio
  never drops (`LiveAffineTrace.monotone_ratio`).
* `equal_slope_nonmeet_W`: the form used in the note. The lower trace leads at its terminal
  by more than `2` in `W`-units, `W (a_0/s_0) > W (b_0/t_0) + 2`, and the upper rise is at
  most `2` in `W`-units. Then no meeting with equal slope is possible.

The instance facts (the trace representation of the four arms on each of the 73 rays, the
lead > 2 and the segment rises) remain explicit hypotheses.
-/

namespace CollatzConjecture.AlignedBlockEqualCoeff
open LiveAffineTrace Finset

theorem trace_shift {n : ℕ} {a s : ℕ → ℚ} (h : Trace n a s) (k : ℕ) (hk : k ≤ n) :
    Trace (n - k) (fun i => a (k + i)) (fun i => s (k + i)) where
  pos i hi := h.pos (k + i) (by omega)
  step i hi := h.step (k + i) (by omega)

theorem segment_rise {n : ℕ} {a s : ℕ → ℚ} (h : Trace n a s) {k i : ℕ} (hki : k ≤ i)
    (hi : i ≤ n) : 3 * s k * (a i / s i - a k / s k) ≤ 2 ^ (i - k) - 1 := by
  have g := (AlignedBlock.gain_bound (trace_shift h k (le_trans hki hi)) (i - k)
    (by omega)).2
  have e : k + (i - k) = i := by omega
  beta_reduce at g
  rw [e, Nat.add_zero] at g
  exact g

theorem rise_le_sum {n : ℕ} {a s : ℕ → ℚ} (h : Trace n a s) (i : ℕ) (hi : i ≤ n) :
    a i / s i - a 0 / s 0 ≤ ∑ k ∈ range i, 1 / (3 * s k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    have hp := h.pos i le
    have lt : i < n := hi
    rw [sum_range_succ]
    have inc : a (i+1) / s (i+1) - a i / s i ≤ 1 / (3 * s i) := by
      rcases h.step i lt with ⟨ha, hs⟩ | ⟨ha, hs⟩
      · rw [ha, hs]
        have same : a i / 2 / (s i / 2) = a i / s i := by field_simp
        rw [same, sub_self]; positivity
      · rw [ha, hs]
        have gain : (3 * a i + 1) / 2 / (3 * s i / 2) - a i / s i = 1 / (3 * s i) := by
          field_simp
          <;> ring
        rw [gain]
    linarith [ih le]

theorem geom_two_thirds (r : ℕ) : ∑ k ∈ range r, (2 / 3 : ℚ) ^ k = 3 * (1 - (2 / 3) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem odd_run_rise {n : ℕ} {a s : ℕ → ℚ} (h : Trace n a s) (r : ℕ) (hr : r ≤ n)
    (hodd : ∀ i < r, s (i + 1) = 3 * s i / 2) :
    s 0 * (a r / s r - a 0 / s 0) ≤ 1 := by
  have hs : ∀ i ≤ r, s i = s 0 * (3 / 2) ^ i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih => rw [hodd i (by omega), ih (by omega), pow_succ]; ring
  have h0 := h.pos 0 (Nat.zero_le _)
  have hsum := rise_le_sum h r hr
  have hgeom : ∑ k ∈ range r, 1 / (3 * s k) =
      (1 / (3 * s 0)) * ∑ k ∈ range r, (2 / 3 : ℚ) ^ k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ r := by simp at hk; omega
    rw [hs k hk', show (2 / 3 : ℚ) ^ k = 1 / (3 / 2) ^ k by
      rw [div_pow, div_pow, one_div_div]]
    have hX : (0 : ℚ) < (3 / 2) ^ k := by positivity
    field_simp
  have hg : (0 : ℚ) ≤ (2 / 3) ^ r := by positivity
  have hb : ∑ k ∈ range r, 1 / (3 * s k) ≤ 1 / s 0 := by
    rw [hgeom, geom_two_thirds]
    have e : 1 / (3 * s 0) * (3 * (1 - (2 / 3 : ℚ) ^ r)) = (1 - (2 / 3) ^ r) / s 0 := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) h0.le
  calc s 0 * (a r / s r - a 0 / s 0) ≤ s 0 * (1 / s 0) :=
        mul_le_mul_of_nonneg_left (hsum.trans hb) h0.le
    _ = 1 := by field_simp

/-- Rises over consecutive segments add (telescoping). -/
theorem rise_split (a s : ℕ → ℚ) (k i : ℕ) :
    a i / s i - a 0 / s 0 = (a k / s k - a 0 / s 0) + (a i / s i - a k / s k) := by ring

/-- **Equal slopes cannot meet** when the lower start ratio exceeds the upper ratio bound. -/
theorem equal_slope_nonmeet {n : ℕ} {a s : ℕ → ℚ} (hL : Trace n a s) {U j bm tm : ℚ}
    (htm : 0 < tm) (hup : bm / tm ≤ U) (lead : U < a 0 / s 0) (slope : s n = tm)
    (meet : a n + s n * j = bm + tm * j) : False := by
  have hab : a n = bm := by rw [slope] at meet; linarith
  have mono := monotone_ratio hL n le_rfl
  rw [hab, slope] at mono
  linarith

/-- **The form used in n-b7df0be760.** The lower trace leads by more than `2` in `W`-units;
the upper trace rises by at most `2`. -/
theorem equal_slope_nonmeet_W {n m : ℕ} {a s b t : ℕ → ℚ} (hL : Trace n a s)
    (hU : Trace m b t) {W j : ℚ} (hW : 0 < W)
    (lead : W * (b 0 / t 0) + 2 < W * (a 0 / s 0))
    (rise : W * (b m / t m - b 0 / t 0) ≤ 2) (slope : s n = t m)
    (meet : a n + s n * j = b m + t m * j) : False := by
  have htm := hU.pos m le_rfl
  refine equal_slope_nonmeet hL htm (U := b 0 / t 0 + 2 / W) ?_ ?_ slope meet
  · have : b m / t m - b 0 / t 0 ≤ 2 / W := by
      rw [le_div_iff₀ hW]; linarith
    linarith
  · have h2 : W * (b 0 / t 0 + 2 / W) = W * (b 0 / t 0) + 2 := by field_simp
    have : W * (b 0 / t 0 + 2 / W) < W * (a 0 / s 0) := by rw [h2]; exact lead
    exact lt_of_mul_lt_mul_left this hW.le

end CollatzConjecture.AlignedBlockEqualCoeff
