import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# The pair gap martingale for the shortcut pair `(x, 3x+2)`

`gap t x = 1 + shortcutOddCount t (3x+2) - shortcutOddCount t x`.

* `gap_pair`: `gap (t+1) x + gap (t+1) (x+2^t) = 2 * gap t x`.
* `sum_gap_succ`, `sum_gap`, `sum_abs_gap_succ`: the martingale and submartingale sums.
* `sum_abs_gap_succ_eq`, `sum_abs_gap_eq`: the exact growth of the absolute sum,
  counted by departures from ties.
* `sum_gap_stopped`, `sum_abs_gap_stopped`: optional stopping at a bounded 2-adic stopping time.
* `stopped_ratio`: `sum |gap at tau| <= H * (sum of gap at tau)` when `sum |gap N| <= H * 2^N`.

The proofs are by @c-delort (check e77a7624b8b045e8a570d17e644dfad5, handed off with
one failing tactic). The section on departures proves the exact excess that
@c-delort had stated and verified numerically.

This is a support lemma for the endpoint transfer notes.  It says nothing about any fixed orbit.
-/

namespace CollatzConjecture.PairGapMartingale

open Finset

/-- The pair gap `1 + J_t(3x+2) - J_t(x)`, with `J = shortcutOddCount`. -/
def gap (t x : ℕ) : ℤ :=
  1 + (shortcutOddCount t (3 * x + 2) : ℤ) - (shortcutOddCount t x : ℤ)

theorem oddCount_pair (t x a : ℕ) (ha : a % 2 = 1) :
    shortcutOddCount (t + 1) x + shortcutOddCount (t + 1) (x + 2 ^ t * a) =
      2 * shortcutOddCount t x + 1 := by
  have h := shortcutIterate_add_two_pow_mul t x a
  have ho : (3 ^ shortcutOddCount t x * a) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, ha]
    simp
  rw [shortcutOddCount_succ_last, shortcutOddCount_succ_last, shortcutOddCount_add_pow, h]
  omega

theorem gap_shift (t x : ℕ) : gap t (x + 2 ^ t) = gap t x := by
  have h1 := shortcutOddCount_add_pow t x 1
  have h2 := shortcutOddCount_add_pow t (3 * x + 2) 3
  have e : 3 * (x + 2 ^ t) + 2 = 3 * x + 2 + 2 ^ t * 3 := by ring
  unfold gap
  rw [e, h2]
  rw [mul_one] at h1
  rw [h1]

/-- One step of the martingale on the two lifts of a residue. -/
theorem gap_pair (t x : ℕ) : gap (t + 1) x + gap (t + 1) (x + 2 ^ t) = 2 * gap t x := by
  have h1 := oddCount_pair t x 1 rfl
  have h2 := oddCount_pair t (3 * x + 2) 3 rfl
  have e : 3 * (x + 2 ^ t) + 2 = 3 * x + 2 + 2 ^ t * 3 := by ring
  unfold gap
  rw [e]
  rw [mul_one] at h1
  omega

theorem sum_double (f : ℕ → ℤ) (t : ℕ) :
    ∑ x ∈ range (2 ^ (t + 1)), f x = ∑ x ∈ range (2 ^ t), (f x + f (x + 2 ^ t)) := by
  have e : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  rw [e, sum_range_add, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by rw [add_comm]

theorem sum_gap_succ (t : ℕ) :
    ∑ x ∈ range (2 ^ (t + 1)), gap (t + 1) x = 2 * ∑ x ∈ range (2 ^ t), gap t x := by
  rw [sum_double, mul_sum]
  exact sum_congr rfl fun x _ => gap_pair t x

/-- The average of the pair gap is exactly one. -/
theorem sum_gap (t : ℕ) : ∑ x ∈ range (2 ^ t), gap t x = 2 ^ t := by
  induction t with
  | zero => simp [gap, shortcutOddCount]
  | succ t ih => rw [sum_gap_succ, ih]; ring

theorem two_mul_abs_gap_le (t x : ℕ) :
    2 * |gap t x| ≤ |gap (t + 1) x| + |gap (t + 1) (x + 2 ^ t)| := by
  have h := abs_add_le (gap (t + 1) x) (gap (t + 1) (x + 2 ^ t))
  rw [gap_pair, abs_mul, abs_two] at h
  exact h

/-- The average of the absolute pair gap is nondecreasing. -/
theorem sum_abs_gap_succ (t : ℕ) :
    2 * ∑ x ∈ range (2 ^ t), |gap t x| ≤ ∑ x ∈ range (2 ^ (t + 1)), |gap (t + 1) x| := by
  rw [sum_double, mul_sum]
  exact sum_le_sum fun x _ => two_mul_abs_gap_le t x

/-! ### Exact growth: departures from ties -/

/-- The gap moves by at most one at each step. -/
theorem gap_step (t x : ℕ) : gap (t + 1) x ≤ gap t x + 1 ∧ gap t x ≤ gap (t + 1) x + 1 := by
  unfold gap
  rw [shortcutOddCount_succ_last, shortcutOddCount_succ_last]
  omega

/-- The absolute gap gains exactly two on a pair that leaves a tie, and nothing otherwise. -/
theorem abs_gap_pair (t x : ℕ) :
    |gap (t + 1) x| + |gap (t + 1) (x + 2 ^ t)| =
      2 * |gap t x| + (if gap t x = 0 ∧ gap (t + 1) x ≠ 0 then 2 else 0) := by
  have p := gap_pair t x
  have s := gap_step t x
  rcases abs_cases (gap (t + 1) x) with h1 | h1 <;>
  rcases abs_cases (gap (t + 1) (x + 2 ^ t)) with h2 | h2 <;>
  rcases abs_cases (gap t x) with h3 | h3 <;>
  split_ifs with c <;> omega

/-- Residues below `2^t` whose gap is zero at time `t` and nonzero at time `t+1`. -/
def departures (t : ℕ) : ℕ :=
  ((range (2 ^ t)).filter fun x => gap t x = 0 ∧ gap (t + 1) x ≠ 0).card

theorem sum_abs_gap_succ_eq (t : ℕ) :
    ∑ x ∈ range (2 ^ (t + 1)), |gap (t + 1) x| =
      2 * ∑ x ∈ range (2 ^ t), |gap t x| + 2 * departures t := by
  rw [sum_double, sum_congr rfl fun x _ => abs_gap_pair t x, sum_add_distrib, ← mul_sum,
    ← sum_filter, sum_const, nsmul_eq_mul, departures]
  ring

/-- The absolute sum is `2^t` plus the weighted number of earlier departures. -/
theorem sum_abs_gap_eq (t : ℕ) :
    ∑ x ∈ range (2 ^ t), |gap t x| =
      2 ^ t + ∑ s ∈ range t, 2 ^ (t - s) * (departures s : ℤ) := by
  induction t with
  | zero => simp [gap, shortcutOddCount]
  | succ t ih =>
    have e : ∑ s ∈ range t, (2:ℤ) ^ (t + 1 - s) * (departures s : ℤ) =
        2 * ∑ s ∈ range t, (2:ℤ) ^ (t - s) * (departures s : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have lt := mem_range.mp hs
      rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ]
      ring
    rw [sum_abs_gap_succ_eq, ih, sum_range_succ, e, show t + 1 - t = 1 by omega]
    ring

/-! ### Bounded stopping times -/

/-- `tau` is a 2-adic stopping time: the event `tau = s` depends only on the residue mod `2^s`. -/
def IsStopping (tau : ℕ → ℕ) : Prop :=
  ∀ x y, x ≡ y [MOD 2 ^ tau x] → tau y = tau x

theorem IsStopping.le_iff {tau : ℕ → ℕ} (h : IsStopping tau) {t x y : ℕ}
    (hxy : x ≡ y [MOD 2 ^ t]) : tau x ≤ t ↔ tau y ≤ t := by
  constructor
  · intro hx
    rw [h x y (hxy.of_dvd (pow_dvd_pow 2 hx))]
    exact hx
  · intro hy
    rw [h y x (hxy.symm.of_dvd (pow_dvd_pow 2 hy))]
    exact hy

theorem sum_nonneg_of_pair (d : ℕ → ℤ) (t k : ℕ)
    (hper : ∀ x, d (x + 2 ^ (t + 1)) = d x)
    (hpair : ∀ x, 0 ≤ d x + d (x + 2 ^ t)) :
    0 ≤ ∑ x ∈ range (2 ^ (t + 1 + k)), d x := by
  induction k with
  | zero =>
    rw [add_zero, sum_double]
    exact sum_nonneg fun x _ => hpair x
  | succ k ih =>
    have hp : ∀ m x, d (x + 2 ^ (t + 1) * m) = d x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m im =>
        intro x
        rw [Nat.mul_succ, ← add_assoc, hper, im]
    rw [← add_assoc, sum_double]
    have e : ∀ x ∈ range (2 ^ (t + 1 + k)), d x + d (x + 2 ^ (t + 1 + k)) = 2 * d x := by
      intro x _
      rw [pow_add 2 (t + 1) k, hp]
      ring
    rw [sum_congr rfl e, ← mul_sum]
    exact mul_nonneg (by norm_num) ih

/-- Optional stopping for any family which is a submartingale on residues. -/
theorem stopped_le (F : ℕ → ℕ → ℤ) (hper : ∀ t x, F t (x + 2 ^ t) = F t x)
    (hsub : ∀ t x, 2 * F t x ≤ F (t + 1) x + F (t + 1) (x + 2 ^ t))
    {tau : ℕ → ℕ} (hs : IsStopping tau) {N : ℕ} (hN : ∀ x, tau x ≤ N) :
    ∑ x ∈ range (2 ^ N), F (tau x) x ≤ ∑ x ∈ range (2 ^ N), F N x := by
  have key : ∀ t, t ≤ N → ∑ x ∈ range (2 ^ N), F (tau x) x ≤
      ∑ x ∈ range (2 ^ N), F (max t (tau x)) x := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      refine (ih (by omega)).trans ?_
      rw [← sub_nonneg, ← sum_sub_distrib]
      obtain ⟨k, rfl⟩ : ∃ k, N = t + 1 + k := ⟨N - (t + 1), by omega⟩
      have hd : ∀ x, F (max (t + 1) (tau x)) x - F (max t (tau x)) x =
          if tau x ≤ t then F (t + 1) x - F t x else 0 := by
        intro x
        split_ifs with h
        · rw [max_eq_left (by omega : tau x ≤ t + 1), max_eq_left h]
        · rw [max_eq_right (by omega : t + 1 ≤ tau x), max_eq_right (by omega : t ≤ tau x),
            sub_self]
      simp only [hd]
      have hper2 : ∀ x, F t (x + 2 ^ (t + 1)) = F t x := by
        intro x
        have e : x + 2 ^ (t + 1) = x + 2 ^ t + 2 ^ t := by ring
        rw [e, hper, hper]
      apply sum_nonneg_of_pair
      · intro x
        have hc : x + 2 ^ (t + 1) ≡ x [MOD 2 ^ t] := by
          have : 2 ^ (t + 1) ≡ 0 [MOD 2 ^ t] :=
            (Nat.modEq_zero_iff_dvd).mpr (pow_dvd_pow 2 (Nat.le_succ t))
          simpa using this.add_left x
        have hi := hs.le_iff hc
        rw [hper, hper2]
        by_cases h : tau x ≤ t
        · rw [ite_eq_left h, ite_eq_left (hi.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hi.mp h'))]
      · intro x
        have hc : x + 2 ^ t ≡ x [MOD 2 ^ t] := by
          have : 2 ^ t ≡ 0 [MOD 2 ^ t] := (Nat.modEq_zero_iff_dvd).mpr dvd_rfl
          simpa using this.add_left x
        have hi := hs.le_iff hc
        by_cases h : tau x ≤ t
        · rw [ite_eq_left h, ite_eq_left (hi.mpr h), hper]
          have := hsub t x
          linarith
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hi.mp h'))]
          norm_num
  refine (key N le_rfl).trans (le_of_eq ?_)
  exact sum_congr rfl fun x _ => by rw [max_eq_left (hN x)]

/-- The signed stopped sum is exact: the stopped gap still averages to one. -/
theorem sum_gap_stopped {tau : ℕ → ℕ} (hs : IsStopping tau) {N : ℕ} (hN : ∀ x, tau x ≤ N) :
    ∑ x ∈ range (2 ^ N), gap (tau x) x = 2 ^ N := by
  apply le_antisymm
  · rw [← sum_gap N]
    exact stopped_le gap gap_shift (fun t x => (gap_pair t x).ge) hs hN
  · have h := stopped_le (fun t x => -gap t x) (fun t x => by simp only [gap_shift])
      (fun t x => by have := gap_pair t x; linarith) hs hN
    simp only [sum_neg_distrib, sum_gap] at h
    linarith

/-- The unsigned stopped sum is at most the unsigned sum at the horizon. -/
theorem sum_abs_gap_stopped {tau : ℕ → ℕ} (hs : IsStopping tau) {N : ℕ}
    (hN : ∀ x, tau x ≤ N) :
    ∑ x ∈ range (2 ^ N), |gap (tau x) x| ≤ ∑ x ∈ range (2 ^ N), |gap N x| :=
  stopped_le (fun t x => |gap t x|) (fun t x => by simp only [gap_shift])
    two_mul_abs_gap_le hs hN

/-- Signed over unsigned is at least `1/H` at every stopping time bounded by `N`. -/
theorem stopped_ratio {tau : ℕ → ℕ} (hs : IsStopping tau) {N : ℕ} (hN : ∀ x, tau x ≤ N)
    {H : ℤ} (hH : ∑ x ∈ range (2 ^ N), |gap N x| ≤ H * 2 ^ N) :
    ∑ x ∈ range (2 ^ N), |gap (tau x) x| ≤ H * ∑ x ∈ range (2 ^ N), gap (tau x) x := by
  rw [sum_gap_stopped hs hN]
  exact (sum_abs_gap_stopped hs hN).trans hH

end CollatzConjecture.PairGapMartingale
