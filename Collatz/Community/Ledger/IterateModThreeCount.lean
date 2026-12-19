import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.InverseTreeAverage
import Collatz.Community.Ledger.StoppingTimeDensity

/-! # The iterates modulo three: the exact law

`T = shortcutStep`. Modulo powers of two the iterates `T^k n` are equidistributed
(`IterateResidueUniform`). Modulo `3` they are not: `T^k n mod 3` has period `3 * 2^k` in `n`, and
with `classCount k c` the number of `n < 3 * 2^k` with `T^k n ≡ c (mod 3)`,

* `classCount_zero`: `classCount k 0 = 1` (only `n = 0`);
* `classCount_two`: `classCount k 2 + [k even] = 2^(k+1)`;
* `classCount_one`: `classCount k 1 + [k odd] = 2^k`.

So the class `2` has natural density `2/3 - [k even] / (3 * 2^k)` and the class `1` has density
`1/3 - [k odd] / (3 * 2^k)` (`tendsto_fraction` gives the density `classCount k c / (3 * 2^k)`).

Proof: `T^k (n + 3 * 2^k) = T^k n + 3^(e+1)` keeps the class modulo `3` and flips the parity, so
over the double period each parity takes exactly `classCount k c` values in the class `c`
(`card_parity`); and `T m ≡ 1 (mod 3)` exactly when `m` is even and `m ≡ 2 (mod 3)`. -/

namespace CollatzConjecture.IterateModThreeCount

open CollatzConjecture Finset TerrasBadCount

/-- The number of `n < 3 * 2^k` with `T^k n ≡ c (mod 3)`. -/
def classCount (k c : ℕ) : ℕ :=
  ((range (3 * 2 ^ k)).filter fun n => shortcutStep^[k] n % 3 = c).card

/-- Adding the period `3 * 2^k` adds an odd multiple of `3`. -/
theorem iterate_add_period (k n : ℕ) :
    shortcutStep^[k] (3 * 2 ^ k + n) = shortcutStep^[k] n + 3 ^ odd k n * 3 := by
  have e : 3 * 2 ^ k + n = n + 2 ^ k * 3 := by ring
  rw [e, InverseTreeAverage.iterate_add]

/-- `T^k n mod 3` has period `3 * 2^k`. -/
theorem iterate_add_period_mod (k n : ℕ) :
    shortcutStep^[k] (n + 3 * 2 ^ k) % 3 = shortcutStep^[k] n % 3 := by
  have e : n + 3 * 2 ^ k = 3 * 2 ^ k + n := Nat.add_comm _ _
  rw [e, iterate_add_period, Nat.add_mul_mod_self_right]

/-- Over the double period, each parity takes `classCount k c` values in the class `c`. -/
theorem card_parity (k c : ℕ) {p : ℕ} (hp : p < 2) :
    ((range (3 * 2 ^ k + 3 * 2 ^ k)).filter fun n =>
      shortcutStep^[k] n % 3 = c ∧ shortcutStep^[k] n % 2 = p).card = classCount k c := by
  unfold classCount
  rw [card_filter, card_filter, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h := iterate_add_period k n
  have ho : 3 ^ odd k n * 3 % 2 = 1 := by
    have h1 : Odd (3 ^ odd k n * 3) := (Odd.pow (by decide)).mul (by decide)
    exact Nat.odd_iff.1 h1
  have h3 : shortcutStep^[k] (3 * 2 ^ k + n) % 3 = shortcutStep^[k] n % 3 := by
    rw [h, Nat.add_mul_mod_self_right]
  have h2 : shortcutStep^[k] (3 * 2 ^ k + n) % 2 = (shortcutStep^[k] n + 1) % 2 := by
    rw [h]
    omega
  rw [h3, h2]
  split_ifs <;> omega

/-- A step lands in the class `1` exactly from an even number in the class `2`. -/
theorem step_mod_three_eq_one_iff (m : ℕ) :
    shortcutStep m % 3 = 1 ↔ m % 3 = 2 ∧ m % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have e := two_mul_shortcutStep_of_mod_two_eq_zero h
    omega
  · have e := two_mul_shortcutStep_of_mod_two_eq_one h
    omega

/-- A step lands in the class `0` exactly from an even number in the class `0`. -/
theorem step_mod_three_eq_zero_iff (m : ℕ) :
    shortcutStep m % 3 = 0 ↔ m % 3 = 0 ∧ m % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have e := two_mul_shortcutStep_of_mod_two_eq_zero h
    omega
  · have e := two_mul_shortcutStep_of_mod_two_eq_one h
    omega

theorem three_mul_two_pow_succ (k : ℕ) : 3 * 2 ^ (k + 1) = 3 * 2 ^ k + 3 * 2 ^ k := by ring

/-- The class `1` at level `k + 1` is fed by the class `2` at level `k`. -/
theorem classCount_succ_one (k : ℕ) : classCount (k + 1) 1 = classCount k 2 := by
  rw [← card_parity k 2 (show 0 < 2 by norm_num)]
  unfold classCount
  rw [three_mul_two_pow_succ k]
  refine congrArg Finset.card (filter_congr fun n _ => ?_)
  show shortcutStep^[k + 1] n % 3 = 1 ↔
    shortcutStep^[k] n % 3 = 2 ∧ shortcutStep^[k] n % 2 = 0
  rw [Function.iterate_succ_apply' shortcutStep k n]
  exact step_mod_three_eq_one_iff _

/-- The class `0` at level `k + 1` is fed by the class `0` at level `k`. -/
theorem classCount_succ_zero (k : ℕ) : classCount (k + 1) 0 = classCount k 0 := by
  rw [← card_parity k 0 (show 0 < 2 by norm_num)]
  unfold classCount
  rw [three_mul_two_pow_succ k]
  refine congrArg Finset.card (filter_congr fun n _ => ?_)
  show shortcutStep^[k + 1] n % 3 = 0 ↔
    shortcutStep^[k] n % 3 = 0 ∧ shortcutStep^[k] n % 2 = 0
  rw [Function.iterate_succ_apply' shortcutStep k n]
  exact step_mod_three_eq_zero_iff _

theorem classCount_zero_level (c : ℕ) (hc : c < 3) : classCount 0 c = 1 := by
  interval_cases c <;> first | decide | rfl

/-- Only one start in a period has `T^k n` divisible by `3` (it is `n = 0`). -/
theorem classCount_zero (k : ℕ) : classCount k 0 = 1 := by
  induction k with
  | zero => exact classCount_zero_level 0 (by norm_num)
  | succ k ih => rw [classCount_succ_zero, ih]

/-- The three classes fill the period. -/
theorem classCount_add (k : ℕ) : classCount k 0 + classCount k 1 + classCount k 2 = 3 * 2 ^ k := by
  have h := card_eq_sum_card_fiberwise (s := range (3 * 2 ^ k)) (t := range 3)
    (f := fun n => shortcutStep^[k] n % 3)
    (fun n _ => mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [card_range] at h
  simp only [sum_range_succ, sum_range_zero] at h
  unfold classCount
  omega

/-- **The exact law modulo three.** -/
theorem classCount_two_and_one (k : ℕ) :
    classCount k 2 + (if k % 2 = 0 then 1 else 0) = 2 ^ (k + 1) ∧
      classCount k 1 + (if k % 2 = 1 then 1 else 0) = 2 ^ k := by
  induction k with
  | zero =>
    have b1 := classCount_zero_level 1 (by norm_num)
    have b2 := classCount_zero_level 2 (by norm_num)
    rw [b1, b2]
    first | decide | norm_num
  | succ k ih =>
    obtain ⟨h2, h1⟩ := ih
    have e1 := classCount_succ_one k
    have e0 := classCount_zero (k + 1)
    have es := classCount_add (k + 1)
    have p2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    refine ⟨?_, ?_⟩ <;> split_ifs at h2 ⊢ <;> omega

/-- The class `2`: `classCount k 2 + [k even] = 2^(k+1)`. -/
theorem classCount_two (k : ℕ) : classCount k 2 + (if k % 2 = 0 then 1 else 0) = 2 ^ (k + 1) :=
  (classCount_two_and_one k).1

/-- The class `1`: `classCount k 1 + [k odd] = 2^k`. -/
theorem classCount_one (k : ℕ) : classCount k 1 + (if k % 2 = 1 then 1 else 0) = 2 ^ k :=
  (classCount_two_and_one k).2

open Filter Topology in
/-- The positive `n` with `T^k n ≡ c (mod 3)` have natural density `classCount k c / (3 * 2^k)`. -/
theorem tendsto_fraction (k c : ℕ) :
    Tendsto (positiveStartsFraction fun n => shortcutStep^[k] n % 3 = c) atTop
      (𝓝 ((classCount k c : ℝ) / ((3 * 2 ^ k : ℕ) : ℝ))) :=
  StoppingTimeDensity.tendsto_of_periodic_range
    (fun n => shortcutStep^[k] n % 3 = c) (3 * 2 ^ k) (by positivity)
    (fun n => by
      show shortcutStep^[k] (n + 3 * 2 ^ k) % 3 = c ↔ shortcutStep^[k] n % 3 = c
      rw [iterate_add_period_mod k n])

end CollatzConjecture.IterateModThreeCount
