import Collatz.Community.Ledger.HeightOneInverseWordPrefix24Data
import Collatz.Community.Ledger.HeightOneInverseWordTail
import Mathlib.Tactic.IntervalCases

/-!
# The scaled envelope of the 24-tick prefixes

For each of the six charts of `HeightOneInverseWordPrefix24Data` (lower −, 0, +, upper −, 0, +),
every listed 24-tick prefix code `c` and every tail `w` within the chart's odds cap,
`scaled_envelope` puts `scale i * weight (decode c ++ w)` inside `[low i, high i]`.

The proof has two parts.

* `prefix_bounds`: a word's weight is `num p / 2 ^ p.length` for a natural `num p`, so the two
  bounds needed from a prefix are inequalities between naturals; `ok` decides them, and the kernel
  evaluates `ok` on all 7,400 listed codes, one literal page of the Data module at a time
  (`chart0` … `chart5`); the pages are joined by `Array.toList_append`, so the kernel never
  has to reduce an array append.
* `envelope_of_ok`: `HeightOneInverseWordTail.weight_append_bounds` carries the prefix bounds to
  every tail within the cap.
-/

namespace CollatzConjecture.HeightOneInverseWordPrefix24

open CollatzConjecture.HeightOneInverseWordPrefix24Data CollatzConjecture.HeightOneInverseWordTail

/-- The numerator of the weight over `2 ^ length`. -/
def num : List Bool → ℕ
  | [] => 0
  | false :: w => 2 ^ w.length + num w
  | true :: w => 3 * num w

theorem weight_eq_num (p : List Bool) : weight p = (num p : ℚ) / 2 ^ p.length := by
  induction p with
  | nil => simp [num]
  | cons b p ih =>
    cases b
    · rw [weight_cons_false, ih]
      simp only [num, List.length_cons, pow_succ]
      push_cast
      field_simp
    · rw [weight_cons_true, ih]
      simp only [num, List.length_cons, pow_succ]
      push_cast
      field_simp

/-- The check on one prefix code, in naturals: the prefix has at most `K` odd steps, and its scaled
weight and scaled weight plus tail allowance lie within `ln / ld` and `hn / hd`, for the scale
`sn / sd`. -/
def ok (K sn sd ln ld hn hd c : ℕ) : Bool :=
  decide (odds (decode c) ≤ K) &&
    (decide (ln * sd * 2 ^ (decode c).length ≤ sn * num (decode c) * ld) &&
      decide (sn * (num (decode c) * 2 ^ (K - odds (decode c)) + 3 ^ K) * hd ≤
        hn * sd * 2 ^ ((decode c).length + K - odds (decode c))))

/-- The natural-number inequalities give the two rational bounds on a prefix. -/
theorem prefix_bounds {K sn sd ln ld hn hd : ℕ} {p : List Bool} (sd_pos : 0 < sd)
    (ld_pos : 0 < ld) (hd_pos : 0 < hd) (fits : odds p ≤ K)
    (lower : ln * sd * 2 ^ p.length ≤ sn * num p * ld)
    (upper : sn * (num p * 2 ^ (K - odds p) + 3 ^ K) * hd ≤
      hn * sd * 2 ^ (p.length + K - odds p)) :
    (ln : ℚ) / ld ≤ sn / sd * weight p ∧
      (sn : ℚ) / sd * (weight p + 3 ^ K / 2 ^ (p.length + K - odds p)) ≤ hn / hd := by
  have split : p.length + K - odds p = p.length + (K - odds p) := by omega
  rw [split] at upper ⊢
  rw [weight_eq_num]
  have lowerQ : (ln : ℚ) * sd * 2 ^ p.length ≤ sn * num p * ld := by exact_mod_cast lower
  have upperQ : (sn : ℚ) * (num p * 2 ^ (K - odds p) + 3 ^ K) * hd ≤
      hn * sd * 2 ^ (p.length + (K - odds p)) := by exact_mod_cast upper
  have sdQ : (0 : ℚ) < sd := by exact_mod_cast sd_pos
  have ldQ : (0 : ℚ) < ld := by exact_mod_cast ld_pos
  have hdQ : (0 : ℚ) < hd := by exact_mod_cast hd_pos
  constructor
  · have value : (sn : ℚ) / sd * (num p / 2 ^ p.length) =
        sn * num p / (sd * 2 ^ p.length) := by field_simp
    rw [value, div_le_div_iff₀ ldQ (by positivity)]
    linarith
  · have value : (sn : ℚ) / sd * (num p / 2 ^ p.length + 3 ^ K / 2 ^ (p.length + (K - odds p))) =
        sn * (num p * 2 ^ (K - odds p) + 3 ^ K) / (sd * 2 ^ (p.length + (K - odds p))) := by
      rw [pow_add]
      field_simp
    rw [value, div_le_div_iff₀ (by positivity) hdQ]
    linarith

/-- A code passing `ok` has its scaled weight inside the interval for every tail within the cap. -/
theorem envelope_of_ok {K sn sd ln ld hn hd c : ℕ} {s lo hi : ℚ} (scale_eq : s = (sn : ℚ) / sd)
    (low_eq : lo = (ln : ℚ) / ld) (high_eq : hi = (hn : ℚ) / hd) (sd_pos : 0 < sd)
    (ld_pos : 0 < ld) (hd_pos : 0 < hd) (good : ok K sn sd ln ld hn hd c = true) (w : List Bool)
    (budget : odds (decode c ++ w) ≤ K) :
    lo ≤ s * weight (decode c ++ w) ∧ s * weight (decode c ++ w) ≤ hi := by
  subst scale_eq low_eq high_eq
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨fits, lower, upper⟩ := good
  obtain ⟨below, above⟩ := prefix_bounds sd_pos ld_pos hd_pos fits lower upper
  obtain ⟨least, most⟩ := weight_append_bounds (decode c) w K budget
  have scale_nonneg : (0 : ℚ) ≤ (sn : ℚ) / sd := by positivity
  exact ⟨le_trans below (mul_le_mul_of_nonneg_left least scale_nonneg),
    le_trans (mul_le_mul_of_nonneg_left most scale_nonneg) above⟩

theorem chart0 : ∀ c ∈ codes0.toList,
    ok 16 6561 1 27518821983 4194304 4894981547841 536870912 c = true := by
  have all : codes0.toList.all (ok 16 6561 1 27518821983 4194304 4894981547841 536870912) = true := by
    unfold codes0
    simp only [Array.toList_append, List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  exact List.all_eq_true.mp all

theorem chart1 : ∀ c ∈ codes1.toList,
    ok 17 2187 1 36691769205 16777216 5326855541217 2147483648 c = true := by
  have all : codes1.toList.all (ok 17 2187 1 36691769205 16777216 5326855541217 2147483648) = true := by
    unfold codes1
    simp only [Array.toList_append, List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  exact List.all_eq_true.mp all

theorem chart2 : ∀ c ∈ codes2.toList,
    ok 18 729 1 12230589735 16777216 3682165476321 4294967296 c = true := by
  have all : codes2.toList.all (ok 18 729 1 12230589735 16777216 3682165476321 4294967296) = true := by
    unfold codes2
    simp only [Array.toList_append, List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  exact List.all_eq_true.mp all

theorem chart3 : ∀ c ∈ codes3.toList,
    ok 23 3 1 12582909 4194304 442575526113 34359738368 c = true := by
  have all : codes3.toList.all (ok 23 3 1 12582909 4194304 442575526113 34359738368) = true := by
    unfold codes3
    simp only [Array.toList_append, List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  exact List.all_eq_true.mp all

theorem chart4 : ∀ c ∈ codes4.toList,
    ok 24 1 1 16777215 16777216 370741709025 34359738368 c = true := by
  have all : codes4.toList.all (ok 24 1 1 16777215 16777216 370741709025 34359738368) = true := by
    unfold codes4
    simp only [Array.toList_append, List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  exact List.all_eq_true.mp all

theorem chart5 : ∀ c ∈ codes5.toList,
    ok 25 1 3 5592405 16777216 391878605025 137438953472 c = true := by
  have all : codes5.toList.all (ok 25 1 3 5592405 16777216 391878605025 137438953472) = true := by
    unfold codes5
    simp only [Array.toList_append, List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  exact List.all_eq_true.mp all

/-- Every listed prefix, extended by any tail within the chart's odds cap, has its scaled weight
inside the chart's interval. -/
theorem scaled_envelope (i : Fin 6) (c : ℕ) (hc : c ∈ (codes i).toList)
    (w : List Bool) (budget : odds (decode c ++ w) ≤ cap i) :
    low i ≤ scale i * weight (decode c ++ w) ∧
    scale i * weight (decode c ++ w) ≤ high i := by
  obtain ⟨n, bound⟩ := i
  interval_cases n <;> simp only [codes, cap, scale, low, high] at hc budget ⊢
  · exact envelope_of_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (chart0 c hc) w budget
  · exact envelope_of_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (chart1 c hc) w budget
  · exact envelope_of_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (chart2 c hc) w budget
  · exact envelope_of_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (chart3 c hc) w budget
  · exact envelope_of_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (chart4 c hc) w budget
  · exact envelope_of_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (chart5 c hc) w budget

#print axioms scaled_envelope

end CollatzConjecture.HeightOneInverseWordPrefix24
