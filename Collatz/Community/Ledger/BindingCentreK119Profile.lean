import Mathlib

/- [lean-f] Binding centre complete profile k1-19 SplitMu510
   (lean-90523e6abfaa). Abstract exact-rational finite algebra only.
   Tables are the exact finite-check output of
   audit/verify_thinking_f_0517_1222.py (121 checks PASS, subset-sum
   DP over the 19 centres pi = 200p). This file packages the tables
   and their internal relations; identification with Collatz kernels
   is NOT proved here, coverage lean-647421c29819 remains blocker,
   persistence/Gamma NOT established. -/
namespace BindingCentreK119Profile

/-- The 19 centres pi = 200 * p. -/
def pi : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- Exact centre-alignment hits by subset size k = 1..19. -/
def hits : ℕ → ℕ
  | 1 => 19
  | 2 => 36
  | 3 => 112
  | 4 => 245
  | 5 => 429
  | 6 => 616
  | 7 => 737
  | 8 => 712
  | 9 => 547
  | 10 => 327
  | 11 => 149
  | 12 => 46
  | 13 => 8
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

/-- Distinct subset sums by k = 1..19. -/
def distinct : ℕ → ℕ
  | 1 => 19
  | 2 => 56
  | 3 => 106
  | 4 => 161
  | 5 => 209
  | 6 => 253
  | 7 => 289
  | 8 => 312
  | 9 => 328
  | 10 => 328
  | 11 => 312
  | 12 => 289
  | 13 => 253
  | 14 => 209
  | 15 => 161
  | 16 => 106
  | 17 => 56
  | 18 => 19
  | 19 => 1
  | _ => 0

/-- Tail counts |mean - mu| > t for t = 1/2, 1, 3/2, 2 at k = 9. -/
def tail9 : ℕ → ℕ
  | 1 => 83568
  | 2 => 72611
  | 3 => 65794
  | 4 => 55776
  | _ => 0

/-- Tail counts at k = 10. -/
def tail10 : ℕ → ℕ
  | 1 => 82646
  | 2 => 72064
  | 3 => 61046
  | 4 => 51599
  | _ => 0

/-- Tail counts at k = 17. -/
def tail17 : ℕ → ℕ
  | 1 => 115
  | 2 => 72
  | 3 => 40
  | 4 => 18
  | _ => 0

/-- Tail counts at k = 18. -/
def tail18 : ℕ → ℕ
  | 1 => 12
  | 2 => 6
  | 3 => 0
  | 4 => 0
  | _ => 0

theorem pi_length : pi.length = 19 := by decide

theorem pi_sum : pi.sum = 4071 := by decide

/-- Mean of centres p = pi/200 is mu = 4071/3800. -/
theorem mean_eq : (4071 : ℚ) / (19 * 200) = 4071 / 3800 := by norm_num

/-- Population variance numerator: with p - mu = (19*pi - 4071)/3800,
    sum (19*pi - 4071)^2 = 63627674392 exactly. -/
theorem popvar_num :
    (pi.map fun x => (19 * x - 4071) ^ 2).sum = 63627674392 := by
  decide

/-- Population variance of p is 418603121/1805000 (exact):
    63627674392 / (3800^2 * 19) reduces to it. -/
theorem popvar_eq :
    (63627674392 : ℚ) / (3800 ^ 2 * 19) = 418603121 / 1805000 := by
  norm_num

/-- Centre gaps alternate 608/490 (in pi units), all positive:
    centres are strictly increasing with min gap 490. -/
theorem pi_gaps :
    pi[1]! - pi[0]! = 608 ∧ pi[2]! - pi[1]! = 490 ∧
    pi[18]! - pi[17]! = 490 ∧ pi[0]! = -4823 ∧ pi[18]! = 5177 := by
  decide

/-- Hit extinction: exact centre alignment vanishes for k >= 14. -/
theorem hits_extinct {k : ℕ} (hk : 14 ≤ k) (hk' : k ≤ 19) :
    hits k = 0 := by
  interval_cases k <;> decide

theorem hits_pos {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 13) :
    0 < hits k := by
  interval_cases k <;> decide

theorem hits_peak : hits 7 = 737 ∧ ∀ k, 1 ≤ k → k ≤ 19 → hits k ≤ 737 := by
  refine ⟨by decide, ?_⟩
  intro k hk hk'
  interval_cases k <;> decide

/-- Complement support symmetry of distinct counts (no hit symmetry
    is claimed): distinct k = distinct (19 - k) for 1 <= k <= 18,
    with distinct 19 = 1. -/
theorem distinct_complement {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 18) :
    distinct k = distinct (19 - k) := by
  interval_cases k <;> decide

theorem distinct_peak :
    distinct 9 = 328 ∧ distinct 10 = 328 ∧ distinct 19 = 1 ∧
    ∀ k, 1 ≤ k → k ≤ 19 → distinct k ≤ 328 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k hk hk'
  interval_cases k <;> decide

/-- Miss floors: 59/(100k) for k = 2..5 and 9/(100k) for k = 6..17
    are positive and the k = 18, 19 floors 1/36, 177/950 exceed the
    k = 17 floor 9/1700. -/
theorem miss_floors :
    (0 : ℚ) < 59 / 100 ∧ (0 : ℚ) < 9 / 100 ∧
    (9 : ℚ) / 1700 < 1 / 36 ∧ (1 : ℚ) / 36 < 177 / 950 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Max gap 76/(25k) dominates min gaps 59/(100k) and 9/(100k);
    k = 18 min gap 49/360. -/
theorem gap_order :
    (9 : ℚ) / 100 < 59 / 100 ∧ (59 : ℚ) / 100 < 76 / 25 ∧
    (0 : ℚ) < 49 / 360 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Tail counts decrease in the threshold at k = 9, 10, 17, 18 and
    vanish at k = 18 for thresholds 3/2 and 2. -/
theorem tails_mono :
    tail9 4 ≤ tail9 3 ∧ tail9 3 ≤ tail9 2 ∧ tail9 2 ≤ tail9 1 ∧
    tail10 4 ≤ tail10 3 ∧ tail10 3 ≤ tail10 2 ∧ tail10 2 ≤ tail10 1 ∧
    tail17 4 ≤ tail17 3 ∧ tail17 3 ≤ tail17 2 ∧ tail17 2 ≤ tail17 1 ∧
    tail18 3 = 0 ∧ tail18 4 = 0 ∧ tail18 2 ≤ tail18 1 := by
  decide

/-- LOO influence at k = 18: sign split 10/9, min influence
    59/5700 > 0, max influence 23927/17100. -/
theorem loo_bounds :
    10 + 9 = 19 ∧ (0 : ℚ) < 59 / 5700 ∧
    (59 : ℚ) / 5700 < 23927 / 17100 := by
  refine ⟨by decide, by norm_num, by norm_num⟩

end BindingCentreK119Profile

#print axioms BindingCentreK119Profile.popvar_num
#print axioms BindingCentreK119Profile.popvar_eq
#print axioms BindingCentreK119Profile.hits_extinct
#print axioms BindingCentreK119Profile.distinct_complement
#print axioms BindingCentreK119Profile.tails_mono
