import Collatz.Community.Ledger.HV18Survival

/-!
# Cubic survival for terminal-dominant restricted-minima words

This file proves a restricted survival estimate, not the unrestricted
`HV18Survival.SurvivalBound`. A sufficiently dominant final constant-letter
run removes the corresponding ternary factor from the accepted path upper
bound. An exact power comparison then gives the cubic source estimate.

The explicit family `geometricWord n` has `n` separated B-runs of lengths
`1, 3, ..., 3^(n-1)`, with A-runs of the same lengths between them. Thus its
run count is unbounded. The theorem quantifies over every positive legal
realization of every word in this family; it assumes no fixed run budget.
The divisibility mechanism is elementary, and no novelty claim is made.
-/

namespace CollatzConjecture.HV18TerminalSurvival

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

theorem binaryCost_replicate (l : Letter) (n : ℕ) :
    binaryCost (List.replicate n l) = n * bcost l := by
  induction n with
  | zero => simp [binaryCost]
  | succ n ih =>
    change bcost l + binaryCost (List.replicate n l) = (n + 1) * bcost l
    rw [ih]
    ring

/-- The terminal endpoint contains the full ternary factor of an A-run,
or its successor contains the full ternary factor of a B-run. -/
theorem terminal_run_ternary_le {n w u : ℕ} (l : Letter)
    (hw : 0 < w) (h : Path (List.replicate n l) w u) :
    3 ^ (n * tcost l) ≤ u + 1 := by
  cases l with
  | A =>
    simpa only [tcost, Nat.mul_one] using
      (path_A_run_ternary_le h hw).trans (Nat.le_succ u)
  | B =>
    have h9 : (3 : ℕ) ^ (n * tcost B) = 9 ^ n := by
      simp only [tcost]
      rw [Nat.mul_comm n 2, pow_mul]
      norm_num
    rw [h9]
    exact path_B_run_ternary_le h

/-- The terminal run cancels its own ternary factor from the path estimate.
The prefix may have arbitrary length, run count, and order of letters. -/
theorem terminal_run_pow_le {P : List Letter} {n w u : ℕ} (l : Letter)
    (hw : 0 < w) (h : Path (P ++ List.replicate n l) w u) :
    2 ^ binaryCost (P ++ List.replicate n l) ≤
      3 ^ ternaryCost P * (w + 1) := by
  obtain ⟨y, hP, hrun⟩ := path_append_split h
  have hy : 0 < y := hw.trans_le (path_le hP)
  have hterminal := terminal_run_ternary_le l hy hrun
  have hupper := HV18Survival.path_succ_pow_le h
  have hcost : ternaryCost (P ++ List.replicate n l) =
      ternaryCost P + n * tcost l := by
    rw [ternaryCost_append, ternaryCost_replicate]
  have hmul : 3 ^ (n * tcost l) * 2 ^ binaryCost (P ++ List.replicate n l) ≤
      3 ^ (n * tcost l) * (3 ^ ternaryCost P * (w + 1)) := by
    calc
      3 ^ (n * tcost l) * 2 ^ binaryCost (P ++ List.replicate n l) =
          2 ^ binaryCost (P ++ List.replicate n l) * 3 ^ (n * tcost l) := by ring
      _ ≤ 2 ^ binaryCost (P ++ List.replicate n l) * (u + 1) :=
        Nat.mul_le_mul_left _ hterminal
      _ ≤ 3 ^ ternaryCost (P ++ List.replicate n l) * (w + 1) := hupper
      _ = 3 ^ (n * tcost l) * (3 ^ ternaryCost P * (w + 1)) := by
        rw [hcost, pow_add]
        ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Exact integer arithmetic behind the terminal-run estimate. -/
theorem cubic_of_pow_budget {D t w : ℕ}
    (h : 2 ^ D ≤ 3 ^ t * (w + 1)) (hbudget : 12 * t ≤ 5 * D) :
    2 ^ D ≤ (w + 1) ^ 3 := by
  have hbase : (3 : ℕ) ^ (15 * t) ≤ 2 ^ (24 * t) := by
    have hp := Nat.pow_le_pow_left (by decide : (3 : ℕ) ^ 5 ≤ 2 ^ 8) (3 * t)
    simpa only [← pow_mul, show 5 * (3 * t) = 15 * t by ring,
      show 8 * (3 * t) = 24 * t by ring] using hp
  have hbudget' : 24 * t ≤ 10 * D := by omega
  have h15 : (2 : ℕ) ^ (15 * D) ≤ 2 ^ (10 * D) * (w + 1) ^ 15 := by
    calc
      2 ^ (15 * D) = (2 ^ D) ^ 15 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (3 ^ t * (w + 1)) ^ 15 := Nat.pow_le_pow_left h 15
      _ = 3 ^ (15 * t) * (w + 1) ^ 15 := by
        rw [mul_pow, ← pow_mul]
        congr 2
        ring
      _ ≤ 2 ^ (24 * t) * (w + 1) ^ 15 := Nat.mul_le_mul_right _ hbase
      _ ≤ 2 ^ (10 * D) * (w + 1) ^ 15 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hbudget')
  have hcancel : (2 : ℕ) ^ (10 * D) * 2 ^ (5 * D) ≤
      2 ^ (10 * D) * (w + 1) ^ 15 := by
    simpa only [← pow_add, show 10 * D + 5 * D = 15 * D by ring] using h15
  have h5 : ((2 : ℕ) ^ D) ^ 5 ≤ ((w + 1) ^ 3) ^ 5 := by
    have hh := Nat.le_of_mul_le_mul_left hcancel (by positivity)
    simpa only [← pow_mul, show D * 5 = 5 * D by ring,
      show 3 * 5 = 15 by decide] using hh
  by_contra hnot
  have hlt : (w + 1) ^ 3 < (2 : ℕ) ^ D := lt_of_not_ge hnot
  exact (not_lt_of_ge h5) (Nat.pow_lt_pow_left hlt (by decide))

/-- Cubic source bound for any terminal constant-letter run satisfying the
explicit arithmetic budget. This is not a theorem for all words. -/
theorem cubic_of_terminal_budget {P : List Letter} {n w u : ℕ} (l : Letter)
    (hw : 0 < w) (h : Path (P ++ List.replicate n l) w u)
    (hbudget : 12 * ternaryCost P ≤ 5 * binaryCost (P ++ List.replicate n l)) :
    2 ^ binaryCost (P ++ List.replicate n l) ≤ (w + 1) ^ 3 :=
  cubic_of_pow_budget (terminal_run_pow_le l hw h) hbudget

theorem survival_of_terminal_budget {P : List Letter} {n w u : ℕ} (l : Letter)
    (hw : 0 < w) (h : Path (P ++ List.replicate n l) w u)
    (hbudget : 12 * ternaryCost P ≤ 5 * binaryCost (P ++ List.replicate n l)) :
    2 ^ binaryCost (P ++ List.replicate n l) ≤ 8 * w ^ 3 := by
  calc
    2 ^ binaryCost (P ++ List.replicate n l) ≤ (w + 1) ^ 3 :=
      cubic_of_terminal_budget l hw h hbudget
    _ ≤ (2 * w) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * w ^ 3 := by ring

private theorem no_overlong_of_cubic {K D w : ℕ}
    (hwK : w < 2 ^ (K + 1)) (hK : 12 ≤ K)
    (hS : 2 ^ D ≤ 8 * w ^ 3)
    (hover : w ^ 2 * 2 ^ (5 * K) < 2 ^ (2 * D + 2)) : False := by
  have hlong : w ^ 2 * 2 ^ (5 * K) < w ^ 2 * (256 * w ^ 4) := by
    calc
      w ^ 2 * 2 ^ (5 * K) < 2 ^ (2 * D + 2) := hover
      _ = 4 * (2 ^ D) ^ 2 := by rw [pow_add, pow_mul']; ring
      _ ≤ 4 * (8 * w ^ 3) ^ 2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS 2)
      _ = w ^ 2 * (256 * w ^ 4) := by ring
  have h5 : (2 : ℕ) ^ (5 * K) < 256 * w ^ 4 :=
    Nat.lt_of_mul_lt_mul_left hlong
  have hwidth : w ^ 4 < (2 ^ (K + 1)) ^ 4 :=
    Nat.pow_lt_pow_left hwK (by decide)
  have hwidthpow : ((2 : ℕ) ^ (K + 1)) ^ 4 = 16 * 2 ^ (4 * K) := by
    rw [← pow_mul, show (K + 1) * 4 = 4 * K + 4 by ring, pow_add]
    norm_num
    ring
  have hcancel : (2 : ℕ) ^ (4 * K) * 2 ^ K < 2 ^ (4 * K) * 4096 := by
    calc
      2 ^ (4 * K) * 2 ^ K = 2 ^ (5 * K) := by
        rw [← pow_add]
        congr 1
        ring
      _ < 256 * w ^ 4 := h5
      _ < 256 * (2 ^ (K + 1)) ^ 4 :=
        Nat.mul_lt_mul_of_pos_left hwidth (by decide)
      _ = 2 ^ (4 * K) * 4096 := by rw [hwidthpow]; ring
  have hsmall : (2 : ℕ) ^ K < 4096 := Nat.lt_of_mul_lt_mul_left hcancel
  have hlarge : 4096 ≤ (2 : ℕ) ^ K := by
    calc
      4096 = (2 : ℕ) ^ 12 := by decide
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
  omega

/-- Terminal-dominant words cannot be the actual overlong source word from
`HV18Survival.jointShell_overlong_source` at shell rank at least twelve.
This excludes only witnesses satisfying the displayed terminal budget. -/
theorem no_overlong_terminal_budget {P : List Letter} {n w u K : ℕ} (l : Letter)
    (hw : 0 < w) (hwK : w < 2 ^ (K + 1))
    (h : Path (P ++ List.replicate n l) w u)
    (hbudget : 12 * ternaryCost P ≤ 5 * binaryCost (P ++ List.replicate n l))
    (hK : 12 ≤ K)
    (hover : w ^ 2 * 2 ^ (5 * K) <
      2 ^ (2 * binaryCost (P ++ List.replicate n l) + 2)) : False :=
  no_overlong_of_cubic hwK hK (survival_of_terminal_budget l hw h hbudget) hover

/-- Counts of the two actual letters, avoiding an extra decidable-equality
instance on the existing alphabet. -/
def countA : List Letter → ℕ
  | [] => 0
  | A :: P => 1 + countA P
  | B :: P => countA P

def countB : List Letter → ℕ
  | [] => 0
  | A :: P => countB P
  | B :: P => 1 + countB P

theorem costs_eq_counts (P : List Letter) :
    binaryCost P = countA P + 3 * countB P ∧
      ternaryCost P = countA P + 2 * countB P := by
  induction P with
  | nil => simp [binaryCost, ternaryCost, countA, countB]
  | cons l P ih =>
    rcases ih with ⟨hb, ht⟩
    cases l <;> simp only [binaryCost, ternaryCost, bcost, tcost, countA, countB, hb, ht]
    all_goals omega

/-- For a B-terminal word, the budget is exactly `7*aP + 9*bP ≤ 15*n`.
In terms of total counts `a=aP`, `b=bP+n`, this is `7*a+9*b ≤ 24*n`. -/
theorem terminal_B_budget_iff (P : List Letter) (n : ℕ) :
    12 * ternaryCost P ≤ 5 * binaryCost (P ++ List.replicate n B) ↔
      7 * countA P + 9 * countB P ≤ 15 * n := by
  obtain ⟨hb, ht⟩ := costs_eq_counts P
  rw [HV18Survival.binaryCost_append, binaryCost_replicate, hb, ht]
  simp only [bcost]
  omega

theorem cubic_of_terminal_B_counts {P : List Letter} {n w u : ℕ}
    (hw : 0 < w) (h : Path (P ++ List.replicate n B) w u)
    (hcounts : 7 * countA P + 9 * countB P ≤ 15 * n) :
    2 ^ binaryCost (P ++ List.replicate n B) ≤ (w + 1) ^ 3 :=
  cubic_of_terminal_budget B hw h ((terminal_B_budget_iff P n).mpr hcounts)

/-- The geometric sum is kept in natural arithmetic, with no division. -/
def geometricSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => geometricSum n + 3 ^ n

theorem geometricSum_identity (n : ℕ) :
    2 * geometricSum n + 1 = 3 ^ n := by
  induction n with
  | zero => simp [geometricSum]
  | succ n ih =>
    simp only [geometricSum, pow_succ]
    omega

/-- `A^1 B^1 A^3 B^3 ... A^(3^(n-1)) B^(3^(n-1))`. Every run is
nonempty, so the number of separated B-runs is exactly `n`. -/
def geometricWord : ℕ → List Letter
  | 0 => []
  | n + 1 => (geometricWord n ++ List.replicate (3 ^ n) A) ++
      List.replicate (3 ^ n) B

theorem geometricWord_costs (n : ℕ) :
    binaryCost (geometricWord n) = 4 * geometricSum n ∧
      ternaryCost (geometricWord n) = 3 * geometricSum n := by
  induction n with
  | zero => simp [geometricWord, geometricSum, binaryCost, ternaryCost]
  | succ n ih =>
    rcases ih with ⟨hb, ht⟩
    simp only [geometricWord, geometricSum, HV18Survival.binaryCost_append,
      ternaryCost_append, binaryCost_replicate, ternaryCost_replicate, bcost, tcost, hb, ht]
    constructor <;> ring

/-- The cubic estimate holds for every positive legal realization of every
geometric word, with no bound on the number of runs. -/
theorem geometricWord_cubic {n w u : ℕ} (hw : 0 < w)
    (h : Path (geometricWord n) w u) :
    2 ^ binaryCost (geometricWord n) ≤ (w + 1) ^ 3 := by
  cases n with
  | zero =>
    simp only [geometricWord, binaryCost, pow_zero]
    exact Nat.one_le_pow 3 (w + 1) (by omega)
  | succ n =>
    change Path ((geometricWord n ++ List.replicate (3 ^ n) A) ++
      List.replicate (3 ^ n) B) w u at h
    apply cubic_of_terminal_budget B hw h
    obtain ⟨hb, ht⟩ := geometricWord_costs n
    have hs := geometricSum_identity n
    simp only [HV18Survival.binaryCost_append, ternaryCost_append,
      binaryCost_replicate, ternaryCost_replicate, bcost, tcost, hb, ht]
    omega

theorem geometricWord_survival {n w u : ℕ} (hw : 0 < w)
    (h : Path (geometricWord n) w u) :
    2 ^ binaryCost (geometricWord n) ≤ 8 * w ^ 3 := by
  calc
    2 ^ binaryCost (geometricWord n) ≤ (w + 1) ^ 3 := geometricWord_cubic hw h
    _ ≤ (2 * w) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * w ^ 3 := by ring

#print axioms terminal_run_pow_le
#print axioms cubic_of_terminal_budget
#print axioms no_overlong_terminal_budget
#print axioms geometricWord_cubic
#print axioms geometricWord_survival

end CollatzConjecture.HV18TerminalSurvival
