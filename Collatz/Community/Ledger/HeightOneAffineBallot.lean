import Collatz.Community.Ledger.HeightOneDyadicFibres
import Collatz.Community.Ledger.HeightOnePrefixCount
import Collatz.Community.Ledger.HeightOneBinomialMoment
import Mathlib.Tactic.IntervalCases

/-!
# Prefix tests along an affine family of endpoints

For `e ≤ n`, odd `u` and any gate `h`, the number of `t < 2 ^ n` whose endpoint
`a + 2 ^ e * u * t` passes all `n` prefix tests is `2 ^ e` times the number of points of the
dyadic shell `[2 ^ n, 2 ^ (n + 1))` in the residue class of `a` modulo `2 ^ e` that pass them
(`periodic_affine_count`).  The prefix tests of length at most `n` only see an endpoint modulo
`2 ^ n` (`prefixPass_period`), so the endpoint can be replaced by its representative in the
shell, and `HeightOneDyadicFibres.affine_fibre_count` counts the parameters over each
representative.

With `n = 5 * m` and the gate of `HeightOnePrefixCount`, the binomial moment bound then gives
`3 ^ (3 * m) * 2 ^ (2 * m) * (passing t) ≤ 2 ^ e * 5 ^ (5 * m)` (`weighted_affine_bound`).
-/

namespace CollatzConjecture.HeightOneAffineBallot

open Finset CollatzConjecture.FullHorizonOccupancy

/-- Prefix tests of length at most `n` are unchanged by adding a multiple of `2 ^ n`. -/
theorem prefixPass_period (h : ℕ → ℕ → Bool) {i n : ℕ} (le : i ≤ n) (x q : ℕ) :
    prefixPass h i (x + 2 ^ n * q) = prefixPass h i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have split : (2 : ℕ) ^ n = 2 ^ (i + 1) * 2 ^ (n - (i + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le le]
    simp only [prefixPass, ih (by omega)]
    rw [split, Nat.mul_assoc, odd_count_period]

/-- An endpoint and its representative in the shell pass the same prefix tests. -/
theorem prefixPass_shell (h : ℕ → ℕ → Bool) (n x : ℕ) :
    prefixPass h n (2 ^ n + x % 2 ^ n) = prefixPass h n x := by
  have down := prefixPass_period h (le_refl n) (x % 2 ^ n) (x / 2 ^ n)
  have up := prefixPass_period h (le_refl n) (x % 2 ^ n) 1
  rw [Nat.mod_add_div] at down
  rw [Nat.mul_one, Nat.add_comm (x % 2 ^ n) (2 ^ n)] at up
  rw [up, down]

/-- Adding `2 ^ n` does not change a residue modulo `2 ^ e` when `e ≤ n`. -/
theorem shift_mod {n e : ℕ} (e_le : e ≤ n) (r : ℕ) : (2 ^ n + r) % 2 ^ e = r % 2 ^ e := by
  have split : (2 : ℕ) ^ n = 2 ^ e * 2 ^ (n - e) := by rw [← pow_add, Nat.add_sub_of_le e_le]
  rw [split, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- Passing parameters of an affine family of endpoints, counted on the dyadic shell. -/
theorem periodic_affine_count (h : ℕ → ℕ → Bool) {n e a u : ℕ} (e_le : e ≤ n) (odd : Odd u) :
    ((range (2 ^ n)).filter (fun t => prefixPass h n (a + 2 ^ e * u * t) = true)).card =
      2 ^ e * ((Ico (2 ^ n) (2 ^ (n + 1))).filter
        (fun y => y % 2 ^ e = a % 2 ^ e ∧ prefixPass h n y = true)).card := by
  have pos : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
  have double : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have count := HeightOneDyadicFibres.affine_fibre_count (a := a) e_le odd
    (S := (range (2 ^ n)).filter (fun r => prefixPass h n (2 ^ n + r) = true))
    (filter_subset _ _)
  have left : (range (2 ^ n)).filter (fun t => prefixPass h n (a + 2 ^ e * u * t) = true) =
      (range (2 ^ n)).filter (fun t => (a + 2 ^ e * u * t) % 2 ^ n ∈
        (range (2 ^ n)).filter (fun r => prefixPass h n (2 ^ n + r) = true)) := by
    apply filter_congr
    intro t _
    simp only [mem_filter, mem_range, Nat.mod_lt _ pos, true_and, prefixPass_shell]
  have right : (((range (2 ^ n)).filter (fun r => prefixPass h n (2 ^ n + r) = true)).filter
      (fun y => y % 2 ^ e = a % 2 ^ e)).card =
      ((Ico (2 ^ n) (2 ^ (n + 1))).filter
        (fun y => y % 2 ^ e = a % 2 ^ e ∧ prefixPass h n y = true)).card := by
    apply card_bij (fun r _ => 2 ^ n + r)
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_, hr.1.2⟩
      rw [shift_mod e_le]
      exact hr.2
    · intro r _ r' _ eq
      exact Nat.add_left_cancel eq
    · intro y hy
      simp only [mem_filter, mem_Ico] at hy
      have back : 2 ^ n + (y - 2 ^ n) = y := Nat.add_sub_cancel' hy.1.1
      refine ⟨y - 2 ^ n, ?_, back⟩
      simp only [mem_filter, mem_range]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [back]
        exact hy.2.2
      · rw [← shift_mod e_le, back]
        exact hy.2.1
  rw [left, count, right]

/-- Weighted bound for the gate `2 ^ i * 256 ^ k < C * 769 ^ k` at length `5 * m`. -/
theorem weighted_affine_bound {C m e a u : ℕ} (C_pos : 0 < C) (m_pos : 0 < m)
    (budget : C * 769 ^ (3 * m) ≤ 2 ^ (5 * m) * 256 ^ (3 * m)) (e_le : e ≤ 5 * m) (odd : Odd u) :
    3 ^ (3 * m) * 2 ^ (2 * m) *
      ((range (2 ^ (5 * m))).filter
        (fun t => prefixPass (HeightOnePrefixCount.g C) (5 * m) (a + 2 ^ e * u * t) = true)).card ≤
      2 ^ e * 5 ^ (5 * m) := by
  rw [periodic_affine_count _ e_le odd]
  have shell : ((Ico (2 ^ (5 * m)) (2 ^ (5 * m + 1))).filter
      (fun y => prefixPass (HeightOnePrefixCount.g C) (5 * m) y = true)).card ≤
        HeightOneBinomialMoment.T m :=
    HeightOnePrefixCount.prefix_card_le C_pos m_pos budget
  have fewer : ((Ico (2 ^ (5 * m)) (2 ^ (5 * m + 1))).filter
      (fun y => y % 2 ^ e = a % 2 ^ e ∧
        prefixPass (HeightOnePrefixCount.g C) (5 * m) y = true)).card ≤
      ((Ico (2 ^ (5 * m)) (2 ^ (5 * m + 1))).filter
        (fun y => prefixPass (HeightOnePrefixCount.g C) (5 * m) y = true)).card := by
    apply card_le_card
    intro y hy
    simp only [mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.2⟩
  calc 3 ^ (3 * m) * 2 ^ (2 * m) * (2 ^ e * _)
      = 2 ^ e * (3 ^ (3 * m) * 2 ^ (2 * m) * _) := by ring
    _ ≤ 2 ^ e * 5 ^ (5 * m) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (le_trans fewer shell))
          (HeightOneBinomialMoment.tail_bound m))

/-! ## Finite check

The residue class `7` modulo `8` consists of the starts whose first three steps are all odd, that
is, whose odd count at length 3 equals 3.  Pinning one prefix odd count is itself a gate, so the
published exact ballot count evaluates the residue class without walking the shell. -/

/-- The gate `h` with the additional requirement that the odd count at length `j` equals `c`. -/
def pinned (h : ℕ → ℕ → Bool) (j c : ℕ) : ℕ → ℕ → Bool :=
  fun i k => h i k && (i != j || k == c)

/-- Passing the pinned gate is passing the gate and having odd count `c` at length `j`. -/
theorem prefixPass_pinned (h : ℕ → ℕ → Bool) {j : ℕ} (j_pos : 0 < j) (c n y : ℕ) :
    prefixPass (pinned h j c) n y =
      (prefixPass h n y && (decide (n < j) || shortcutOddCount j y == c)) := by
  induction n with
  | zero =>
    have first : decide (0 < j) = true := decide_eq_true j_pos
    simp only [prefixPass, first, Bool.true_or, Bool.and_true]
  | succ n ih =>
    rw [prefixPass, prefixPass, ih]
    simp only [pinned]
    rcases Nat.lt_trichotomy (n + 1) j with lt | eq | gt
    · have h1 : decide (n < j) = true := decide_eq_true (by omega)
      have h2 : decide (n + 1 < j) = true := decide_eq_true lt
      have h3 : (n + 1 != j) = true := bne_iff_ne.mpr (by omega)
      rw [h1, h2, h3]
      generalize prefixPass h n y = p
      generalize h (n + 1) (shortcutOddCount (n + 1) y) = q
      cases p <;> cases q <;> rfl
    · subst eq
      have h1 : decide (n < n + 1) = true := decide_eq_true (by omega)
      have h2 : decide (n + 1 < n + 1) = false := decide_eq_false (by omega)
      have h3 : (n + 1 != n + 1) = false := by simp
      rw [h1, h2, h3]
      generalize prefixPass h n y = p
      generalize h (n + 1) (shortcutOddCount (n + 1) y) = q
      generalize (shortcutOddCount (n + 1) y == c) = r
      cases p <;> cases q <;> cases r <;> rfl
    · have h1 : decide (n < j) = false := decide_eq_false (by omega)
      have h2 : decide (n + 1 < j) = false := decide_eq_false (by omega)
      have h3 : (n + 1 != j) = true := bne_iff_ne.mpr (by omega)
      rw [h1, h2, h3]
      generalize prefixPass h n y = p
      generalize h (n + 1) (shortcutOddCount (n + 1) y) = q
      generalize (shortcutOddCount j y == c) = r
      cases p <;> cases q <;> cases r <;> rfl

/-- The first three steps are all odd exactly on the residue class `7` modulo `8`. -/
theorem oddCount_three (y : ℕ) : (shortcutOddCount 3 y == 3) = decide (y % 8 = 7) := by
  have period := odd_count_period 3 (y % 8) (y / 8)
  rw [show (2 : ℕ) ^ 3 = 8 by norm_num, Nat.mod_add_div] at period
  rw [period]
  have lt : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize y % 8 = r at lt ⊢
  interval_cases r <;> decide

/-- Of the 18,865 survivors of the shell at `C = 6` and length 16, exactly 5,320 are `7`
modulo `8`. -/
theorem control_shell :
    ((Ico (2 ^ 16) (2 ^ 17)).filter
      (fun y => y % 2 ^ 3 = 7 % 2 ^ 3 ∧
        prefixPass (HeightOnePrefixCount.g 6) 16 y = true)).card = 5320 := by
  have same : (Ico (2 ^ 16) (2 ^ 17)).filter
      (fun y => y % 2 ^ 3 = 7 % 2 ^ 3 ∧ prefixPass (HeightOnePrefixCount.g 6) 16 y = true) =
      (Ico (2 ^ 16) (2 ^ 17)).filter
        (fun y => prefixPass (pinned (HeightOnePrefixCount.g 6) 3 3) 16 y = true) := by
    apply filter_congr
    intro y _
    rw [prefixPass_pinned _ (by norm_num), oddCount_three]
    simp [and_comm]
  rw [same, dyadic_ballot_total, ← sum_ballotRow]
  decide +kernel

/-- Control: `n = 16`, `C = 6`, `e = 3`, `a = 7`, `u = 5`.  Exactly 42,560 of the 65,536
parameters give an endpoint `7 + 40 * t` that passes all sixteen prefix tests. -/
theorem control_count :
    ((range (2 ^ 16)).filter
      (fun t => prefixPass (HeightOnePrefixCount.g 6) 16 (7 + 2 ^ 3 * 5 * t) = true)).card =
        42560 := by
  rw [periodic_affine_count _ (by norm_num) (by decide), control_shell]
  norm_num

#print axioms periodic_affine_count
#print axioms weighted_affine_bound
#print axioms control_shell
#print axioms control_count

end CollatzConjecture.HeightOneAffineBallot
