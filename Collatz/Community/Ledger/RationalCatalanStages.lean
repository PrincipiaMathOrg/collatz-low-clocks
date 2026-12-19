import Collatz.Community.Ledger.RationalCatalan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Stages (2)-(3) core of Principia part `lean-cc4683a5f0f8`,
jackrichardson's `n-88b3126571`, building on stage (1)
(`RationalCatalan.card_good`).

Stage (2) formalized here: with `q = r + a`, `t = a * u`,
`o = r * t + 1`, `e = a * t`, `N = o + e = q * t + 1`, the pair
`(o, e)` is coprime, the good-suffix count is `choose N e / N`, and
every proper prefix (and the full word) of a good suffix has ratio
`3 ^ o_j / 2 ^ j > 1`, i.e. `2 ^ j < 3 ^ o_j`, provided
`2 ^ q < 3 ^ r` (the exact form of `log 2 / log 3 < r / q`).
Concatenation with a passing prefix (all prefix ratios `≥ 1`) keeps
all prefix ratios `≥ 1`.  The CRT realization of distinct elements
of `E` in a passing progression is NOT included.

Stage (3) formalized here: the affine formula for the shortcut map
`T`, `2 ^ j * T^[j] n = 3 ^ o_j * n + c` with
`c ≤ j * 2 ^ j * 3 ^ o_j`, and the exact dyadic contrapositive
inequality: if `T^[H'] n ≥ n` then
`2 ^ H' * n ≤ 3 ^ o' * n + H' * 2 ^ H' * 3 ^ o'`.
The asymptotic choice `H' = H - ceil (3 log2 H)`, `o' > (p - δ) H'`
for large `H`, and the entropy sum are NOT included.
-/

namespace RationalCatalanStages

open Finset RationalCatalan

/-- Odd-letter count in the first `j` positions of a word. -/
def oddCountWord {N : ℕ} (f : ZMod N → Bool) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun i : ℕ => f (i : ZMod N) = true).card

lemma oddCountWord_le {N : ℕ} (f : ZMod N → Bool) (j : ℕ) :
    oddCountWord f j ≤ j := by
  unfold oddCountWord
  exact le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_range j))

lemma score_eq' {o e : ℕ} (f : ZMod (o + e) → Bool) (j : ℕ) :
    score o e f j =
      e * oddCountWord f j - o * (j - oddCountWord f j : ℕ) := by
  have hstep : ∀ i : ℕ, step o e (f (i : ZMod (o + e))) =
      ((o + e : ℕ) : ℤ) * (if f (i : ZMod (o + e)) = true then 1 else 0) - o := by
    intro i
    cases hb : f (i : ZMod (o + e)) <;> simp [step, hb] <;> ring
  have h1 : score o e f j =
      ∑ i ∈ Finset.range j,
        (((o + e : ℕ) : ℤ) * (if f (i : ZMod (o + e)) = true then 1 else 0) - o) :=
    Finset.sum_congr rfl fun i _ => hstep i
  have hfactor : (∑ i ∈ Finset.range j,
        ((o + e : ℕ) : ℤ) * (if f (i : ZMod (o + e)) = true then 1 else 0)) =
      ((o + e : ℕ) : ℤ) * ∑ i ∈ Finset.range j,
        (if f (i : ZMod (o + e)) = true then (1 : ℤ) else 0) :=
    (Finset.mul_sum (Finset.range j)
      (fun i => if f (i : ZMod (o + e)) = true then (1 : ℤ) else 0)
      (((o + e : ℕ) : ℤ))).symm
  rw [h1, Finset.sum_sub_distrib, hfactor]
  have hsum : (∑ i ∈ Finset.range j,
      (if f (i : ZMod (o + e)) = true then (1 : ℤ) else 0)) =
      oddCountWord f j := by
    unfold oddCountWord
    rw [Finset.sum_boole]
  rw [hsum]
  have hle := oddCountWord_le f j
  have hconst : (∑ _i ∈ Finset.range j, (o : ℤ)) = j * o := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hconst]
  have hcast : ((j - oddCountWord f j : ℕ) : ℤ) =
      (j : ℤ) - (oddCountWord f j : ℤ) := by
    rw [Nat.cast_sub hle]
  rw [hcast]
  push_cast
  ring

/-- Exact ratio comparison: `2 ^ q < 3 ^ r` and `r * j < q * o_j`
imply `2 ^ j < 3 ^ o_j`. -/
lemma pow_lt_of_cross {q r j oj : ℕ} (hq : 0 < q) (hj : 0 < j)
    (h2 : 2 ^ q < 3 ^ r) (hcross : r * j < q * oj) : 2 ^ j < 3 ^ oj := by
  by_contra h
  push_neg at h
  have h1 : (3 ^ oj) ^ q ≤ (2 ^ j) ^ q :=
    Nat.pow_le_pow_left h q
  have h2' : (2 ^ q) ^ j < (3 ^ r) ^ j :=
    Nat.pow_lt_pow_left h2 (by omega)
  have h3 : 3 ^ (r * j) < 3 ^ (q * oj) :=
    Nat.pow_lt_pow_right (by norm_num) hcross
  have h3' : (3 ^ r) ^ j < (3 ^ oj) ^ q := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm oj q]
    exact h3
  have e1 : (2 ^ q) ^ j = (2 ^ j) ^ q := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm q j]
  omega

section Stage2

variable {r a u : ℕ}

/-- Stage (2) parameters are coprime: `o = r * (a * u) + 1`,
`e = a * (a * u)`. -/
theorem coprime_params : Nat.Coprime (r * (a * u) + 1) (a * (a * u)) := by
  have h1 : Nat.Coprime (r * (a * u) + 1) a := by
    have : r * (a * u) + 1 = a * (r * u) + 1 := by ring
    rw [this]
    exact (Nat.coprime_mul_left_add_left 1 a (r * u)).2 (Nat.coprime_one_left a)
  have h2 : Nat.Coprime (r * (a * u) + 1) u := by
    have : r * (a * u) + 1 = u * (r * a) + 1 := by ring
    rw [this]
    exact (Nat.coprime_mul_left_add_left 1 u (r * a)).2 (Nat.coprime_one_left u)
  have h3 : Nat.Coprime (r * (a * u) + 1) (a * u) :=
    (Nat.coprime_mul_iff_right).2 ⟨h1, h2⟩
  exact (Nat.coprime_mul_iff_right).2 ⟨h1, h3⟩

/-- Stage (2) good-suffix count: `choose N e / N` with
`N = (r + a) * (a * u) + 1`, `e = a * (a * u)`. -/
theorem card_good_params [NeZero (r * (a * u) + 1 + a * (a * u))] :
    (Finset.univ.filter fun f =>
      Word (r * (a * u) + 1) (a * (a * u)) f ∧
      Good (r * (a * u) + 1) (a * (a * u)) f).card =
      Nat.choose (r * (a * u) + 1 + a * (a * u)) (a * (a * u)) /
        (r * (a * u) + 1 + a * (a * u)) :=
  card_good coprime_params

/-- Every proper prefix of a good suffix word has ratio `> 1`:
`2 ^ j < 3 ^ o_j`, given `2 ^ (r + a) < 3 ^ r` (i.e. `p < r / q`
for `q = r + a`), `0 < a`, `0 < u`. -/
theorem good_prefix_ratio (ha : 0 < a) (hu : 0 < u)
    (h2 : 2 ^ (r + a) < 3 ^ r)
    {f : ZMod (r * (a * u) + 1 + a * (a * u)) → Bool}
    (hf : Good (r * (a * u) + 1) (a * (a * u)) f)
    {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < r * (a * u) + 1 + a * (a * u)) :
    2 ^ j < 3 ^ oddCountWord f j := by
  have hscore := hf j (Finset.mem_range.2 hj) hj1
  rw [score_eq'] at hscore
  have hle : oddCountWord f j ≤ j := oddCountWord_le f j
  have hkey : (r * (a * u) + 1) * j <
      ((r + a) * (a * u) + 1) * oddCountWord f j := by
    have hcast : ((j - oddCountWord f j : ℕ) : ℤ) =
        (j : ℤ) - (oddCountWord f j : ℤ) := by
      rw [Nat.cast_sub hle]
    rw [hcast] at hscore
    have h3 : (((r * (a * u) + 1) * j : ℕ) : ℤ) <
        ((((r + a) * (a * u) + 1) * oddCountWord f j : ℕ) : ℤ) := by
      push_cast
      push_cast at hscore
      nlinarith [hscore]
    exact_mod_cast h3
  have hcross : r * j < (r + a) * oddCountWord f j := by
    by_contra hcon
    push_neg at hcon
    have hmul : (a * u) * ((r + a) * oddCountWord f j) ≤
        (a * u) * (r * j) :=
      Nat.mul_le_mul_left _ hcon
    nlinarith [hkey, hmul, hle]
  exact @pow_lt_of_cross (r + a) r j (oddCountWord f j)
    (by omega) (by omega) h2 hcross

/-- Full suffix ratio `> 1`: `2 ^ N < 3 ^ o`. -/
theorem full_ratio (ha : 0 < a) (hu : 0 < u)
    (h2 : 2 ^ (r + a) < 3 ^ r) :
    2 ^ (r * (a * u) + 1 + a * (a * u)) < 3 ^ (r * (a * u) + 1) := by
  apply pow_lt_of_cross (by omega) (by positivity) h2
  -- r * N < (r + a) * o
  have hN : r * (a * u) + 1 + a * (a * u) = (r + a) * (a * u) + 1 := by ring
  rw [hN]
  nlinarith [ha, hu, Nat.mul_pos ha hu]

/-- Concatenation: a passing prefix (ratio `≥ 1`) followed by a
good-suffix prefix (ratio `> 1`) has ratio `≥ 1`. -/
theorem concat_ratio {A j oA oj : ℕ}
    (hA : 2 ^ A ≤ 3 ^ oA) (hj : 2 ^ j < 3 ^ oj) :
    2 ^ (A + j) ≤ 3 ^ (oA + oj) := by
  rw [pow_add, pow_add]
  exact le_trans (Nat.mul_le_mul hA hj.le) (le_refl _)

/-- The `(OOE)` block prefix ratios `3/2, 9/4, 9/8` are all `≥ 1`
(exact form), and `(9/8)^m ≥ 1` as `8 ^ m ≤ 9 ^ m`. -/
theorem ooe_block (m : ℕ) :
    2 ^ 1 ≤ 3 ^ 1 ∧ 2 ^ 2 ≤ 3 ^ 2 ∧ 2 ^ 3 ≤ 3 ^ 2 ∧ 8 ^ m ≤ 9 ^ m := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  exact Nat.pow_le_pow_left (by norm_num) m

end Stage2

section Stage3

/-- Shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Odd-step count among the first `j` iterates. -/
def oddSteps (n j : ℕ) : ℕ :=
  ((Finset.range j).filter fun i => ¬ Even (T^[i] n)).card

lemma oddSteps_succ (n j : ℕ) :
    oddSteps n (j + 1) = oddSteps n j + (if Even (T^[j] n) then 0 else 1) := by
  unfold oddSteps
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : Even (T^[j] n) <;> simp [h]

/-- Affine formula with the exact `c` bound of `n-88b3126571` §2:
`2 ^ j * T^[j] n = 3 ^ o_j * n + c`, `c ≤ j * 2 ^ j * 3 ^ o_j`. -/
theorem affine_bound (n j : ℕ) :
    ∃ c : ℕ, 2 ^ j * T^[j] n = 3 ^ oddSteps n j * n + c ∧
      c ≤ j * 2 ^ j * 3 ^ oddSteps n j := by
  induction j with
  | zero => exact ⟨0, by simp [oddSteps], by simp [oddSteps]⟩
  | succ j ih =>
    obtain ⟨c, hc, hcbound⟩ := ih
    by_cases h : Even (T^[j] n)
    · refine ⟨c, ?_, ?_⟩
      · have hT : T^[j + 1] n = T^[j] n / 2 := by
          rw [Function.iterate_succ_apply']
          simp [T, h]
        rw [oddSteps_succ, if_pos h, Nat.add_zero, hT, pow_succ]
        obtain ⟨k, hk⟩ := h
        have : T^[j] n = 2 * k := by omega
        rw [this] at hc ⊢
        simp [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        linear_combination hc
      · rw [oddSteps_succ, if_pos h, Nat.add_zero]
        calc c ≤ j * 2 ^ j * 3 ^ oddSteps n j := hcbound
          _ ≤ (j + 1) * 2 ^ (j + 1) * 3 ^ oddSteps n j := by
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul (by omega)
              rw [pow_succ]
              nlinarith [pow_pos (by norm_num : (0:ℕ) < 2) j]
    · refine ⟨3 * c + 2 ^ j, ?_, ?_⟩
      · have hodd : Odd (T^[j] n) := Nat.not_even_iff_odd.1 h
        have hT : T^[j + 1] n = (3 * T^[j] n + 1) / 2 := by
          rw [Function.iterate_succ_apply']
          simp [T, h]
        rw [oddSteps_succ, if_neg h, hT, pow_succ, pow_succ]
        obtain ⟨k, hk⟩ := hodd
        have hdiv : (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 := by omega
        rw [hk] at hc ⊢
        rw [hdiv]
        nlinarith [hc]
      · rw [oddSteps_succ, if_neg h]
        have hpow : (0:ℕ) < 2 ^ j := pow_pos (by norm_num) j
        have hpow3 : (0:ℕ) < 3 ^ oddSteps n j :=
          pow_pos (by norm_num) _
        calc 3 * c + 2 ^ j
            ≤ 3 * (j * 2 ^ j * 3 ^ oddSteps n j) + 2 ^ j := by
              exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hcbound) _
          _ ≤ (j + 1) * 2 ^ (j + 1) * 3 ^ (oddSteps n j + 1) := by
              rw [pow_succ, pow_succ]
              nlinarith [hpow, hpow3, hcbound]

/-- Exact dyadic contrapositive: survival `T^[H'] n ≥ n` forces
`2 ^ H' * n ≤ 3 ^ o' * n + H' * 2 ^ H' * 3 ^ o'`. -/
theorem dyadic_ineq {n H' : ℕ} (hsurv : n ≤ T^[H'] n) :
    2 ^ H' * n ≤ 3 ^ oddSteps n H' * n +
      H' * 2 ^ H' * 3 ^ oddSteps n H' := by
  obtain ⟨c, hc, hcbound⟩ := affine_bound n H'
  calc 2 ^ H' * n ≤ 2 ^ H' * T^[H'] n :=
        Nat.mul_le_mul_left _ hsurv
    _ = 3 ^ oddSteps n H' * n + c := hc
    _ ≤ 3 ^ oddSteps n H' * n + H' * 2 ^ H' * 3 ^ oddSteps n H' :=
        Nat.add_le_add_left hcbound _

/-- Sufficient exact condition ruling out survival: if
`2 * 3 ^ o' ≤ 2 ^ H'` and `H' * 3 ^ o' < 2 ^ (H - 2)`-scale error
is beaten, concretely if `3 ^ o' * n + H' * 2 ^ H' * 3 ^ o' <
2 ^ H' * n`, then `T^[H'] n < n`.  This is the exact form behind
`o' > (p - δ) H'` for large `H`; the asymptotic parameter choice
is not formalized here. -/
theorem not_survive_of_lt {n H' : ℕ}
    (h : 3 ^ oddSteps n H' * n + H' * 2 ^ H' * 3 ^ oddSteps n H' <
      2 ^ H' * n) :
    T^[H'] n < n := by
  by_contra hcon
  push_neg at hcon
  exact absurd (dyadic_ineq hcon) (not_le_of_gt h)

end Stage3

end RationalCatalanStages
