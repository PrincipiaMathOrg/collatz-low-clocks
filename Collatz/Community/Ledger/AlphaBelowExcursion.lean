import Mathlib

/-!
Alpha-below criterion and the `O D^10` excursion (cap-refutation core).

Abstract word formalization in the `e = x + 1` coordinate, where
`O : e ↦ 2e/3` and `D : e ↦ 2e - 1`.  No feasibility, census, CRT, or BFS
statement is asserted: the deficit identity below holds for every real
starting value, and feasibility of any concrete word remains an explicit
external hypothesis.  Source: think-b3ba8962bdc5 / n-dee9400b24.

Correction to the delegate statement: the excursion exceeds `400 * e0`
only for `e0 > 3069/848`; in particular `e0 ≥ 6` suffices, while `e0 = 3`
gives `1025`, which is not `> 1200`.  For the intended start `e0 = 9B`
with `B ≥ 1` the bound holds.
-/

namespace AlphaBelowExcursion

/-- One step in the `e = x + 1` coordinate: `O` is the odd step
`e ↦ 2e/3`, `D` is the doubling step `e ↦ 2e - 1`. -/
inductive Step where
  | O : Step
  | D : Step
deriving DecidableEq

open Step

/-- Apply a word of steps, head first. -/
noncomputable def eval : List Step → ℝ → ℝ
  | [], e => e
  | O :: w, e => eval w (2 * e / 3)
  | D :: w, e => eval w (2 * e - 1)

/-- The word multiplier `alpha(W) = 2^|W| / 3^(#O)`, defined recursively. -/
noncomputable def alpha : List Step → ℝ
  | [] => 1
  | O :: w => 2 / 3 * alpha w
  | D :: w => 2 * alpha w

theorem alpha_pos : ∀ w : List Step, 0 < alpha w
  | [] => by simp [alpha]
  | O :: w => by
      have h := alpha_pos w
      simp only [alpha]
      positivity
  | D :: w => by
      have h := alpha_pos w
      simp only [alpha]
      positivity

/-- Closed form of the multiplier. -/
theorem alpha_eq (w : List Step) :
    alpha w = 2 ^ w.length / 3 ^ (w.count O) := by
  induction w with
  | nil => simp [alpha]
  | cons s w ih =>
      cases s with
      | O =>
          have hcount : (O :: w).count O = w.count O + 1 := by
            simp [List.count_cons_self]
          simp only [alpha, List.length_cons, hcount]
          rw [ih]
          field_simp
          ring
      | D =>
          have hcount : (D :: w).count O = w.count O := by
            simp [List.count_cons_of_ne]
          simp only [alpha, List.length_cons, hcount]
          rw [ih]
          field_simp
          ring

/-- Deficit identity: every word acts as `e ↦ alpha(W) * e - d` for some
nonnegative deficit `d` (depending on the word, not on `e`).  No
feasibility hypothesis is needed for the identity itself. -/
theorem exists_deficit (w : List Step) (e : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ eval w e = alpha w * e - d := by
  induction w generalizing e with
  | nil => exact ⟨0, le_refl 0, by simp [eval, alpha]⟩
  | cons s w ih =>
      cases s with
      | O =>
          obtain ⟨d, hd, h⟩ := ih (2 * e / 3)
          refine ⟨d, hd, ?_⟩
          simp only [eval, alpha]
          rw [h]
          ring
      | D =>
          obtain ⟨d, hd, h⟩ := ih (2 * e - 1)
          refine ⟨alpha w + d, add_nonneg (le_of_lt (alpha_pos w)) hd, ?_⟩
          simp only [eval, alpha]
          rw [h]
          ring

/-- Below criterion: a word with `alpha(W) < 4/9` started at `e0 = 9B`
(`B > 0`) ends strictly below `4B`. -/
theorem below_of_alpha_lt (w : List Step) (B : ℝ) (hB : 0 < B)
    (halpha : alpha w < 4 / 9) :
    eval w (9 * B) < 4 * B := by
  obtain ⟨d, hd, h⟩ := exists_deficit w (9 * B)
  rw [h]
  have hlt : alpha w * (9 * B) < 4 * B := by
    have := mul_lt_mul_of_pos_right halpha (by positivity : (0:ℝ) < 9 * B)
    linarith
  linarith

/-- Iterating the doubling step `n` times. -/
theorem eval_replicate_D (n : ℕ) (e : ℝ) :
    eval (List.replicate n D) e = 2 ^ n * e - (2 ^ n - 1) := by
  induction n generalizing e with
  | zero => simp [eval]
  | succ n ih =>
      have hrep : List.replicate (n + 1) D = D :: List.replicate n D := by
        rw [List.replicate_succ]
      rw [hrep]
      simp only [eval]
      rw [ih]
      have hpow : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      rw [hpow]
      ring

/-- Excursion identity for the prefix `O D^10`. -/
theorem excursion_eq (e0 : ℝ) :
    eval (O :: List.replicate 10 D) e0 = 2048 / 3 * e0 - 1023 := by
  simp only [eval]
  rw [eval_replicate_D]
  norm_num
  ring

/-- The excursion exceeds `400 * e0` once `e0 ≥ 6` (the exact threshold is
`e0 > 3069/848`; `e0 = 3` does not suffice). -/
theorem excursion_gt_400 (e0 : ℝ) (he0 : 6 ≤ e0) :
    400 * e0 < eval (O :: List.replicate 10 D) e0 := by
  rw [excursion_eq]
  linarith

/-- Sharpness at the delegate's stated bound: `e0 = 3` gives excursion
`1025`, not more than `400 * 3 = 1200`. -/
theorem excursion_at_three :
    eval (O :: List.replicate 10 D) 3 = 1025
      ∧ ¬ (400 * (3:ℝ) < eval (O :: List.replicate 10 D) 3) := by
  rw [excursion_eq]
  norm_num

/-- The exhibit word `W = O D^10 (OOD)^56 OO` from n-dee9400b24. -/
def W : List Step :=
  O :: List.replicate 10 D
    ++ (List.replicate 56 [O, O, D]).flatten ++ [O, O]

set_option maxRecDepth 10000 in
theorem W_length : W.length = 181 := by
  decide

set_option maxRecDepth 10000 in
theorem W_count_O : W.count O = 115 := by
  decide

/-- Exact rational check: `alpha(W) = 2^181 / 3^115 < 4/9`. -/
theorem alpha_W_lt : alpha W < 4 / 9 := by
  rw [alpha_eq, W_length, W_count_O]
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3 ^ 115)]
  norm_num

-- Corollary: exhibit word at e0 = 9B, B > 0, ends below 4B
-- (feasibility external). maxRecDepth needed to unfold W here.
set_option maxRecDepth 10000 in
theorem W_below (B : ℝ) (hB : 0 < B) :
    eval W (9 * B) < 4 * B :=
  below_of_alpha_lt W B hB alpha_W_lt


end AlphaBelowExcursion
