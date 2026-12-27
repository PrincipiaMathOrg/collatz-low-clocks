import Mathlib

/-!
Block-choice quantifier obstruction, abstract finite core.

Given finitely many blocks with nonnegative weights summing to `1` and
block costs `C b`, the full cost `C_full = ∑ b, w b * C b` always has a
good block: some `b` with `C b ≤ C_full`, hence `min_b C b ≤ C_full`
(Markov/averaging good-block existence).

But this is subsequence-only information. Two finite obstructions:
(A) if all cost sits in block `0` with weight `f`, then
`C 0 = C_full / f`, which blows up as `f → 0`; (D/E) the good block
need not be early: costs `1` on the first `n` blocks and `0` on the
last have average `< 1` while every early block has cost `1 > average`.
So min-over-blocks existence does not imply a good early block, and
density/a.e. block choice cannot be used as a for-all statement.

Honest scope: abstract finite averaging/obstruction core only. Shell
windows, `s(0) = 15 - 8 log2 3`, poly-cost spike asymptotics, sup-G
scaling, and the Row314 callback instantiation are explicit open
links, not proved here.
-/

namespace CollatzConjecture.BlockChoiceObstruction

open Finset

variable {β : Type*} [Zero β] [DecidableEq β] (s : Finset β) (w C : β → ℝ)

/-- Full (weighted) cost. -/
def fullCost : ℝ := ∑ b ∈ s, w b * C b

/-- Good-block existence: some block costs at most the full cost. -/
theorem exists_block_le_full (hs : s.Nonempty)
    (hw : ∀ b ∈ s, 0 ≤ w b) (hsum : ∑ b ∈ s, w b = 1) :
    ∃ b ∈ s, C b ≤ fullCost s w C := by
  by_contra h
  push Not at h
  obtain ⟨b0, hb0, hwpos⟩ : ∃ b ∈ s, 0 < w b := by
    by_contra hcon
    push Not at hcon
    have : ∑ b ∈ s, w b = 0 := by
      apply sum_eq_zero
      intro b hb
      exact le_antisymm (hcon b hb) (hw b hb)
    rw [hsum] at this
    exact one_ne_zero this
  have hlt : ∑ b ∈ s, w b * fullCost s w C < ∑ b ∈ s, w b * C b := by
    apply sum_lt_sum
    · intro b hb
      exact mul_le_mul_of_nonneg_left (le_of_lt (h b hb)) (hw b hb)
    · exact ⟨b0, hb0, mul_lt_mul_of_pos_left (h b0 hb0) hwpos⟩
  rw [← sum_mul, hsum, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- `min_b C b ≤ C_full`. -/
theorem min_le_full (hs : s.Nonempty)
    (hw : ∀ b ∈ s, 0 ≤ w b) (hsum : ∑ b ∈ s, w b = 1) :
    (s.image C).min' (hs.image C) ≤ fullCost s w C := by
  obtain ⟨b, hb, hCb⟩ := exists_block_le_full s w C hs hw hsum
  exact le_trans (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)) hCb

/-- Countermodel A: all cost in block `0` of weight `f` forces
`C 0 = C_full / f`. -/
theorem countermodelA {f : ℝ} (hf : f ≠ 0) (h0 : (0 : β) ∈ s)
    (hw0 : w 0 = f) (hC : ∀ b ∈ s, b ≠ 0 → C b = 0) :
    C 0 = fullCost s w C / f := by
  have hfull : fullCost s w C = f * C 0 := by
    rw [fullCost, sum_eq_single 0]
    · rw [hw0]
    · intro b hb hb0
      rw [hC b hb hb0, mul_zero]
    · intro hcon
      exact absurd h0 hcon
  rw [hfull]
  field_simp

/-- Obstruction D/E, finite form: uniform weights on blocks
`0, ..., n`, cost `1` on every early block and `0` on the last. The
full cost is `n / (n + 1) < 1`, yet no early block is good. -/
theorem good_block_not_early (n : ℕ) (hn : 0 < n) :
    fullCost (Finset.range (n + 1)) (fun _ => 1 / (n + 1 : ℝ))
        (fun i => if i < n then 1 else 0) = n / (n + 1 : ℝ) ∧
    ∀ i < n, ¬ (1 : ℝ) ≤
      fullCost (Finset.range (n + 1)) (fun _ => 1 / (n + 1 : ℝ))
        (fun i => if i < n then 1 else 0) := by
  have hcount : ∑ i ∈ Finset.range (n + 1),
      (if i < n then (1 : ℝ) else 0) = n := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range n, (if i < n then (1 : ℝ) else 0)
        = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (Finset.mem_range.mp hi)]
    rw [h1, if_neg (lt_irrefl n), add_zero, Finset.sum_const,
      Finset.card_range, nsmul_one]
  have hfull : fullCost (Finset.range (n + 1)) (fun _ => 1 / (n + 1 : ℝ))
        (fun i => if i < n then 1 else 0) = n / (n + 1 : ℝ) := by
    rw [fullCost, ← Finset.mul_sum, hcount]
    ring
  refine ⟨hfull, fun i _ hle => ?_⟩
  rw [hfull] at hle
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hlt : (n : ℝ) / (n + 1) < 1 := by
    rw [div_lt_one hn1]
    simp
  linarith [hle, hlt]

end CollatzConjecture.BlockChoiceObstruction
