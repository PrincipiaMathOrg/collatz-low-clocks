import Collatz.Community.Ledger.OriginalPaidRayResidual

/-! # Exact independent meetings in the first 1,024 indices of each physical row -/

namespace CollatzConjecture.ThreePhysicalInitialWindow

open Function OriginalPaidRayResidual

open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 100000
set_option maxHeartbeats 0

inductive Row
  | row224 | row303 | row314

def parent : Row → ℕ → ℕ
  | .row224, k => 244 + 288*k
  | .row303, k => 91 + 144*k
  | .row314, k => 82 + 288*k

def own : Row → ℕ → ℕ
  | .row224, k => 56 + 72*k
  | .row303, k => 272 + 432*k
  | .row314, k => 46 + 162*k

/-- Every funded height in the original criterion is at least this large. -/
def firstFunded : Row → ℕ
  | .row224 => 20
  | .row303 => 37
  | .row314 => 38

private theorem one_step : shortcutStep 1 = 2 := by decide
private theorem two_step : shortcutStep 2 = 1 := by decide

private theorem cycle_iter (t x : ℕ) (hx : x = 1 ∨ x = 2) :
    shortcutStep^[t] x = if t % 2 = 0 then x else 3-x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rcases hx with rfl | rfl
    · rw [iterate_succ_apply, one_step, ih 2 (Or.inr rfl)]
      split_ifs <;> omega
    · rw [iterate_succ_apply, two_step, ih 1 (Or.inl rfl)]
      split_ifs <;> omega

/-- Evaluate a fixed-time shortcut iterate, using the known two-cycle as soon
as it is entered. -/
private def finish : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => if x = 1 ∨ x = 2 then
      if (t+1) % 2 = 0 then x else 3-x
    else finish t (shortcutStep x)

private theorem finish_eq (t x : ℕ) : finish t x = shortcutStep^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [finish]
    split
    · exact (cycle_iter (t+1) x ‹_›).symm
    · rw [iterate_succ_apply]
      exact ih _

private def ends (row : Row) (k : ℕ) : ℕ × ℕ :=
  let B := parent row k
  (finish 250 B, finish 250 (9*B-1))

private def parentCheck (row : Row) (k : ℕ) : Bool :=
  let p := ends row k
  decide ((p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 1 ∨ p.2 = 2)) &&
    (own row k % 2 ^ firstFunded row != 0)

private def allChecked (row : Row) : Bool :=
  (List.range 1024).all (parentCheck row)

private theorem all_checked (row : Row) : allChecked row = true := by
  cases row <;> decide +kernel

private theorem checked {row : Row} {k : ℕ} (hk : k < 1024) :
    let B := parent row k
    let x := shortcutStep^[250] B
    let y := shortcutStep^[250] (9*B-1)
    (x = 1 ∨ x = 2) ∧ (y = 1 ∨ y = 2) ∧ own row k % 2 ^ firstFunded row ≠ 0 := by
  have pass := List.all_eq_true.mp (all_checked row) k (List.mem_range.mpr hk)
  simp only [parentCheck, ends, finish_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at pass
  exact ⟨pass.1.1, pass.1.2, pass.2⟩

/-- Every original own height in the window is below the first funded height. -/
theorem unfunded {row : Row} {k j n : ℕ} (hk : k < 1024)
    (fac : own row k = 2 ^ j * n) : j < firstFunded row := by
  by_contra! large
  have div : 2 ^ firstFunded row ∣ own row k := by
    rw [fac]
    exact (pow_dvd_pow 2 large).trans (dvd_mul_right _ _)
  exact (checked hk).2.2 (Nat.dvd_iff_mod_eq_zero.mp div)

/-- The two arms reach a common point with independent clocks at most 251. -/
theorem independent_meeting {row : Row} {k : ℕ} (hk : k < 1024) :
    let B := parent row k
    ∃ i j : ℕ, i ≤ 251 ∧ j ≤ 251 ∧ shortcutStep^[i] B = shortcutStep^[j] (9*B-1) := by
  dsimp only
  let B := parent row k
  obtain ⟨left, right, _⟩ := checked (row := row) hk
  by_cases same : shortcutStep^[250] B = shortcutStep^[250] (9*B-1)
  · exact ⟨250, 250, by decide, by decide, same⟩
  refine ⟨250, 251, by decide, by decide, ?_⟩
  rw [iterate_succ_apply' shortcutStep 250 (9 * parent row k - 1)]
  rcases left with left | left <;> rcases right with right | right
  · exact (same (left.trans right.symm)).elim
  · rw [left, right, two_step]
  · rw [left, right, one_step]
  · exact (same (left.trans right.symm)).elim

private def opposite (row : Row) (k : ℕ) : Bool :=
  let p := ends row k
  p.1 != p.2

private theorem opposite_iff_not_merged {row : Row} {k : ℕ} (hk : k < 1024) :
    opposite row k = true ↔ ¬ Merged (parent row k) := by
  simp only [opposite, ends, finish_eq, bne_iff_ne]
  constructor
  · intro ne
    obtain ⟨left, right, _⟩ := checked (row := row) hk
    rcases left with left | left <;> rcases right with right | right
    · exact (ne (left.trans right.symm)).elim
    · exact not_merged_of_phases (s := 250) (Or.inl ⟨left, right⟩)
    · exact not_merged_of_phases (s := 250) (Or.inr ⟨left, right⟩)
    · exact (ne (left.trans right.symm)).elim
  · intro h eq
    exact h ⟨250, eq⟩

open Classical in
/-- The exact number of parents removed from the original equal-clock residual
in the first 1,024 indices of each row. Every parent in the window is unfunded. -/
theorem counts :
    ((Finset.range 1024).filter (fun k => ¬ Merged (parent .row224 k))).card = 494 ∧
    ((Finset.range 1024).filter (fun k => ¬ Merged (parent .row303 k))).card = 393 ∧
    ((Finset.range 1024).filter (fun k => ¬ Merged (parent .row314 k))).card = 432 := by
  have replace (row : Row) :
      (Finset.range 1024).filter (fun k => ¬ Merged (parent row k)) =
      (Finset.range 1024).filter (fun k => opposite row k = true) := by
    apply Finset.filter_congr
    intro k hk
    exact (opposite_iff_not_merged (Finset.mem_range.mp hk)).symm
  rw [replace, replace, replace]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms unfunded
#print axioms independent_meeting
#print axioms counts

end CollatzConjecture.ThreePhysicalInitialWindow
