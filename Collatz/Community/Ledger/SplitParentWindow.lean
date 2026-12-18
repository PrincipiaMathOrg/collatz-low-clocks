import Collatz.Community.Ledger.ComponentMinimumSplitParent

/-! # The window of the split parent, and one split parent per component (n-efd126d9f4)

Let `C` be saturated with least positive member `m > 1`.

* `split_parent_window`: there is a sparse parent `B` with `m ≤ 9B - 1`, `B < 196609 * m`, exactly
  one of `B`, `9B - 1` in `C`, and if `B < m` then it is the upper arm: `¬ C B` and `C (9B - 1)`.
* `component_split_parent`: for every `x > 0` that does not meet `1`, the component of `x`
  (`Meet x ·`) has a least positive member `m > 1` and its own sparse parent `B` in that window
  with exactly one of `B`, `9B - 1` in the component. In particular every nontrivial cycle and every
  divergent orbit has such a parent within the factor `196609` above its minimum.

Contrapositive readings of the landed reduction at a component minimum; no link is proved. -/

namespace CollatzConjecture.SplitParentWindow

open OriginalWalletGraph ComponentMinimumSplitParent

theorem split_parent_window {C : ℕ → Prop} (hC : ∀ x, C x ↔ C (shortcutStep x)) {m : ℕ}
    (hm : C m) (one : 1 < m) (least : ∀ y, 0 < y → C y → m ≤ y) :
    ∃ B, 0 < B ∧ TriplingMersenneSupport.S B ∧ m ≤ 9*B-1 ∧ B < 196609 * m ∧
      ¬ (C B ↔ C (9*B-1)) ∧ (B < m → ¬ C B ∧ C (9*B-1)) := by
  obtain ⟨B, pB, hB, lt, hq⟩ := split_parent hC hm one least
  have nB : B < m → ¬ C B := fun l c => absurd (least B pB c) (by omega)
  have lo : m ≤ 9*B-1 := by
    by_contra l
    have n1 : ¬ C B := nB (by omega)
    have n2 : ¬ C (9*B-1) := fun c => absurd (least (9*B-1) (by omega) c) (by omega)
    exact hq ⟨fun c => absurd c n1, fun c => absurd c n2⟩
  refine ⟨B, pB, hB, lo, lt, hq, fun l => ⟨nB l, ?_⟩⟩
  by_contra n2
  exact hq ⟨fun c => absurd c (nB l), fun c => absurd c n2⟩

theorem meet_step_iff (x n : ℕ) : Meet x n ↔ Meet x (shortcutStep n) :=
  ⟨fun m => meet_trans m (meet_step n), fun m => meet_trans m (meet_symm (meet_step n))⟩

/-- Every component that does not contain `1` has its own split sparse parent. -/
theorem component_split_parent {x : ℕ} (px : 0 < x) (h : ¬ Meet x 1) :
    ∃ m B, Meet x m ∧ 1 < m ∧ (∀ y, 0 < y → Meet x y → m ≤ y) ∧
      0 < B ∧ TriplingMersenneSupport.S B ∧ m ≤ 9*B-1 ∧ B < 196609 * m ∧
      ¬ (Meet x B ↔ Meet x (9*B-1)) := by
  classical
  have ex : ∃ y, 0 < y ∧ Meet x y := ⟨x, px, meet_refl x⟩
  have spec := Nat.find_spec ex
  have least : ∀ y, 0 < y → Meet x y → Nat.find ex ≤ y :=
    fun y py hy => Nat.find_min' ex ⟨py, hy⟩
  have one : 1 < Nat.find ex := by
    have ne : Nat.find ex ≠ 1 := fun e => h (e ▸ spec.2)
    have := spec.1
    omega
  obtain ⟨B, pB, hB, lo, lt, hq, _⟩ :=
    split_parent_window (C := fun n => Meet x n) (meet_step_iff x) spec.2 one least
  exact ⟨Nat.find ex, B, spec.2, one, least, pB, hB, lo, lt, hq⟩

#print axioms split_parent_window
#print axioms component_split_parent

end CollatzConjecture.SplitParentWindow
