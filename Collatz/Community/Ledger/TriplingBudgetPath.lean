import Collatz.Community.Ledger.TriplingRankWall

namespace CollatzConjecture.TriplingBudgetPath

open Row314CommonRank (Below)
open TriplingRankWall (Uniform meets_label)
open LinkReachWall (Meets meets_refl meets_symm meets_trans)

abbrev Cheap (W : ℕ → ℕ) (b c : ℕ) := 0<c ∧ c%9=1 ∧ W c<W b

/-- A finite walk starts with an orbit meeting, and crosses any number of eligible
helper comparisons in either direction. Every comparison uses the same budget. -/
inductive Path (W : ℕ → ℕ) (b x : ℕ) : ℕ → Prop
  | orbit {y} (meet : Meets x y) : Path W b x y
  | forward {c y} (previous : Path W b x c) (eligible : Cheap W b c)
      (tail : Meets (9*c-1) y) : Path W b x y
  | backward {c y} (previous : Path W b x (9*c-1)) (eligible : Cheap W b c)
      (tail : Meets c y) : Path W b x y

theorem Path.label {W b x y} {P : ℕ → Prop} (path : Path W b x y)
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : Below W P b) : P x ↔ P y := by
  induction path with
  | orbit meet => exact meets_label inv meet
  | forward _ eligible tail ih =>
    exact ih.trans ((below _ eligible.1 eligible.2.1 eligible.2.2).trans (meets_label inv tail))
  | backward _ eligible tail ih =>
    exact ih.trans ((below _ eligible.1 eligible.2.1 eligible.2.2).symm.trans (meets_label inv tail))

theorem Path.then_meet {W b x y z} (path : Path W b x y) (last : Meets y z) : Path W b x z := by
  cases path with
  | orbit meet => exact .orbit (meets_trans meet last)
  | forward old eligible tail => exact .forward old eligible (meets_trans tail last)
  | backward old eligible tail => exact .backward old eligible (meets_trans tail last)

theorem invariant (W : ℕ → ℕ) (b x n : ℕ) : Path W b x n ↔ Path W b x (shortcutStep n) :=
  ⟨fun h => h.then_meet ⟨1,0,rfl⟩,fun h => h.then_meet ⟨0,1,rfl⟩⟩

theorem below (W : ℕ → ℕ) (b x : ℕ) : Below W (Path W b x) b :=
  fun _ pos row lt => ⟨fun p => .forward p ⟨pos,row,lt⟩ (meets_refl _),
    fun p => .backward p ⟨pos,row,lt⟩ (meets_refl _)⟩

theorem path_iff_labels {W b x y} : Path W b x y ↔ ∀ P : ℕ → Prop,
    (∀ n,P n ↔ P (shortcutStep n)) → Below W P b → (P x ↔ P y) := by
  refine ⟨fun p _ => p.label,?_⟩
  intro all
  exact (all (Path W b x) (invariant W b x) (below W b x)).mp (.orbit (meets_refl x))

/-- Pointwise completeness at every rank, without assumptions about orbits of
other positive integers. A witness can use any finite number of affordable edges. -/
theorem uniform_iff_path {W b} : Uniform W b ↔ Path W b b (9*b-1) := path_iff_labels.symm

theorem separator {W b x y} (none : ¬Path W b x y) : ∃ P : ℕ → Prop,
    (∀ n,P n ↔ P (shortcutStep n)) ∧ Below W P b ∧ P x ∧ ¬P y :=
  ⟨Path W b x,invariant W b x,below W b x,.orbit (meets_refl _),none⟩

theorem Path.reverse {W b x y} (p : Path W b x y) : Path W b y x :=
  path_iff_labels.mpr (fun _ inv affordable => (p.label inv affordable).symm)

theorem Path.append {W b x y z} (p : Path W b x y) (q : Path W b y z) : Path W b x z :=
  path_iff_labels.mpr (fun _ inv affordable => (p.label inv affordable).trans (q.label inv affordable))

#print axioms path_iff_labels
#print axioms uniform_iff_path
#print axioms separator
end CollatzConjecture.TriplingBudgetPath
