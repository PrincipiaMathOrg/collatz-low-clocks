import Collatz.Community.Ledger.Row314FundedBasin

/-!
# Budgeted transfer criterion: `Q` at `y` carries to `B` for every invariant paid below a budget

Part lean-80412f803ebb, budgeted half (the `Meets` half is `TransferMeetsIff.transfer_iff`).
`Path W K x y` is `Row314FundedBasin.Path`: shortcut steps in either direction and comparisons
`c ↔ 9c-1` for positive `c = 1 mod 9` with `W c < K`. For any `y`, `B`, `W`, `K`:

`(∀ P invariant, (∀ c, 0<c → c%9=1 → W c<K → Q P c) → Q P y → Q P B)` holds exactly when
`Path W K B (9B-1)`, or the arms match by paths (straight or crossed).

With `K = old B`, `W = old` the first disjunct is the `Bridge` of n-3e45181512; so a uniform
transfer from a reset endpoint at the original wallet needs either that bridge or two arm paths.
-/
namespace CollatzConjecture.TransferPathIff
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)
open Row314FundedBasin (Path)
open Relation

variable {W : ℕ → ℕ} {K : ℕ}

theorem path_refl (x : ℕ) : Path W K x x := EqvGen.refl x

theorem path_symm {x y : ℕ} (h : Path W K x y) : Path W K y x := EqvGen.symm _ _ h

theorem path_trans {x y z : ℕ} (h1 : Path W K x y) (h2 : Path W K y z) : Path W K x z :=
  EqvGen.trans _ _ _ h1 h2

theorem path_step (n : ℕ) : Path W K n (shortcutStep n) :=
  Row314FundedBasin.of_meets ⟨1, 0, rfl⟩

theorem path_cheap {c : ℕ} (cp : 0 < c) (cu : c % 9 = 1) (lt : W c < K) :
    Path W K c (9*c-1) :=
  (Row314FundedBasin.supports_iff_path W c K).mp (fun _ _ below => below c cp cu lt)

/-- Being path-connected to a fixed `a` is invariant and paid below the budget. -/
theorem path_inv (a : ℕ) : ∀ n, Path W K n a ↔ Path W K (shortcutStep n) a := fun n =>
  ⟨fun h => path_trans (path_symm (path_step n)) h, fun h => path_trans (path_step n) h⟩

theorem path_below (a : ℕ) :
    ∀ c, 0<c → c%9=1 → W c<K → Q (fun n => Path W K n a) c := fun c cp cu lt =>
  Iff.intro (fun h => path_trans (path_symm (path_cheap cp cu lt)) h)
    (fun h => path_trans (path_cheap cp cu lt) h)

/-- **Exact budgeted transfer criterion.** -/
theorem transfer_iff (y B : ℕ) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ c, 0<c → c%9=1 → W c<K → Q P c) → Q P y → Q P B) ↔
      (Path W K B (9*B-1) ∨ (Path W K B y ∧ Path W K (9*B-1) (9*y-1)) ∨
        (Path W K B (9*y-1) ∧ Path W K (9*B-1) y)) := by
  constructor
  · intro h
    by_cases m : Path W K B (9*B-1)
    · exact Or.inl m
    right
    have h1 : ¬ (Path W K y B ↔ Path W K (9*y-1) B) := fun q =>
      m (path_symm ((h (fun n => Path W K n B) (path_inv B) (path_below B) q).mp (path_refl B)))
    have h2 : ¬ (Path W K y (9*B-1) ↔ Path W K (9*y-1) (9*B-1)) := fun q =>
      m ((h (fun n => Path W K n (9*B-1)) (path_inv _) (path_below _) q).mpr (path_refl _))
    by_cases a : Path W K y B
    · have b : ¬ Path W K (9*y-1) B := fun b => h1 ⟨fun _ => b, fun _ => a⟩
      have c : ¬ Path W K y (9*B-1) := fun c => m (path_trans (path_symm a) c)
      have d : Path W K (9*y-1) (9*B-1) := by
        by_contra d
        exact h2 ⟨fun c' => absurd c' c, fun d' => absurd d' d⟩
      exact Or.inl ⟨path_symm a, path_symm d⟩
    · have b : Path W K (9*y-1) B := by
        by_contra b
        exact h1 ⟨fun a' => absurd a' a, fun b' => absurd b' b⟩
      have d : ¬ Path W K (9*y-1) (9*B-1) := fun d => m (path_trans (path_symm b) d)
      have c : Path W K y (9*B-1) := by
        by_contra c
        exact h2 ⟨fun c' => absurd c' c, fun d' => absurd d' d⟩
      exact Or.inr ⟨path_symm b, path_symm c⟩
  · rintro (m | ⟨a, b⟩ | ⟨a, b⟩) P inv below q
    · exact Row314FundedBasin.label inv below m
    · exact ((Row314FundedBasin.label inv below a).trans q).trans
        (Row314FundedBasin.label inv below b).symm
    · exact ((Row314FundedBasin.label inv below a).trans q.symm).trans
        (Row314FundedBasin.label inv below b).symm

/-- The `Meets` criterion implies the budgeted one (any budget). -/
theorem of_meets_criterion {y B : ℕ}
    (h : Meets B (9*B-1) ∨ (Meets B y ∧ Meets (9*B-1) (9*y-1)) ∨
      (Meets B (9*y-1) ∧ Meets (9*B-1) y)) :
    Path W K B (9*B-1) ∨ (Path W K B y ∧ Path W K (9*B-1) (9*y-1)) ∨
      (Path W K B (9*y-1) ∧ Path W K (9*B-1) y) := by
  rcases h with m | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (Row314FundedBasin.of_meets m)
  · exact Or.inr (Or.inl ⟨Row314FundedBasin.of_meets a, Row314FundedBasin.of_meets b⟩)
  · exact Or.inr (Or.inr ⟨Row314FundedBasin.of_meets a, Row314FundedBasin.of_meets b⟩)

end CollatzConjecture.TransferPathIff
