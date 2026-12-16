import Collatz.Community.Ledger.Row314SmallerTransfers

/-!
# When does `Q` at one parent carry over to another, for every invariant `P`

Part lean-80412f803ebb (obstruction note n-4c6dad0be0). `Meets x y` is
`Row314SmallerTransfers.Meets` (the two orbits share a value, each at its own clock). For any
`y` and `B`:

`(∀ P invariant, Q P y → Q P B)` holds exactly when `B` already meets `9B-1`, or the two arms
of `y` meet the two arms of `B` (straight: `B ~ y`, `9B-1 ~ 9y-1`, or crossed: `B ~ 9y-1`,
`9B-1 ~ y`).

So a uniform transfer of `Q` from a reset endpoint `y` to `B` needs a meeting; no price,
residue or rank condition can replace it. The proof of the forward direction uses the two
invariant predicates `n ~ B` and `n ~ 9B-1`.
-/
namespace CollatzConjecture.TransferMeetsIff
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)

theorem meets_refl (x : ℕ) : Meets x x := ⟨0, 0, rfl⟩

theorem meets_symm {x y : ℕ} (h : Meets x y) : Meets y x := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨j, i, e.symm⟩

theorem meets_trans {x y z : ℕ} (h1 : Meets x y) (h2 : Meets y z) : Meets x z := by
  obtain ⟨i, j, e1⟩ := h1
  obtain ⟨k, l, e2⟩ := h2
  refine ⟨k + i, j + l, ?_⟩
  calc shortcutStep^[k + i] x = shortcutStep^[k] (shortcutStep^[i] x) :=
        Function.iterate_add_apply shortcutStep k i x
    _ = shortcutStep^[k] (shortcutStep^[j] y) := by rw [e1]
    _ = shortcutStep^[j] (shortcutStep^[k] y) := by
        rw [← Function.iterate_add_apply shortcutStep k j y,
          ← Function.iterate_add_apply shortcutStep j k y, Nat.add_comm k j]
    _ = shortcutStep^[j] (shortcutStep^[l] z) := by rw [e2]
    _ = shortcutStep^[j + l] z := (Function.iterate_add_apply shortcutStep j l z).symm

theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ) (x : ℕ) :
    P (shortcutStep^[i] x) ↔ P x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply shortcutStep i x]; exact (ih _).trans (inv x).symm

theorem meets_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h : Meets x y) : P x ↔ P y := by
  obtain ⟨i, j, e⟩ := h
  rw [← label inv i x, e, label inv j y]

/-- Meeting a fixed number is a shortcut-invariant property. -/
theorem meets_inv (a : ℕ) : ∀ n, Meets n a ↔ Meets (shortcutStep n) a := by
  intro n
  constructor
  · rintro ⟨i, j, e⟩
    refine ⟨i, j + 1, ?_⟩
    calc shortcutStep^[i] (shortcutStep n) = shortcutStep^[i + 1] n :=
          (Function.iterate_succ_apply shortcutStep i n).symm
      _ = shortcutStep (shortcutStep^[i] n) := Function.iterate_succ_apply' shortcutStep i n
      _ = shortcutStep (shortcutStep^[j] a) := by rw [e]
      _ = shortcutStep^[j + 1] a := (Function.iterate_succ_apply' shortcutStep j a).symm
  · rintro ⟨i, j, e⟩
    exact ⟨i + 1, j, (Function.iterate_succ_apply shortcutStep i n).trans e⟩

/-- **Exact uniform transfer criterion.** -/
theorem transfer_iff (y B : ℕ) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P y → Q P B) ↔
      (Meets B (9*B-1) ∨ (Meets B y ∧ Meets (9*B-1) (9*y-1)) ∨
        (Meets B (9*y-1) ∧ Meets (9*B-1) y)) := by
  constructor
  · intro h
    by_cases m : Meets B (9*B-1)
    · exact Or.inl m
    right
    have h1 : ¬ (Meets y B ↔ Meets (9*y-1) B) := fun q =>
      m (meets_symm ((h (fun n => Meets n B) (meets_inv B) q).mp (meets_refl B)))
    have h2 : ¬ (Meets y (9*B-1) ↔ Meets (9*y-1) (9*B-1)) := fun q =>
      m ((h (fun n => Meets n (9*B-1)) (meets_inv _) q).mpr (meets_refl _))
    by_cases a : Meets y B
    · have b : ¬ Meets (9*y-1) B := fun b => h1 ⟨fun _ => b, fun _ => a⟩
      have c : ¬ Meets y (9*B-1) := fun c => m (meets_trans (meets_symm a) c)
      have d : Meets (9*y-1) (9*B-1) := by
        by_contra d
        exact h2 ⟨fun c' => absurd c' c, fun d' => absurd d' d⟩
      exact Or.inl ⟨meets_symm a, meets_symm d⟩
    · have b : Meets (9*y-1) B := by
        by_contra b
        exact h1 ⟨fun a' => absurd a' a, fun b' => absurd b' b⟩
      have d : ¬ Meets (9*y-1) (9*B-1) := fun d => m (meets_trans (meets_symm b) d)
      have c : Meets y (9*B-1) := by
        by_contra c
        exact h2 ⟨fun c' => absurd c' c, fun d' => absurd d' d⟩
      exact Or.inr ⟨meets_symm b, meets_symm c⟩
  · rintro (m | ⟨a, b⟩ | ⟨a, b⟩) P inv q
    · exact meets_label inv m
    · exact ((meets_label inv a).trans q).trans (meets_label inv b).symm
    · exact
        ((meets_label inv a).trans q.symm).trans (meets_label inv b).symm

/-- With `B` not meeting `9B-1`, a uniform transfer needs one of the two arm matchings. -/
theorem needs_meeting {y B : ℕ} (sep : ¬ Meets B (9*B-1))
    (h : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P y → Q P B) :
    (Meets B y ∧ Meets (9*B-1) (9*y-1)) ∨ (Meets B (9*y-1) ∧ Meets (9*B-1) y) :=
  ((transfer_iff y B).mp h).resolve_left sep


end CollatzConjecture.TransferMeetsIff
