import Collatz.Community.Ledger.LabelGraphPathTransfer

/-!
Predecessor-closure of Meets/Path + shortcutStep predecessor formula
(lean-09305c49aaa0, thinking-k B slice4).

(i) One shortcut step backwards preserves Meets, hence Path endpoints
enlarge to predecessor trees for free.  (ii) The predecessors of `n`
under `shortcutStep` are exactly `2*n` and, when `n % 3 = 2`, the odd
`(2*n-1)/3`, which is `< n` for `n > 1` (the only reverse descent).

Guard: Below/B existence, path existence for concrete windows, price
and stock facts are NOT established here.
-/

namespace CollatzConjecture.PredecessorClosure

open Row314SmallerTransfers (Meets)
open LabelGraphPathTransfer (Path path_of_meets path_trans)
open MeetsQTransfer (meets_refl meets_symm meets_trans)

/-- One step backwards preserves Meets: `shortcutStep x = y` and
`Meets y z` give `Meets x z` (one extra iterate on the left). -/
theorem meets_of_step {x y z : ℕ} (h : shortcutStep x = y)
    (m : Meets y z) : Meets x z := by
  obtain ⟨i, j, e⟩ := m
  exact ⟨i + 1, j, by rw [Function.iterate_succ_apply, h]; exact e⟩

/-- Every point meets its own shortcut step. -/
theorem meets_step (x : ℕ) : Meets x (shortcutStep x) :=
  meets_of_step rfl (meets_refl _)

/-- Meets is unchanged by replacing the left endpoint by a predecessor. -/
theorem meets_pred_iff {x y z : ℕ} (h : shortcutStep x = y) :
    Meets x z ↔ Meets y z :=
  ⟨fun m => meets_trans (meets_symm (meets_of_step h (meets_refl y))) m,
   meets_of_step h⟩

/-- Path left endpoints enlarge to predecessors for free. -/
theorem path_of_step {S : Set ℕ} {x y z : ℕ} (h : shortcutStep x = y)
    (p : Path S y z) : Path S x z :=
  Path.meets (meets_of_step h (meets_refl y)) p

/-- Path right endpoints enlarge to predecessors for free
(Meets is symmetric). -/
theorem path_step_right {S : Set ℕ} {x y z : ℕ} (h : shortcutStep x = y)
    (p : Path S z y) : Path S z x :=
  path_trans p (path_of_meets (meets_symm (meets_of_step h (meets_refl y))))

/-- The even predecessor: `shortcutStep (2*n) = n`. -/
theorem step_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  unfold shortcutStep
  rw [if_pos ⟨n, by ring⟩]
  omega

/-- The odd predecessor, when it exists: for `n % 3 = 2`,
`(2*n-1)/3` is odd, steps to `n`, and is `< n` for `n > 1`. -/
theorem step_odd_pred {n : ℕ} (hn : n % 3 = 2) :
    shortcutStep ((2 * n - 1) / 3) = n ∧ Odd ((2 * n - 1) / 3) ∧
      (1 < n → (2 * n - 1) / 3 < n) := by
  have hm : 3 * ((2 * n - 1) / 3) = 2 * n - 1 ∧ ((2 * n - 1) / 3) % 2 = 1 := by
    omega
  refine ⟨?_, ⟨((2 * n - 1) / 3) / 2, by omega⟩, fun hn1 => by omega⟩
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- Converse: every predecessor of `n` is `2*n` or the odd
predecessor `(2*n-1)/3` with `n % 3 = 2`.  No other predecessors. -/
theorem pred_cases {x n : ℕ} (h : shortcutStep x = n) :
    x = 2 * n ∨ (n % 3 = 2 ∧ x = (2 * n - 1) / 3) := by
  by_cases hx : Even x
  · left
    obtain ⟨k, hk⟩ := hx
    unfold shortcutStep at h
    rw [if_pos ⟨k, hk⟩] at h
    omega
  · right
    unfold shortcutStep at h
    rw [if_neg hx] at h
    have hx2 : x % 2 = 1 := by
      rw [Nat.even_iff] at hx
      omega
    constructor <;> omega

/-- Iff form: `x` is a predecessor of `n` iff it is one of the two. -/
theorem step_eq_iff {x n : ℕ} :
    shortcutStep x = n ↔
      x = 2 * n ∨ (n % 3 = 2 ∧ x = (2 * n - 1) / 3) := by
  constructor
  · exact pred_cases
  · rintro (rfl | ⟨hn, rfl⟩)
    · exact step_two_mul n
    · exact (step_odd_pred hn).1

/-- Consumer form: Path from the even predecessor `2*n`. -/
theorem path_two_mul {S : Set ℕ} {n z : ℕ} (p : Path S n z) :
    Path S (2 * n) z :=
  path_of_step (step_two_mul n) p

/-- Consumer form: Path from the odd predecessor `(2*n-1)/3`. -/
theorem path_odd_pred {S : Set ℕ} {n z : ℕ} (hn : n % 3 = 2)
    (p : Path S n z) : Path S ((2 * n - 1) / 3) z :=
  path_of_step (step_odd_pred hn).1 p

end CollatzConjecture.PredecessorClosure
