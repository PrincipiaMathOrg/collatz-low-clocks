import Collatz.Community.Ledger.OriginalPaidRayResidual

/-!
# Merged equal-clock finite scan: even `h < 20000`, count `5976` (part A)

Formalizes the finite scan requested in part `lean-239448cd8130`:
among the even heights `h = 2k` with `k < 10000`, exactly `5976` of the
parents `B = 82 + 288 h` satisfy `Merged B`, where
`Merged B := ∃ t, (shortcutStep^[t]) B = (shortcutStep^[t]) (9 * B - 1)`
(`CollatzConjecture.OriginalPaidRayResidual.Merged`).

This module contains the bounded equal-clock decision procedure, its
general soundness lemmas, and the scan chunks for `k ∈ [0, 2500)`.
The remaining chunks and the assembly are in
`MergedEqualClockScan20000B/C/D`. The split keeps each `decide` well
inside the build server's per-file time limit.
-/

namespace CollatzConjecture.MergedEqualClockScan20000

open Function CollatzConjecture.OriginalPaidRayResidual

/-- One step of the pair of callback arms. -/
def stepPair (p : ℕ × ℕ) : ℕ × ℕ := (shortcutStep p.1, shortcutStep p.2)

/-- Bounded equal-clock search: is the diagonal met within `n` steps? -/
def eqWithin : ℕ → ℕ × ℕ → Bool
  | 0, p => p.1 == p.2
  | n + 1, p => p.1 == p.2 || eqWithin n (stepPair p)

/-- The pair orbit at step `t`, componentwise. -/
lemma stepPair_iterate (t : ℕ) (a b : ℕ) :
    (stepPair^[t] (a, b)).1 = shortcutStep^[t] a ∧
    (stepPair^[t] (a, b)).2 = shortcutStep^[t] b := by
  induction t generalizing a b with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have h := ih (shortcutStep a) (shortcutStep b)
    simpa [Function.iterate_succ_apply, stepPair] using h

/-- `eqWithin` detects exactly a diagonal meeting within the bound. -/
lemma eqWithin_true_iff_exists {n : ℕ} {p : ℕ × ℕ} :
    eqWithin n p = true ↔ ∃ t ≤ n, (stepPair^[t] p).1 = (stepPair^[t] p).2 := by
  induction n generalizing p with
  | zero =>
    simp only [eqWithin, beq_iff_eq]
    constructor
    · intro h; exact ⟨0, by omega, h⟩
    · rintro ⟨t, ht, he⟩
      have : t = 0 := by omega
      subst this; exact he
  | succ n ih =>
    simp only [eqWithin, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h)
      · exact ⟨0, by omega, h⟩
      · obtain ⟨t, ht, he⟩ := ih.mp h
        refine ⟨t + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        exact he
    · rintro ⟨t, ht, he⟩
      cases t with
      | zero => exact Or.inl he
      | succ t =>
        refine Or.inr ?_
        apply ih.mpr
        refine ⟨t, by omega, ?_⟩
        rwa [Function.iterate_succ_apply] at he

/-- If `eqWithin` fails, no diagonal meeting occurs within the bound. -/
lemma eqWithin_false {n : ℕ} {p : ℕ × ℕ} (h : eqWithin n p = false) :
    ∀ t ≤ n, (stepPair^[t] p).1 ≠ (stepPair^[t] p).2 := by
  induction n generalizing p with
  | zero =>
    intro t ht he
    have ht0 : t = 0 := by omega
    subst ht0
    simp [eqWithin] at h
    exact h he
  | succ n ih =>
    intro t ht he
    cases t with
    | zero =>
      have h1 : (p.1 == p.2) = false := by
        simp only [eqWithin, Bool.or_eq_false_iff] at h
        exact h.1
      simp at h1
      exact h1 he
    | succ t =>
      rw [Function.iterate_succ_apply] at he
      have h2 : eqWithin n (stepPair p) = false := by
        simp only [eqWithin, Bool.or_eq_false_iff] at h
        exact h.2
      exact ih h2 t (by omega) he

/-- The unequal two-cycle: components never agree. -/
lemma cycle_unequal (s : ℕ) (p : ℕ × ℕ) (hp : p = (1, 2) ∨ p = (2, 1)) :
    (stepPair^[s] p).1 ≠ (stepPair^[s] p).2 := by
  induction s generalizing p with
  | zero =>
    rcases hp with rfl | rfl <;> decide
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rcases hp with rfl | rfl
    · exact Or.inr (by decide : stepPair (1, 2) = (2, 1))
    · exact Or.inl (by decide : stepPair (2, 1) = (1, 2))

/-- The bounded decision procedure at bound `400` (the scan needs at most
336 steps; verified by the chunk `decide`s below). -/
def mergedBool (B : ℕ) : Bool := eqWithin 400 (B, 9 * B - 1)

/-- Soundness: a positive answer gives an ordinary equal-clock merger. -/
theorem merged_of_mergedBool {B : ℕ} (h : mergedBool B = true) : Merged B := by
  obtain ⟨t, -, he⟩ := eqWithin_true_iff_exists.mp h
  rw [(stepPair_iterate t B (9 * B - 1)).1, (stepPair_iterate t B (9 * B - 1)).2] at he
  exact ⟨t, he⟩

/-- Completeness at a parent whose pair orbit has entered the unequal
cycle: a negative answer means no merger, ever. -/
theorem not_merged_of_mergedBool_false {B : ℕ} (h : mergedBool B = false)
    (hcyc : (stepPair^[400] (B, 9 * B - 1)) = (1, 2) ∨
            (stepPair^[400] (B, 9 * B - 1)) = (2, 1)) : ¬ Merged B := by
  rintro ⟨t, ht⟩
  rw [← (stepPair_iterate t B (9 * B - 1)).1,
      ← (stepPair_iterate t B (9 * B - 1)).2] at ht
  rcases (by omega : t ≤ 400 ∨ 400 < t) with ht400 | ht400
  · exact eqWithin_false h t ht400 ht
  · obtain ⟨s, hs⟩ : ∃ s, t = 400 + s := ⟨t - 400, by omega⟩
    subst hs
    rw [show 400 + s = s + 400 from by omega, Function.iterate_add_apply] at ht
    exact cycle_unequal s _ hcyc ht

/-- The per-index entry condition: decided positive, or in the unequal
cycle at step 400. -/
abbrev entryProp (k : ℕ) : Prop :=
  mergedBool (82 + 288 * (2 * k)) = true ∨
  (stepPair^[400] (82 + 288 * (2 * k), 9 * (82 + 288 * (2 * k)) - 1)) = (1, 2) ∨
  (stepPair^[400] (82 + 288 * (2 * k), 9 * (82 + 288 * (2 * k)) - 1)) = (2, 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Entry chunk for `k ∈ [0, 1250)`. -/
theorem entry_chunk_0 : ∀ j ∈ List.range 1250, entryProp j := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Entry chunk for `k ∈ [1250, 2500)`. -/
theorem entry_chunk_1250 : ∀ j ∈ List.range 1250, entryProp (1250 + j) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Count chunk for `k ∈ [0, 1250)`: 753 merged parents. -/
theorem count_chunk_0 :
    (List.range 1250).countP (fun j => mergedBool (82 + 288 * (2 * j))) = 753 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Count chunk for `k ∈ [1250, 2500)`: 747 merged parents. -/
theorem count_chunk_1250 :
    (List.range 1250).countP (fun j => mergedBool (82 + 288 * (2 * (1250 + j)))) = 747 := by
  decide

end CollatzConjecture.MergedEqualClockScan20000
