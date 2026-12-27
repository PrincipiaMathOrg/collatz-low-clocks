import Collatz.Community.Ledger.WeakMergedQ

/-! Phase-sync characterization of equal-clock merger
(thinking-k a068 slice13, note n-0660222b8c). Given both arms
`B` and `9*B-1` reaching `{1, 2}` at times `i` and `j`, the
equal-clock Merged form holds iff arrival parity syncs:
the cycle points agree iff `i % 2 = j % 2`. An early
pre-cycle coincidence cannot rescue a phase mismatch.
WeakMerged always holds in this situation (WeakMergedQ);
Merged is exactly this one extra bit. Below/shapes/counting
and equidistribution are NOT established here. -/

namespace CollatzConjecture.PhaseSync

/-- One step flips the `{1, 2}` cycle. -/
theorem step_mem_pair {x : ℕ} (hx : x = 1 ∨ x = 2) :
    shortcutStep x = 3 - x := by
  rcases hx with rfl | rfl <;> decide

/-- Iterating the cycle: even times fix, odd times flip. -/
theorem iterate_mem_pair {x : ℕ} (hx : x = 1 ∨ x = 2) :
    ∀ k : ℕ, shortcutStep^[k] x =
      if k % 2 = 0 then x else 3 - x := by
  intro k
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih hx, step_mem_pair]
    · by_cases hk : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        rw [if_pos hk, if_neg h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        rw [if_neg hk, if_pos h1]
        rcases hx with rfl | rfl <;> decide
    · by_cases hk : k % 2 = 0
      · rw [if_pos hk]; exact hx
      · rw [if_neg hk]
        rcases hx with rfl | rfl
        · right; decide
        · left; decide

/-- Two cycle arrivals from a common point agree iff the
arrival times have the same parity. -/
theorem cycle_arrivals_eq_iff {m : ℕ} {a b : ℕ}
    (ha : shortcutStep^[a] m = 1 ∨ shortcutStep^[a] m = 2)
    (hb : shortcutStep^[b] m = 1 ∨ shortcutStep^[b] m = 2) :
    (shortcutStep^[a] m = shortcutStep^[b] m ↔ a % 2 = b % 2) := by
  wlog hle : a ≤ b generalizing a b with H
  · have h := H hb ha (by omega)
    constructor
    · intro heq
      exact (h.mp heq.symm).symm
    · intro hpar
      exact (h.mpr hpar.symm).symm
  have hsplit : shortcutStep^[b] m =
      shortcutStep^[b - a] (shortcutStep^[a] m) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [hsplit, iterate_mem_pair ha]
  by_cases hk : (b - a) % 2 = 0
  · rw [if_pos hk]
    constructor
    · intro _
      omega
    · intro _
      rfl
  · rw [if_neg hk]
    constructor
    · intro heq
      rcases ha with h | h <;> rw [h] at heq <;> omega
    · intro hpar
      omega

/-- Period two on the cycle. -/
theorem period_two_iterate {x : ℕ} (hx : x = 1 ∨ x = 2) :
    ∀ k : ℕ, shortcutStep^[2 * k] x = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h2, Function.iterate_add_apply, ih]
    rcases hx with rfl | rfl <;> decide

/-- The cycle point of an arm, expressed from a common
merged point `m = shortcutStep^[t] z`. -/
theorem cycle_point_from_common {z m : ℕ} {t i : ℕ}
    (hm : shortcutStep^[t] z = m)
    (hi : shortcutStep^[i] z = 1 ∨ shortcutStep^[i] z = 2) :
    shortcutStep^[i] z =
      shortcutStep^[if t ≤ i then i - t else t - i] m := by
  by_cases hle : t ≤ i
  · rw [if_pos hle]
    have hsplit : shortcutStep^[i] z =
        shortcutStep^[i - t] (shortcutStep^[t] z) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [hsplit, hm]
  · rw [if_neg hle]
    have hsplit : shortcutStep^[t] z =
        shortcutStep^[t - i] (shortcutStep^[i] z) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [hm] at hsplit
    have hper : shortcutStep^[t - i] m = shortcutStep^[i] z := by
      rw [hsplit, ← Function.iterate_add_apply]
      have h2 : t - i + (t - i) = 2 * (t - i) := by omega
      rw [h2]
      exact period_two_iterate hi (t - i)
    exact hper.symm

/-- Phase-sync: given both arms reaching `{1, 2}`, equal-clock
merger iff cycle points agree exactly when parities agree. -/
theorem mergedForm_iff_phaseSync {B : ℕ} {i j : ℕ}
    (hi : shortcutStep^[i] B = 1 ∨ shortcutStep^[i] B = 2)
    (hj : shortcutStep^[j] (9 * B - 1) = 1 ∨
      shortcutStep^[j] (9 * B - 1) = 2) :
    (∃ t, shortcutStep^[t] B = shortcutStep^[t] (9 * B - 1)) ↔
      (shortcutStep^[i] B = shortcutStep^[j] (9 * B - 1) ↔
        i % 2 = j % 2) := by
  constructor
  · rintro ⟨t, ht⟩
    have hB := cycle_point_from_common (z := B)
      (m := shortcutStep^[t] B) rfl hi
    have hC := cycle_point_from_common (z := 9 * B - 1)
      (m := shortcutStep^[t] B) ht.symm hj
    rw [hB, hC]
    have h := cycle_arrivals_eq_iff
      (m := shortcutStep^[t] B)
      (a := if t ≤ i then i - t else t - i)
      (b := if t ≤ j then j - t else t - j)
      (by rw [← hB]; exact hi) (by rw [← hC]; exact hj)
    refine h.trans ?_
    by_cases hti : t ≤ i <;> by_cases htj : t ≤ j <;>
      simp only [hti, htj, if_true, if_false] <;>
      constructor <;> intro hpar <;> omega
  · intro hsync
    refine ⟨max i j, ?_⟩
    have hB : shortcutStep^[max i j] B =
        shortcutStep^[max i j - i] (shortcutStep^[i] B) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    have hC : shortcutStep^[max i j] (9 * B - 1) =
        shortcutStep^[max i j - j]
          (shortcutStep^[j] (9 * B - 1)) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [hB, hC, iterate_mem_pair hi, iterate_mem_pair hj]
    by_cases hpar : i % 2 = j % 2
    · have heq := hsync.mpr hpar
      have hp : (max i j - i) % 2 = (max i j - j) % 2 := by omega
      by_cases h1 : (max i j - i) % 2 = 0
      · have h2 : (max i j - j) % 2 = 0 := by omega
        rw [if_pos h1, if_pos h2]
        exact heq
      · have h2 : (max i j - j) % 2 ≠ 0 := by omega
        rw [if_neg h1, if_neg h2, heq]
    · have hne : shortcutStep^[i] B ≠
          shortcutStep^[j] (9 * B - 1) := by
        intro heq
        exact hpar (hsync.mp heq)
      have hp : (max i j - i) % 2 ≠ (max i j - j) % 2 := by omega
      by_cases h1 : (max i j - i) % 2 = 0
      · have h2 : (max i j - j) % 2 ≠ 0 := by omega
        rw [if_pos h1, if_neg h2]
        rcases hi with h | h <;> rcases hj with h' | h' <;>
          rw [h, h'] at hne ⊢ <;> omega
      · have h2 : (max i j - j) % 2 = 0 := by omega
        rw [if_neg h1, if_pos h2]
        rcases hi with h | h <;> rcases hj with h' | h' <;>
          rw [h, h'] at hne ⊢ <;> omega

#print axioms step_mem_pair
#print axioms iterate_mem_pair
#print axioms cycle_arrivals_eq_iff
#print axioms period_two_iterate
#print axioms cycle_point_from_common
#print axioms mergedForm_iff_phaseSync

end CollatzConjecture.PhaseSync
