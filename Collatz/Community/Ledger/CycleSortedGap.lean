import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Sorted-gap lemma for integer cycles of the shortcut map

`T = shortcutStep`: `T (2x) = x`, `T (2x+1) = 3x+2 = (3(2x+1)+1)/2`.

Let `n` be a periodic point of `T` (`T^[p] n = n`, `0 < p`) and `C = {T^[i] n | i}` its cycle.
For every `y ∈ C` that is not the maximum of `C` there is `z ∈ C` with `y < z ≤ (3y+1)/2`.
Equivalently, consecutive sorted values of a cycle satisfy `x_(j+1) ≤ (3 x_(j) + 1)/2`.

Proof: the orbit must cross from `{≤ y}` to `{> y}`; at the crossing step `u ≤ y < T u`,
and `T u ≤ (3u+1)/2 ≤ (3y+1)/2`.

* `shortcutStep_le`: `T u ≤ (3u+1)/2` for all `u`.
* `exists_cross`: a general crossing lemma for iterates.
* `cycle_sorted_gap`: the sorted-gap lemma.
* `lap_sorted_gap`: the same for a rational lap `2^(e_i) x_(i+1) = 3x_i+1`, `e_i ≥ 1`, all `x_i > 0` (D > 0).
* `cycle_max_of_gap`: contrapositive form, an element with no cycle value in `(y, (3y+1)/2]` is the maximum.

The orbit hypothesis is needed: a `T`-invariant finite set may be a union of cycles,
e.g. `{1, 2} ∪ C'` with `C'` another cycle, and the gap statement fails between the pieces.
-/

namespace CollatzConjecture.Ceiling.CycleSortedGap

open Function

theorem shortcutStep_le (u : ℕ) : shortcutStep u ≤ (3 * u + 1) / 2 := by
  show (if Even u then u / 2 else (3 * u + 1) / 2) ≤ (3 * u + 1) / 2
  split_ifs
  · omega
  · exact le_rfl

theorem shortcutStep_le_of_le {u y : ℕ} (h : u ≤ y) : shortcutStep u ≤ (3 * y + 1) / 2 :=
  (shortcutStep_le u).trans (Nat.div_le_div_right (by omega))

/-- Crossing lemma: if an orbit starts at most `y` and later exceeds `y`, some step crosses. -/
theorem exists_cross (f : ℕ → ℕ) (a y : ℕ) :
    ∀ k, a ≤ y → y < f^[k] a → ∃ i, f^[i] a ≤ y ∧ y < f (f^[i] a) := by
  intro k
  induction k with
  | zero => intro h1 h2; simp at h2; omega
  | succ k ih =>
    intro h1 h2
    by_cases hk : y < f^[k] a
    · exact ih h1 hk
    · refine ⟨k, by omega, ?_⟩
      rwa [iterate_succ_apply'] at h2

/-- The sorted-gap lemma for integer cycles of the shortcut map. -/
theorem cycle_sorted_gap {n p : ℕ} (hp : 0 < p) (hn : shortcutStep^[p] n = n)
    {i j : ℕ} (hij : shortcutStep^[i] n < shortcutStep^[j] n) :
    ∃ k, shortcutStep^[i] n < shortcutStep^[k] n ∧
      shortcutStep^[k] n ≤ (3 * shortcutStep^[i] n + 1) / 2 := by
  set y := shortcutStep^[i] n with hy
  have hper : ∀ m, shortcutStep^[p * m] n = n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, iterate_add_apply, hn, ih]
  -- the orbit of `y` reaches `T^[j] n`
  have hreach : shortcutStep^[j + p * i - i] y = shortcutStep^[j] n := by
    have hle : i ≤ j + p * i := by nlinarith
    rw [hy, ← iterate_add_apply, Nat.sub_add_cancel hle, iterate_add_apply, hper]
  obtain ⟨m, hm1, hm2⟩ := exists_cross shortcutStep y y (j + p * i - i) le_rfl (by rw [hreach]; exact hij)
  refine ⟨m + 1 + i, ?_, ?_⟩
  · rw [iterate_add_apply, ← hy, iterate_succ_apply']; exact hm2
  · rw [iterate_add_apply, ← hy, iterate_succ_apply']; exact shortcutStep_le_of_le hm1

/-- Contrapositive: a cycle value with no cycle value in `(y, (3y+1)/2]` is the cycle maximum. -/
theorem cycle_max_of_gap {n p : ℕ} (hp : 0 < p) (hn : shortcutStep^[p] n = n) {i : ℕ}
    (hgap : ∀ k, shortcutStep^[i] n < shortcutStep^[k] n →
      (3 * shortcutStep^[i] n + 1) / 2 < shortcutStep^[k] n) :
    ∀ j, shortcutStep^[j] n ≤ shortcutStep^[i] n := by
  intro j
  by_contra h
  obtain ⟨k, hk1, hk2⟩ := cycle_sorted_gap hp hn (Nat.lt_of_not_le h)
  exact absurd (hgap k hk1) (not_lt.mpr hk2)

/-! ### Rational laps (D > 0) -/

/-- Crossing lemma for sequences. -/
theorem exists_cross_seq (x : ℕ → ℚ) (y : ℚ) (a : ℕ) :
    ∀ k, x a ≤ y → y < x (a + k) → ∃ m, x (a + m) ≤ y ∧ y < x (a + m + 1) := by
  intro k
  induction k with
  | zero => intro h1 h2; simp at h2; linarith
  | succ k ih =>
    intro h1 h2
    by_cases hk : y < x (a + k)
    · exact ih h1 hk
    · exact ⟨k, not_lt.mp hk, by rwa [← add_assoc] at h2⟩

/-- Sorted-gap lemma for a rational lap: `x` is `K`-periodic, positive, and
`2^(e i) * x (i+1) = 3 * x i + 1` with `e i ≥ 1`. Then every value below another value
has a value in `(x i, (3 x i + 1)/2]`. -/
theorem lap_sorted_gap (x : ℕ → ℚ) (e : ℕ → ℕ) {K : ℕ} (hK : 0 < K)
    (hper : ∀ i, x (i + K) = x i) (hpos : ∀ i, 0 < x i) (he : ∀ i, 1 ≤ e i)
    (hstep : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) {i j : ℕ} (hij : x i < x j) :
    ∃ k, x i < x k ∧ x k ≤ (3 * x i + 1) / 2 := by
  have hbound : ∀ u, x (u + 1) ≤ (3 * x u + 1) / 2 := by
    intro u
    have h2 : (2 : ℚ) ≤ 2 ^ e u := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e u := pow_le_pow_right₀ (by norm_num) (he u)
    have := hstep u
    have := hpos (u + 1)
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    nlinarith
  have hperm : ∀ m t, x (t + K * m) = x t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro t; rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hreach : x (i + (j + K * i - i)) = x j := by
    have hle : i ≤ j + K * i := by nlinarith
    rw [Nat.add_sub_cancel' hle, hperm]
  obtain ⟨m, hm1, hm2⟩ := exists_cross_seq x (x i) i (j + K * i - i) le_rfl (by rw [hreach]; exact hij)
  refine ⟨i + m + 1, hm2, ?_⟩
  calc x (i + m + 1) ≤ (3 * x (i + m) + 1) / 2 := hbound _
    _ ≤ (3 * x i + 1) / 2 := by linarith

end CollatzConjecture.Ceiling.CycleSortedGap

#print axioms CollatzConjecture.Ceiling.CycleSortedGap.cycle_sorted_gap
#print axioms CollatzConjecture.Ceiling.CycleSortedGap.cycle_max_of_gap
#print axioms CollatzConjecture.Ceiling.CycleSortedGap.lap_sorted_gap
