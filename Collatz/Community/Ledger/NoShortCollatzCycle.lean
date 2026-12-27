import Mathlib
import Collatz.Basic
import Collatz.Community.Ledger.CycleShortPeriodThreeHundred

/-! # No nontrivial `collatzStep` cycle of period at most 300

The bounded case of `NoNontrivialCycle` (`Collatz/Reduction.lean`): every positive periodic point
of `collatzStep` with period `0 < p ≤ 300` is `1`, `2` or `4` (`periodic_point`).

Transfer to the shortcut map: `T x` is `c x` or `c (c x)` (`step_eq`), so the shortcut orbit of
`n` stays in the `c`-cycle `S` of `n`, which has at most `p` points; by pigeonhole it contains a
shortcut cycle of period `≤ p`, which passes through `1`
(`CycleShortPeriodThreeHundred.contains_one`).  Then `1 ∈ S` and `S ⊆ {1, 4, 2}`. -/

namespace CollatzConjecture.NoShortCollatzCycle


open CollatzConjecture Finset

theorem step_eq (x : ℕ) : shortcutStep x = collatzStep x ∨
    shortcutStep x = collatzStep (collatzStep x) := by
  unfold shortcutStep collatzStep
  by_cases h : Even x
  · left
    simp [h]
  · right
    have h' : Even (3 * x + 1) := by
      rw [Nat.even_iff] at *
      omega
    simp [h, h']

theorem shortcut_in_orbit (n : ℕ) : ∀ j, ∃ i, shortcutStep^[j] n = collatzStep^[i] n
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    obtain ⟨i, hi⟩ := shortcut_in_orbit n j
    rw [Function.iterate_succ_apply', hi]
    rcases step_eq (collatzStep^[i] n) with h | h
    · exact ⟨i + 1, by rw [h, Function.iterate_succ_apply']⟩
    · exact ⟨i + 2, by rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply']⟩

theorem orbit_one : ∀ j, collatzStep^[j] 1 = 1 ∨ collatzStep^[j] 1 = 2 ∨ collatzStep^[j] 1 = 4
  | 0 => Or.inl rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    rcases orbit_one j with h | h | h <;> rw [h] <;> decide

/-- **Bounded `NoNontrivialCycle`.** -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp300 : p ≤ 300)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have hp : Function.IsPeriodicPt collatzStep p n := hc
  set S := (range p).image (fun i => collatzStep^[i] n) with hS
  have memS : ∀ i, collatzStep^[i] n ∈ S := fun i => by
    rw [← hp.iterate_mod_apply i]
    exact mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ hp0))
  -- the shortcut orbit of `n` meets `1`
  have hone : ∃ i, collatzStep^[i] n = 1 := by
    have hcard : S.card < (range (p + 1)).card := by
      rw [card_range]
      exact Nat.lt_succ_of_le (card_image_le.trans (card_range p).le)
    obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun j => shortcutStep^[j] n) (fun j _ => by
        obtain ⟨i, hi⟩ := shortcut_in_orbit n j
        show shortcutStep^[j] n ∈ (S : Set ℕ)
        rw [mem_coe, hi]
        exact memS i)
    simp only [mem_range] at ha hb
    have key : ∀ a b, a < b → b ≤ p → shortcutStep^[a] n = shortcutStep^[b] n →
        ∃ i, collatzStep^[i] n = 1 := by
      intro a b hlt hbp hab'
      have hcyc : shortcutStep^[b - a] (shortcutStep^[a] n) = shortcutStep^[a] n := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab']
      obtain ⟨i, -, hi⟩ := CycleShortPeriodThreeHundred.contains_one (by omega) (by omega)
        (CycleOddFraction.iterate_pos hn a) hcyc
      rw [← Function.iterate_add_apply] at hi
      obtain ⟨i', hi'⟩ := shortcut_in_orbit n (i + a)
      exact ⟨i', hi' ▸ hi⟩
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact key a b h (by omega) heq
    · exact key b a h (by omega) heq.symm
  obtain ⟨i, hi⟩ := hone
  have hper : collatzStep^[p * (i + 1)] n = n := (hp.mul_const (i + 1)).eq
  have hle : i ≤ p * (i + 1) := by nlinarith
  have : n = collatzStep^[p * (i + 1) - i] (collatzStep^[i] n) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hper]
  rw [hi] at this
  rw [this]
  exact orbit_one _

end CollatzConjecture.NoShortCollatzCycle
