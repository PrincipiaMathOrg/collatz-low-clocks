import Mathlib
import Collatz.Community.Ledger.CycleLevelSandwich

/-!
# Distinct odd terms of a cycle, and the sorting bound `∑ g(x_i) ≤ ∑_{i<K} g(m + 2i)`

Steps 2 and 3 of removing the hypothesis `hlam` (`2^S < 2·3^K`) from the all-`K` corollary
`CycleComplexityRhin.blockComplexity_gt_of_rhin` (paper source n-d0ae4bd635, Corollary 3), following
the `λ` repair of Dingus176 (an auditor for @mali; `work/d176-audit/AUDIT.md`): the `K` odd terms
of a cycle are distinct odd integers `≥ m`.

* `iter_inj`: on a cycle of least period `S`, `i ↦ T^i m` is injective on `[0, S)`.
* `min_odd`: the cycle minimum is odd (`0 < S`).
* `sum_le_ladder` (pure): for a finite set `A` of odd numbers `≥ m` (`m` odd) and `g` antitone on
  `[m, ∞)`, `∑_{a ∈ A} g a ≤ ∑_{i < |A|} g (m + 2i)`.
* `sum_odd_le`: on a cycle with minimum `m`, `K = oddBefore m S`,
  `∑_{i<S, T^i m odd} g (T^i m) ≤ ∑_{i<K} g (m + 2i)`.

Collatz is not proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.CycleOddDistinct

open Finset CycleLevelSandwich

theorem iter_back {m S j i : ℕ} (hcyc : shortcutStep^[S] m = m) (hj : j < S)
    (h : shortcutStep^[i] m = shortcutStep^[j] m) : shortcutStep^[S - j + i] m = m := by
  calc shortcutStep^[S - j + i] m = shortcutStep^[S - j] (shortcutStep^[i] m) := by
        rw [Function.iterate_add_apply]
    _ = shortcutStep^[S - j] (shortcutStep^[j] m) := by rw [h]
    _ = shortcutStep^[S - j + j] m := by rw [Function.iterate_add_apply]
    _ = m := by rw [show S - j + j = S by omega, hcyc]

/-- On a cycle of least period `S` the orbit is injective on `[0, S)`. -/
theorem iter_inj {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m) {i j : ℕ} (hi : i < S) (hj : j < S)
    (h : shortcutStep^[i] m = shortcutStep^[j] m) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact hprim (S - j + i) (by omega) (by omega) (iter_back hcyc hj h)
  · exact hprim (S - i + j) (by omega) (by omega) (iter_back hcyc hi h.symm)

/-- The cycle minimum is odd. -/
theorem min_odd {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (hm : 0 < m) (hS : 0 < S)
    (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) : m % 2 = 1 := by
  by_contra hodd
  have he : m % 2 = 0 := by omega
  have hstep : shortcutStep m = m / 2 := by
    unfold shortcutStep
    rw [if_pos (Nat.even_iff.mpr he)]
  rcases Nat.lt_or_ge 1 S with h1 | h1
  · have := hmin 1 h1
    rw [Function.iterate_one, hstep] at this
    omega
  · have hS1 : S = 1 := by omega
    rw [hS1, Function.iterate_one, hstep] at hcyc
    omega

/-- **Sorting bound.** `K` odd numbers `≥ m` contribute at most `∑_{i<K} g (m + 2i)`. -/
theorem sum_le_ladder {m : ℕ} (hm : m % 2 = 1) (g : ℕ → ℝ)
    (hg : ∀ a b, m ≤ a → a ≤ b → g b ≤ g a) :
    ∀ (n : ℕ) (A : Finset ℕ), A.card = n → (∀ a ∈ A, a % 2 = 1 ∧ m ≤ a) →
      ∑ a ∈ A, g a ≤ ∑ i ∈ range n, g (m + 2 * i) := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    rw [card_eq_zero.mp hA]
    simp
  | succ n ih =>
    intro A hA hodd
    have hne : A.Nonempty := card_pos.mp (by omega)
    set M := A.max' hne with hM
    have hMA : M ∈ A := A.max'_mem hne
    -- `n + 1` odd numbers in `[m, M]` force `M ≥ m + 2n`
    have hcard : A.card ≤ (M - m) / 2 + 1 := by
      have := card_le_card_of_injOn (fun a => (a - m) / 2) (t := range ((M - m) / 2 + 1))
        (by
          intro a ha
          have ha' : a ∈ A := by simpa using ha
          have h1 := hodd a ha'
          have h2 : a ≤ M := A.le_max' a ha'
          simp only [mem_range, coe_range, Set.mem_Iio, mem_coe]
          omega)
        (by
          intro a ha b hb hab
          have ha' : a ∈ A := by simpa using ha
          have hb' : b ∈ A := by simpa using hb
          have h1 := hodd a ha'
          have h2 := hodd b hb'
          have hab' : (a - m) / 2 = (b - m) / 2 := hab
          omega)
      simpa using this
    have hMbig : m + 2 * n ≤ M := by
      have := (hodd M hMA).2
      omega
    have hrest := ih (A.erase M) (by rw [card_erase_of_mem hMA]; omega)
      (fun a ha => hodd a (mem_of_mem_erase ha))
    rw [← add_sum_erase A g hMA, sum_range_succ]
    have hgM : g M ≤ g (m + 2 * n) := hg _ _ (by omega) hMbig
    linarith

theorem odd_inj {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m) :
    Set.InjOn (fun i => shortcutStep^[i] m)
      ↑((range S).filter (fun i => shortcutStep^[i] m % 2 = 1)) := by
  intro i hi j hj hij
  simp only [coe_filter, mem_coe, mem_range, mem_filter, Set.mem_setOf_eq] at hi hj
  exact iter_inj hcyc hprim hi.1 hj.1 hij

/-- The odd terms of the cycle as a set, with `K = oddBefore m S` elements. -/
theorem card_odd_image {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m) :
    (((range S).filter (fun i => shortcutStep^[i] m % 2 = 1)).image
      (fun i => shortcutStep^[i] m)).card = oddBefore m S := by
  rw [card_image_of_injOn (odd_inj hcyc hprim), card_filter]
  show ∑ i ∈ range S, (if shortcutStep^[i] m % 2 = 1 then 1 else 0) =
    ∑ i ∈ range S, shortcutStep^[i] m % 2
  refine sum_congr rfl (fun i _ => ?_)
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] m) with h | h
  · rw [h]
    rfl
  · rw [h]
    rfl

/-- **The odd terms of a cycle, sorted.** -/
theorem sum_odd_le {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m) (hm : 0 < m) (hS : 0 < S)
    (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (g : ℕ → ℝ)
    (hg : ∀ a b, m ≤ a → a ≤ b → g b ≤ g a) :
    ∑ i ∈ range S, (if shortcutStep^[i] m % 2 = 1 then g (shortcutStep^[i] m) else 0) ≤
      ∑ i ∈ range (oddBefore m S), g (m + 2 * i) := by
  have e1 : ∑ i ∈ range S, (if shortcutStep^[i] m % 2 = 1 then g (shortcutStep^[i] m) else 0) =
      ∑ i ∈ (range S).filter (fun i => shortcutStep^[i] m % 2 = 1), g (shortcutStep^[i] m) :=
    (sum_filter _ _).symm
  have e2 : ∑ i ∈ (range S).filter (fun i => shortcutStep^[i] m % 2 = 1),
        g (shortcutStep^[i] m) =
      ∑ a ∈ ((range S).filter (fun i => shortcutStep^[i] m % 2 = 1)).image
        (fun i => shortcutStep^[i] m), g a := by
    rw [sum_image]
    intro i hi j hj hij
    simp only [coe_filter, mem_coe, mem_range, mem_filter, Set.mem_setOf_eq] at hi hj
    exact iter_inj hcyc hprim hi.1 hj.1 hij
  rw [e1, e2]
  refine sum_le_ladder (min_odd hcyc hm hS hmin) g hg _ _ (card_odd_image hcyc hprim) ?_
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨hiS, hio⟩ := mem_filter.mp hi
  exact ⟨hio, hmin i (mem_range.mp hiS)⟩

end CollatzConjecture.CycleOddDistinct
