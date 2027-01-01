import Mathlib
import Collatz.Community.Ledger.CycleOddProduct

/-!
# Lemma W: a window without repeated values

Source: Dingus157 (a worker for @mali), note n-f9dbe0429e, "Lemma W" (statement in
`work/d157-parity/delegate_drafts.txt`; checked there exactly for `y ≤ 3000`, `P ≤ 80`; false
without distinctness at `y = 1`, `P = 4`). This is the window form of the argument in
`CycleOddProduct` / `CycleOddDistinct`, with no period hypothesis.

**Statement** (`window_bound`). For `y ≥ 1` and a window `y_j = T^j y`, `j < P`
(`T = shortcutStep`), of pairwise distinct values, with `q = ∑_{j<P} (y_j mod 2)` odd values,
`2^P · ∏_{i<q} (6i + 3) ≤ 3^q · y · ∏_{i<q} (6i + 4)`.

**Proof.** The exact product formula (`CycleOddProduct.prod_formula`) gives
`2^P · ∏_{odd} y_j · y_P = ∏_{odd} (3 y_j + 1) · y` with `y_P ≥ 1`. The `q` odd values are distinct
odd numbers, so the `i`-th smallest is at least `2i + 1`, and `(3a + 1)/a` decreases in `a`; this is
`prod_ladder`: `∏_{a ∈ A} (3a + 1) · ∏_{i<q} (2i + 1) ≤ ∏_{a ∈ A} a · ∏_{i<q} (6i + 4)`. Collatz is not
proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.OddWindowBound

open Finset CycleOddProduct

theorem step_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ shortcutStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [step_even h]
    omega
  · rw [step_odd h]
    omega

theorem iter_pos {y : ℕ} (hy : 1 ≤ y) : ∀ j, 1 ≤ shortcutStep^[j] y
  | 0 => hy
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact step_pos (iter_pos hy j)

/-- **Product ladder.** `n` distinct odd numbers `A`:
`∏_{a∈A} (3a+1) · ∏_{i<n} (2i+1) ≤ ∏_{a∈A} a · ∏_{i<n} (6i+4)`. -/
theorem prod_ladder : ∀ (n : ℕ) (A : Finset ℕ), A.card = n → (∀ a ∈ A, a % 2 = 1) →
    (∏ a ∈ A, (3 * a + 1)) * ∏ i ∈ range n, (2 * i + 1) ≤
      (∏ a ∈ A, a) * ∏ i ∈ range n, (6 * i + 4) := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    rw [card_eq_zero.mp hA]
    simp
  | succ n ih =>
    intro A hA hodd
    have hne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨M, hMdef⟩ : ∃ M, A.max' hne = M := ⟨_, rfl⟩
    have hMA : M ∈ A := by
      rw [← hMdef]
      exact A.max'_mem hne
    have hle : ∀ a ∈ A, a ≤ M := fun a ha => by
      rw [← hMdef]
      exact A.le_max' a ha
    have hcard : A.card ≤ M / 2 + 1 := by
      have := card_le_card_of_injOn (fun a => a / 2) (t := range (M / 2 + 1))
        (by
          intro a ha
          have ha' : a ∈ A := by simpa using ha
          have h2 := hle a ha'
          simp only [mem_range, coe_range, Set.mem_Iio, mem_coe]
          omega)
        (by
          intro a ha b hb hab
          have ha' : a ∈ A := by simpa using ha
          have hb' : b ∈ A := by simpa using hb
          have h1 := hodd a ha'
          have h2 := hodd b hb'
          have hab' : a / 2 = b / 2 := hab
          omega)
      simpa using this
    have hMbig : 2 * n + 1 ≤ M := by
      have := hodd M hMA
      omega
    have hrest := ih (A.erase M) (by rw [card_erase_of_mem hMA]; omega)
      (fun a ha => hodd a (mem_of_mem_erase ha))
    have e1 : (3 * M + 1) * ∏ a ∈ A.erase M, (3 * a + 1) = ∏ a ∈ A, (3 * a + 1) :=
      mul_prod_erase A (fun a => 3 * a + 1) hMA
    have e2 : M * ∏ a ∈ A.erase M, a = ∏ a ∈ A, a := mul_prod_erase A (fun a => a) hMA
    have hstep : (3 * M + 1) * (2 * n + 1) ≤ M * (6 * n + 4) := by nlinarith
    rw [← e1, ← e2, prod_range_succ, prod_range_succ]
    calc (3 * M + 1) * (∏ a ∈ A.erase M, (3 * a + 1)) *
          ((∏ i ∈ range n, (2 * i + 1)) * (2 * n + 1))
        = ((∏ a ∈ A.erase M, (3 * a + 1)) * ∏ i ∈ range n, (2 * i + 1)) *
          ((3 * M + 1) * (2 * n + 1)) := by ring
      _ ≤ ((∏ a ∈ A.erase M, a) * ∏ i ∈ range n, (6 * i + 4)) * (M * (6 * n + 4)) :=
          Nat.mul_le_mul hrest hstep
      _ = M * (∏ a ∈ A.erase M, a) * ((∏ i ∈ range n, (6 * i + 4)) * (6 * n + 4)) := by ring

/-- The bound from any set `A` of `q` odd numbers carrying the odd values of the window. -/
theorem window_bound_of_set {y P q : ℕ} (hy : 1 ≤ y) (A : Finset ℕ) (hcard : A.card = q)
    (hodd : ∀ a ∈ A, a % 2 = 1)
    (hO : ∏ j ∈ range P, oddOr1 (shortcutStep^[j] y) = ∏ a ∈ A, a)
    (hU : ∏ j ∈ range P, upOr1 (shortcutStep^[j] y) = ∏ a ∈ A, (3 * a + 1)) :
    2 ^ P * ∏ i ∈ range q, (6 * i + 3) ≤ 3 ^ q * y * ∏ i ∈ range q, (6 * i + 4) := by
  have hpf := prod_formula y P
  rw [hO, hU] at hpf
  have hyP := iter_pos hy P
  have hlad := prod_ladder q A hcard hodd
  have hApos : 0 < ∏ a ∈ A, a := prod_pos (fun a ha => by have := hodd a ha; omega)
  have h1 : 2 ^ P * (∏ a ∈ A, a) ≤ (∏ a ∈ A, (3 * a + 1)) * y := by
    calc 2 ^ P * (∏ a ∈ A, a) = 2 ^ P * (∏ a ∈ A, a) * 1 := by ring
      _ ≤ 2 ^ P * (∏ a ∈ A, a) * shortcutStep^[P] y := Nat.mul_le_mul_left _ hyP
      _ = (∏ a ∈ A, (3 * a + 1)) * y := hpf
  have h2 : (∏ a ∈ A, a) * (2 ^ P * ∏ i ∈ range q, (2 * i + 1)) ≤
      (∏ a ∈ A, a) * (y * ∏ i ∈ range q, (6 * i + 4)) := by
    calc (∏ a ∈ A, a) * (2 ^ P * ∏ i ∈ range q, (2 * i + 1))
        = (2 ^ P * ∏ a ∈ A, a) * ∏ i ∈ range q, (2 * i + 1) := by ring
      _ ≤ ((∏ a ∈ A, (3 * a + 1)) * y) * ∏ i ∈ range q, (2 * i + 1) :=
          Nat.mul_le_mul_right _ h1
      _ = y * ((∏ a ∈ A, (3 * a + 1)) * ∏ i ∈ range q, (2 * i + 1)) := by ring
      _ ≤ y * ((∏ a ∈ A, a) * ∏ i ∈ range q, (6 * i + 4)) := Nat.mul_le_mul_left _ hlad
      _ = (∏ a ∈ A, a) * (y * ∏ i ∈ range q, (6 * i + 4)) := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 hApos
  have e : ∏ i ∈ range q, (6 * i + 3) = 3 ^ q * ∏ i ∈ range q, (2 * i + 1) := by
    rw [show (3 : ℕ) ^ q = ∏ _i ∈ range q, 3 by rw [prod_const, card_range], ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => by ring)
  rw [e]
  calc 2 ^ P * (3 ^ q * ∏ i ∈ range q, (2 * i + 1))
      = 3 ^ q * (2 ^ P * ∏ i ∈ range q, (2 * i + 1)) := by ring
    _ ≤ 3 ^ q * (y * ∏ i ∈ range q, (6 * i + 4)) := Nat.mul_le_mul_left _ h3
    _ = 3 ^ q * y * ∏ i ∈ range q, (6 * i + 4) := by ring

/-- **Lemma W** (Dingus157, n-f9dbe0429e). For `y ≥ 1` and pairwise distinct `T^j y`, `j < P`,
with `q = ∑_{j<P} (T^j y mod 2)`: `2^P ∏_{i<q} (6i+3) ≤ 3^q · y · ∏_{i<q} (6i+4)`. -/
theorem window_bound {y P : ℕ} (hy : 1 ≤ y)
    (hinj : Set.InjOn (fun j => shortcutStep^[j] y) (Set.Iio P)) :
    2 ^ P * ∏ i ∈ range (∑ j ∈ range P, shortcutStep^[j] y % 2), (6 * i + 3) ≤
      3 ^ (∑ j ∈ range P, shortcutStep^[j] y % 2) * y *
        ∏ i ∈ range (∑ j ∈ range P, shortcutStep^[j] y % 2), (6 * i + 4) := by
  have hinjF : Set.InjOn (fun j => shortcutStep^[j] y)
      ↑((range P).filter (fun j => shortcutStep^[j] y % 2 = 1)) := by
    intro i hi j hj hij
    simp only [coe_filter, mem_coe, mem_range, mem_filter, Set.mem_setOf_eq] at hi hj
    exact hinj (Set.mem_Iio.mpr hi.1) (Set.mem_Iio.mpr hj.1) hij
  refine window_bound_of_set hy
    (((range P).filter (fun j => shortcutStep^[j] y % 2 = 1)).image (fun j => shortcutStep^[j] y))
    ?_ ?_ ?_ ?_
  · rw [card_image_of_injOn hinjF, card_filter]
    refine sum_congr rfl (fun i _ => ?_)
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] y) with h | h <;> simp [h]
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hj).2
  · calc ∏ j ∈ range P, oddOr1 (shortcutStep^[j] y)
        = ∏ j ∈ range P, (if shortcutStep^[j] y % 2 = 1 then shortcutStep^[j] y else 1) := rfl
      _ = ∏ j ∈ (range P).filter (fun j => shortcutStep^[j] y % 2 = 1), shortcutStep^[j] y :=
          (prod_filter _ _).symm
      _ = _ := (prod_image (f := fun a => a) hinjF).symm
  · calc ∏ j ∈ range P, upOr1 (shortcutStep^[j] y)
        = ∏ j ∈ range P, (if shortcutStep^[j] y % 2 = 1 then 3 * shortcutStep^[j] y + 1
            else 1) := rfl
      _ = ∏ j ∈ (range P).filter (fun j => shortcutStep^[j] y % 2 = 1),
            (3 * shortcutStep^[j] y + 1) := (prod_filter _ _).symm
      _ = _ := (prod_image (f := fun a => 3 * a + 1) hinjF).symm

end CollatzConjecture.OddWindowBound
