import Collatz.Community.Ledger.ThreeLogAncestors

/-! # A Fibonacci bound for the inverse levels of the shortcut map

A node `y` of the inverse tree has the even parent `2 * y` and at most one odd
parent `q`, with `3 * q + 1 = 2 * y`, which forces `y % 3 = 2`. The even parent
of a node with `y % 3 = 2` has residue `1` and therefore a single parent. Hence
the level sizes satisfy `a (s + 2) ≤ a (s + 1) + a s`, so `a s ≤ fib (s + 2)`,
improving the binary bound `2 ^ s`.
-/

namespace CollatzConjecture.BinaryShortcutAncestors

open Function

/-- A shortcut parent of `y` is `2 * y` or the odd solution of `3 * q + 1 = 2 * y`. -/
theorem parent_cases {y q : ℕ} (hq : shortcutStep q = y) :
    q = 2 * y ∨ 3 * q + 1 = 2 * y := by
  by_cases he : Even q
  · left
    have hdiv : q / 2 = y := by simpa only [shortcutStep, ite_eq_left he] using hq
    have hmod := Nat.even_iff.mp he
    omega
  · right
    have hdiv : (3 * q + 1) / 2 = y := by
      simpa only [shortcutStep, ite_eq_right he] using hq
    rw [Nat.even_iff] at he
    omega

/-- A node whose residue modulo three is not two has at most one parent. -/
theorem parents_card_le_one_of_mod {y : ℕ} (h : y % 3 ≠ 2) : (parents y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rcases parent_cases (mem_parents.mp ha) with ha' | ha'
  · rcases parent_cases (mem_parents.mp hb) with hb' | hb'
    · rw [ha', hb']
    · omega
  · omega

/-- One level up, the count grows by at most the number of nodes of residue two. -/
theorem level_succ_card_le (z s : ℕ) :
    (level z (s + 1)).card ≤
      (level z s).card + ((level z s).filter (fun y => y % 3 = 2)).card := by
  have hsum : ∑ y ∈ level z s, (parents y).card ≤
      ∑ y ∈ level z s, (1 + if y % 3 = 2 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : y % 3 = 2
    · rw [ite_eq_left hy]
      exact parents_card_le y
    · rw [ite_eq_right hy]
      exact parents_card_le_one_of_mod hy
  have hbi : (level z (s + 1)).card ≤ ∑ y ∈ level z s, (parents y).card :=
    Finset.card_biUnion_le
  have heq : ∑ y ∈ level z s, (1 + if y % 3 = 2 then 1 else 0) =
      (level z s).card + ((level z s).filter (fun y => y % 3 = 2)).card := by
    rw [Finset.sum_add_distrib, Finset.card_filter]
    simp
  omega

/-- The nodes of residue two at one level inject into the previous level. -/
theorem level_succ_mod_card_le (z s : ℕ) :
    ((level z (s + 1)).filter (fun y => y % 3 = 2)).card ≤ (level z s).card := by
  apply Finset.card_le_card_of_injOn shortcutStep
  · intro q hq
    have hq1 := (Finset.mem_filter.mp hq).1
    have h := mem_level.mp hq1
    rw [iterate_succ_apply] at h
    exact mem_level.mpr h
  · intro q1 hq1 q2 hq2 heq
    have hm1 := (Finset.mem_filter.mp hq1).2
    have hm2 := (Finset.mem_filter.mp hq2).2
    rcases parent_cases (rfl : shortcutStep q1 = shortcutStep q1) with h1 | h1 <;>
      rcases parent_cases heq.symm with h2 | h2 <;> omega

private theorem fib_three : Nat.fib 3 = 2 := by decide

/-- **Fibonacci bound.** The `s`-th inverse level of the shortcut map has at
most `fib (s + 2)` elements. -/
theorem level_card_le_fib (z s : ℕ) : (level z s).card ≤ Nat.fib (s + 2) := by
  have key : ∀ s, (level z s).card ≤ Nat.fib (s + 2) ∧
      (level z (s + 1)).card ≤ Nat.fib (s + 3) := by
    intro s
    induction s with
    | zero =>
      constructor
      · simp [level]
      · have h : (level z 1).card ≤ 2 := by simpa using level_card_le z 1
        show (level z 1).card ≤ Nat.fib 3
        rw [fib_three]
        exact h
    | succ s ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := level_succ_card_le z (s + 1)
      have h2 := level_succ_mod_card_le z s
      have hfib : Nat.fib (s + 1 + 3) = Nat.fib (s + 2) + Nat.fib (s + 3) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := s + 2)
      have i1 := ih.1
      have i2 := ih.2
      omega
  exact (key s).1

private theorem sum_fib_add_two (H : ℕ) :
    (∑ s ∈ Finset.range (H + 1), Nat.fib (s + 2)) + 2 = Nat.fib (H + 4) := by
  induction H with
  | zero =>
    rw [Finset.sum_range_one]
    decide
  | succ H ih =>
    rw [Finset.sum_range_succ]
    have hfib : Nat.fib (H + 1 + 4) = Nat.fib (H + 1 + 2) + Nat.fib (H + 4) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := H + 3)
    omega

/-- The inverse ball of radius `H` has at most `fib (H + 4)` positive elements. -/
theorem ancestorBall_card_le_fib (z H : ℕ) : (ancestorBall z H).card ≤ Nat.fib (H + 4) := by
  have h1 : (ancestorBall z H).card ≤ ((Finset.range (H + 1)).biUnion (level z)).card :=
    Finset.card_filter_le _ _
  have h2 : ((Finset.range (H + 1)).biUnion (level z)).card ≤
      ∑ s ∈ Finset.range (H + 1), (level z s).card := Finset.card_biUnion_le
  have h3 : ∑ s ∈ Finset.range (H + 1), (level z s).card ≤
      ∑ s ∈ Finset.range (H + 1), Nat.fib (s + 2) :=
    Finset.sum_le_sum (fun s _ => level_card_le_fib z s)
  have h4 := sum_fib_add_two H
  omega

/-- Fibonacci numbers grow at most like `(13/8)^n`. -/
theorem pow_mul_fib_succ_le (n : ℕ) : 8 ^ n * Nat.fib (n + 1) ≤ 13 ^ n := by
  have key : ∀ n, 8 ^ n * Nat.fib (n + 1) ≤ 13 ^ n ∧
      8 ^ (n + 1) * Nat.fib (n + 2) ≤ 13 ^ (n + 1) := by
    intro n
    induction n with
    | zero => constructor <;> norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hf : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 1)
      have h8 : 8 ^ (n + 1 + 1) = 64 * 8 ^ n := by ring
      have h13 : 13 ^ (n + 1 + 1) = 169 * 13 ^ n := by ring
      have a1 := ih.1
      have a2 : 8 * 8 ^ n * Nat.fib (n + 2) ≤ 13 * 13 ^ n := by
        have := ih.2
        rwa [show 8 ^ (n + 1) = 8 * 8 ^ n by ring, show 13 ^ (n + 1) = 13 * 13 ^ n by ring]
          at this
      rw [hf, h8, h13]
      nlinarith [a1, a2, Nat.zero_le (13 ^ n)]
  exact (key n).1

/-- **Power form.** The `s`-th inverse level has at most `(13/8)^(s+1)` elements. -/
theorem pow_mul_level_card_le (z s : ℕ) : 8 ^ (s + 1) * (level z s).card ≤ 13 ^ (s + 1) :=
  (Nat.mul_le_mul_left _ (level_card_le_fib z s)).trans (pow_mul_fib_succ_le (s + 1))

end CollatzConjecture.BinaryShortcutAncestors
