import Collatz.Reduction

/-!
# Cheap side versus expensive side on one count

`escCount x` counts the integers `1 ≤ n ≤ x` whose orbit never reaches `1`.
`treeCount a x` counts the integers `1 ≤ n ≤ x` whose orbit passes through `a`.

* Expensive side (an outside input, stated as a hypothesis `hKL`): for an escaping point
  `a` not divisible by 3, the backward tree of `a` is large, `x ^ p ≤ treeCount a x ^ q`
  for large `x` (Krasikov–Lagarias prove this for every `a` with `a % 3 ≠ 0`
  with `p / q = 21 / 25 = 0.84`).
* Cheap side (an open statement, stated as a hypothesis `hcheap`): escaping integers are rare,
  `escCount x ^ q < x ^ p` along an unbounded sequence of `x`.

Every point of the tree of an escaping point escapes, so the two bounds clash on the same count.
The theorem gives both open steps from the two hypotheses. Nothing here proves either hypothesis.
-/

namespace CollatzConjecture.CheapExpensiveTree

open Classical

/-- The orbit of `n` never reaches `1`. -/
def Escapes (n : ℕ) : Prop := ∀ m, collatzStep^[m] n ≠ 1

/-- Integers in `[1, x]` whose orbit never reaches `1`. -/
noncomputable def escCount (x : ℕ) : ℕ := ((Finset.Icc 1 x).filter Escapes).card

/-- Integers in `[1, x]` whose orbit passes through `a`. -/
noncomputable def treeCount (a x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun k => ∃ i, collatzStep^[i] k = a)).card

theorem exists_odd_iterate : ∀ n, 0 < n → ∃ m, ¬ Even (collatzStep^[m] n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases he : Even n
    · obtain ⟨r, hr⟩ := he
      have hstep : collatzStep n = r := by
        unfold collatzStep
        rw [if_pos ⟨r, hr⟩]
        omega
      obtain ⟨m, hm⟩ := ih r (by omega) (by omega)
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      exact hm
    · exact ⟨0, by simpa using he⟩

theorem reaches_one_of_trivial {a : ℕ} (h : a = 1 ∨ a = 2 ∨ a = 4) :
    ∃ m, collatzStep^[m] a = 1 := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, collatzStep_two⟩
  · refine ⟨2, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [collatzStep_four, collatzStep_two]

/-- Every point of the backward tree of an escaping point escapes. -/
theorem escapes_of_tree {a k i : ℕ} (ha : Escapes a) (hk : collatzStep^[i] k = a) :
    Escapes k := by
  intro j hj
  rcases Nat.lt_or_ge j i with hij | hij
  · have : a = collatzStep^[i - j] 1 := by
      rw [← hk, ← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    obtain ⟨m, hm⟩ := reaches_one_of_trivial (this ▸ iterate_one_mem (i - j))
    exact ha m hm
  · have : collatzStep^[j] k = collatzStep^[j - i] a := by
      rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hij]
    exact ha (j - i) (this ▸ hj)

theorem treeCount_le_escCount {a : ℕ} (ha : Escapes a) (x : ℕ) :
    treeCount a x ≤ escCount x := by
  unfold treeCount escCount
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  obtain ⟨hk1, i, hi⟩ := hk
  exact ⟨hk1, escapes_of_tree ha hi⟩

/-- An escaping positive integer has an escaping point `a > 0` with `a % 3 = 1` on its orbit. -/
theorem exists_escaping_unit {n : ℕ} (hn : 0 < n) (he : Escapes n) :
    ∃ a, 0 < a ∧ a % 3 ≠ 0 ∧ Escapes a := by
  obtain ⟨m, hm⟩ := exists_odd_iterate n hn
  set b := collatzStep^[m] n with hb
  have hstep : collatzStep b = 3 * b + 1 := by
    unfold collatzStep
    rw [if_neg hm]
  refine ⟨collatzStep b, by omega, by omega, ?_⟩
  intro j hj
  apply he (j + (m + 1))
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', ← hb]
  exact hj

/-- **Cheap versus expensive.** A large backward tree for every escaping unit (the
Krasikov–Lagarias-type input `hKL`) together with rarity of escaping integers along an unbounded
sequence (`hcheap`, open) gives the official statement. -/
theorem collatz_of_cheap_expensive (p q : ℕ)
    (hKL : ∀ a, 0 < a → a % 3 ≠ 0 → Escapes a →
      ∃ x₀, ∀ x, x₀ ≤ x → x ^ p ≤ treeCount a x ^ q)
    (hcheap : ∀ x₀, ∃ x, x₀ ≤ x ∧ escCount x ^ q < x ^ p) :
    ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 := by
  intro n hn
  by_contra hne
  have hne' : Escapes n := fun m hm => hne ⟨m, hm⟩
  obtain ⟨a, ha0, ha3, hae⟩ := exists_escaping_unit hn hne'
  obtain ⟨x₀, hx₀⟩ := hKL a ha0 ha3 hae
  obtain ⟨x, hx, hlt⟩ := hcheap x₀
  have h1 := hx₀ x hx
  have h2 : treeCount a x ^ q ≤ escCount x ^ q :=
    Nat.pow_le_pow_left (treeCount_le_escCount hae x) q
  omega

/-- Both open steps from the same two hypotheses. -/
theorem open_steps_of_cheap_expensive (p q : ℕ)
    (hKL : ∀ a, 0 < a → a % 3 ≠ 0 → Escapes a →
      ∃ x₀, ∀ x, x₀ ≤ x → x ^ p ≤ treeCount a x ^ q)
    (hcheap : ∀ x₀, ∃ x, x₀ ≤ x ∧ escCount x ^ q < x ^ p) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_collatz (collatz_of_cheap_expensive p q hKL hcheap)

end CollatzConjecture.CheapExpensiveTree
