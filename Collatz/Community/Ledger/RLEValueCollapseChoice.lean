import Mathlib

namespace CollatzConjecture.RLEValueCollapseChoice

/-!
Abstract checker lemmas: run-length expansion / interval lookup,
value-collapse coarsening of runs, and choice optimality.
No census data and no persistence claim: these are the abstract
prerequisites for a compressed bin/value-map certificate.
-/

section RLE

variable {α : Type*}

/-- Run-length expansion of a list of `(value, count)` runs. -/
def expand (runs : List (α × ℕ)) : List α :=
  runs.flatMap fun p => List.replicate p.2 p.1

theorem length_expand (runs : List (α × ℕ)) :
    (expand runs).length = (runs.map Prod.snd).sum := by
  simp [expand, List.length_flatMap]

theorem mem_expand {runs : List (α × ℕ)} {x : α} :
    x ∈ expand runs ↔ ∃ p ∈ runs, p.1 = x ∧ 0 < p.2 := by
  simp only [expand, List.mem_flatMap, List.mem_replicate, ne_eq]
  constructor
  · rintro ⟨⟨a, n⟩, hp, hn, rfl⟩
    exact ⟨(x, n), hp, rfl, Nat.pos_of_ne_zero hn⟩
  · rintro ⟨⟨a, n⟩, hp, rfl, hn⟩
    exact ⟨(a, n), hp, by omega, rfl⟩

/-- Pairwise disjoint half-open intervals `[start, start + len)`. -/
def DisjointIntervals (I : List (ℕ × ℕ × α)) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
    a.2.1 + a.1 ≤ b.1 ∨ b.2.1 + b.1 ≤ a.1

/-- Interval lookup is well defined: two intervals covering the same
index in a pairwise-disjoint family carry the same value. -/
theorem interval_lookup_unique {I : List (ℕ × ℕ × α)} (hI : DisjointIntervals I)
    {a b : ℕ × ℕ × α} (ha : a ∈ I) (hb : b ∈ I) {i : ℕ}
    (hai : a.1 ≤ i ∧ i < a.1 + a.2.1) (hbi : b.1 ≤ i ∧ i < b.1 + b.2.1) :
    a.2.2 = b.2.2 := by
  by_contra hne
  have hab : a ≠ b := fun h => hne (by rw [h])
  rcases hI a ha b hb hab with h | h <;> omega

end RLE

section ValueCollapse

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Number of value changes after a previous value `prev`. -/
def changesFrom : Option α → List α → ℕ
  | _, [] => 0
  | prev, x :: t =>
      (match prev with
       | some p => if p = x then 0 else 1
       | none => 0) + changesFrom (some x) t

/-- Number of maximal constant runs (blocks) of a list. -/
def runs (l : List α) : ℕ :=
  match l with
  | [] => 0
  | _ :: _ => changesFrom none l + 1

theorem changesFrom_map_le (f : α → β) :
    ∀ (prev : Option α) (l : List α),
      changesFrom (prev.map f) (l.map f) ≤ changesFrom prev l := by
  intro prev l
  induction l generalizing prev with
  | nil => simp [changesFrom]
  | cons x t ih =>
      have h := ih (prev := some x)
      simp only [List.map_cons, changesFrom, Option.map_some] at h ⊢
      cases prev with
      | none => simpa using h
      | some p =>
          simp only [Option.map_some]
          by_cases hp : p = x
          · subst hp
            simp at h ⊢
            exact h
          · by_cases hfp : f p = f x <;> simp [hp, hfp] at h ⊢ <;> omega

/-- Value collapse coarsens: applying a value map `f` to every entry
cannot increase the number of runs / distinct blocks. -/
theorem runs_map_le (f : α → β) (l : List α) :
    runs (l.map f) ≤ runs l := by
  cases l with
  | nil => simp [runs]
  | cons x t =>
      have h := changesFrom_map_le f none (x :: t)
      simp only [List.map_cons, runs, Option.map_none] at h ⊢
      omega

/-- Distinct-value form of the same coarsening. -/
theorem card_image_le {s : Finset α} (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

end ValueCollapse

section Choice

variable {ι κ : Type*}

/-- A pointwise minimum-`d` choice is minimax optimal: any bound `B`
achieved by an arbitrary choice function is also achieved by it. -/
theorem min_choice_minimax {d : ι → κ → ℚ} {m c : ι → κ}
    (hm : ∀ i k, d i (m i) ≤ d i k) {B : ℚ}
    (hc : ∀ i, d i (c i) ≤ B) : ∀ i, d i (m i) ≤ B :=
  fun i => le_trans (hm i (c i)) (hc i)

/-- Pointwise form: minimum-`d` choice beats every other choice at
every index. -/
theorem min_choice_le {d : ι → κ → ℚ} {m c : ι → κ}
    (hm : ∀ i k, d i (m i) ≤ d i k) (i : ι) :
    d i (m i) ≤ d i (c i) :=
  hm i (c i)

/-- Toy counterexample: minimum-`c` among passing options need not be
minimum-`d`. Option `true` (A) has `c = 10`, `diff = -11`; option
`false` (B) has `c = 0`, `diff = 0`. Both pass (`diff ≤ 0`), the
minimum-`c` passing option is B, but A has strictly smaller diff. -/
theorem min_c_among_passing_need_not_min_d :
    ∃ c diff : Bool → ℚ,
      (∀ k, diff k ≤ 0) ∧
      c false < c true ∧
      diff true < diff false ∧
      c false = 0 ∧ c true = 10 ∧ diff false = 0 ∧ diff true = -11 := by
  refine ⟨fun k => if k then 10 else 0, fun k => if k then -11 else 0,
    ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  intro k
  cases k <;> norm_num

end Choice

end CollatzConjecture.RLEValueCollapseChoice
