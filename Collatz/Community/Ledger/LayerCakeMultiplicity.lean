import Mathlib

/-!
Discrete layer-cake / tail / multiplicity core (part lean-e1fa1d7a7e4f).

Exact finite interface behind the AC <-> WR layer-cake step:
for a natural-valued weight `f` on a finite set, the total weight equals
the sum over levels `t` of the tail counts `#{x | t < f x}`. Hence a
uniform tail (anti-concentration) bound at every level bounds the total
weight, and a lower bound on total weight forces a high-multiplicity
point. The identification of any concrete AC/WR quantities with such an
`f` and tail bound is an explicit hypothesis, not proved here.
Conditional interface only.
-/

namespace CollatzConjecture.LayerCakeMultiplicity

open Finset

/-- Counting levels below `m` inside `range N` gives `m` when `m ≤ N`. -/
theorem card_filter_range_lt {m N : ℕ} (hm : m ≤ N) :
    ((Finset.range N).filter (fun t => t < m)).card = m := by
  have h : (Finset.range N).filter (fun t => t < m) = Finset.range m := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- Discrete layer-cake identity: total weight = sum of tail counts. -/
theorem sum_eq_sum_tail_card {α : Type*} (s : Finset α) (f : α → ℕ) (N : ℕ)
    (hf : ∀ x ∈ s, f x ≤ N) :
    ∑ x ∈ s, f x
      = ∑ t ∈ Finset.range N, (s.filter (fun x => t < f x)).card := by
  have h1 : ∀ x ∈ s,
      f x = ∑ t ∈ Finset.range N, (if t < f x then 1 else 0) := by
    intro x hx
    calc f x = ((Finset.range N).filter (fun t => t < f x)).card :=
          (card_filter_range_lt (hf x hx)).symm
      _ = ∑ t ∈ Finset.range N, (if t < f x then 1 else 0) :=
          Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.card_filter]

/-- Tail bound implies total-weight bound (layer-cake direction):
if every tail count is at most `B t`, the total weight is at most
the sum of the level bounds. -/
theorem sum_le_of_tail_le {α : Type*} (s : Finset α) (f : α → ℕ) (N : ℕ)
    (hf : ∀ x ∈ s, f x ≤ N) (B : ℕ → ℕ)
    (hB : ∀ t ∈ Finset.range N, (s.filter (fun x => t < f x)).card ≤ B t) :
    ∑ x ∈ s, f x ≤ ∑ t ∈ Finset.range N, B t := by
  rw [sum_eq_sum_tail_card s f N hf]
  exact Finset.sum_le_sum hB

/-- Converse direction at a single level (Markov form):
the tail count at level `t`, weighted by `t + 1`, is at most the
total weight. -/
theorem tail_card_mul_le_sum {α : Type*} (s : Finset α) (f : α → ℕ) (t : ℕ) :
    (t + 1) * (s.filter (fun x => t < f x)).card ≤ ∑ x ∈ s, f x := by
  calc (t + 1) * (s.filter (fun x => t < f x)).card
      = ∑ x ∈ s.filter (fun x => t < f x), (t + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ s.filter (fun x => t < f x), f x := by
        apply Finset.sum_le_sum
        intro x hx
        exact Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => Nat.zero_le _)

/-- Multiplicity: if the total weight reaches `M` per point on average,
some point has weight at least `M`. -/
theorem exists_ge_of_sum_ge {α : Type*} (s : Finset α) (f : α → ℕ) (M : ℕ)
    (hs : s.Nonempty) (h : M * s.card ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, M ≤ f x := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ x ∈ s, f x < ∑ _x ∈ s, M := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro x hx
    exact hcon x hx
  rw [Finset.sum_const, smul_eq_mul] at hlt
  have h2 : s.card * M ≤ ∑ x ∈ s, f x := by rwa [mul_comm] at h
  omega

/-- Multiplicity cap: if every point has weight below `M`, the total
weight is below `M` per point. -/
theorem sum_lt_of_forall_lt {α : Type*} (s : Finset α) (f : α → ℕ) (M : ℕ)
    (hs : s.Nonempty) (h : ∀ x ∈ s, f x < M) :
    ∑ x ∈ s, f x < M * s.card := by
  have hlt : ∑ x ∈ s, f x < ∑ _x ∈ s, M :=
    Finset.sum_lt_sum_of_nonempty hs (fun x hx => h x hx)
  rwa [Finset.sum_const, smul_eq_mul, mul_comm] at hlt

end CollatzConjecture.LayerCakeMultiplicity
