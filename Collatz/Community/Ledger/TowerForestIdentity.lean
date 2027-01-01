import Mathlib

/- Tower forest identity + nested-class union core (lean-d,
lean-5839143e6af0; source thinking-h n-10e8292a5c paper).
Abstract core only: census counts are hypotheses, not decide.
(a) If a size function T satisfies T v = 1 + sum of T over
children, and the children of v have slacks exactly
{0, 1, ..., slack v - 1} each once (list perm of range), then
T v = 2 ^ slack v, by strong induction on slack v; hence a
forest total over roots is the sum of 2 ^ slack root.
(b) Nested-class core: if every class S i is contained in some
maximal class S j (j in M), then the union over all classes
equals the union over maximal classes; pairwise disjoint
maximal classes have union card = sum of cards.  The dyadic
instantiation (choice nodes, truncation to root minimal node,
maximal-leaf distinctness from lean-6bcbe9050281) is the
consumer identification, not claimed here.
NOT claimed: census counts, coverage density, S cover, Collatz. -/

namespace CollatzConjecture.TowerForest

theorem size_eq_two_pow_slack {α : Type*}
    (children : α → List α) (slack : α → ℕ) (T : α → ℕ)
    (hT : ∀ v, T v = 1 + ((children v).map T).sum)
    (hchild : ∀ v, ((children v).map slack).Perm
      (List.range (slack v))) :
    ∀ v, T v = 2 ^ slack v := by
  have key : ∀ n, ∀ v, slack v = n → T v = 2 ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      rw [hT v]
      have hpoint : (children v).map T
          = (children v).map (fun u => 2 ^ slack u) := by
        apply List.map_congr_left
        intro u hu
        have hlt : slack u < slack v := by
          have hmem : slack u ∈ (children v).map slack :=
            List.mem_map.mpr ⟨u, hu, rfl⟩
          have hmem2 := (hchild v).mem_iff.mp hmem
          exact List.mem_range.mp hmem2
        exact ih (slack u) (by rw [← hv]; exact hlt) u rfl
      have hperm2 : ((children v).map
            (fun u => 2 ^ slack u)).Perm
          ((List.range (slack v)).map (fun i => 2 ^ i)) := by
        have h := (hchild v).map (fun i => 2 ^ i)
        simpa [List.map_map, Function.comp_def] using h
      have hgeom : ∀ k, ((List.range k).map
          (fun i => 2 ^ i)).sum = 2 ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, ihk]
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            rw [pow_succ]; ring
          have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
          omega
      rw [hpoint, hperm2.sum_eq, hgeom, hv]
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      omega
  intro v
  exact key (slack v) v rfl

theorem forest_total {α : Type*}
    (children : α → List α) (slack : α → ℕ) (T : α → ℕ)
    (hT : ∀ v, T v = 1 + ((children v).map T).sum)
    (hchild : ∀ v, ((children v).map slack).Perm
      (List.range (slack v)))
    (roots : List α) :
    (roots.map T).sum
      = (roots.map (fun r => 2 ^ slack r)).sum := by
  congr 1
  apply List.map_congr_left
  intro r _
  exact size_eq_two_pow_slack children slack T hT hchild r

theorem biUnion_eq_biUnion_maximal {ι β : Type*} [Fintype ι] [DecidableEq β]
    (S : ι → Finset β) (M : Finset ι)
    (hnest : ∀ i, ∃ j ∈ M, S i ⊆ S j) :
    (Finset.univ.biUnion S) = M.biUnion S := by
  apply Finset.Subset.antisymm
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      at hx ⊢
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hjM, hsub⟩ := hnest i
    exact ⟨j, hjM, hsub hi⟩
  · intro x hx
    simp only [Finset.mem_biUnion] at hx ⊢
    obtain ⟨j, _, hj⟩ := hx
    exact ⟨j, Finset.mem_univ j, hj⟩

theorem card_biUnion_of_pairwise_disjoint {ι β : Type*} [DecidableEq β]
    (S : ι → Finset β) (M : Finset ι)
    (hdisj : (M : Set ι).Pairwise (Function.onFun Disjoint S)) :
    (M.biUnion S).card = ∑ j ∈ M, (S j).card :=
  Finset.card_biUnion hdisj

end CollatzConjecture.TowerForest
