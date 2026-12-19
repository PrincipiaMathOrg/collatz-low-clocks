import Mathlib

/-!
# First-landing disjointification and density

Part `lean-28334bf7148f`: first-landing events are pairwise disjoint
and the density sum equals the union density, under explicit
hypotheses.

Finite model: events `A i ⊆ α` (finsets, so measurability is
automatic), indexed by `i : Fin n` in landing order.  The first-landing
event at `i` is `A i` minus all earlier events.  We prove pairwise
disjointness, that the union of first-landing events is the union of
the events, the exact card identity, and hence the density identity
for density measured against any positive normalisation `N`.

Interface only: no concrete Collatz landing events or densities are
estimated, and neither `noDivergentOrbit` nor `noNontrivialCycle` is
discharged.
-/

namespace FirstLandingDisjointificationW8

variable {α : Type*} [DecidableEq α] {n : ℕ} (A : Fin n → Finset α)

/-- First-landing event at `i`: in `A i` but in no earlier event. -/
def firstLanding (i : Fin n) : Finset α :=
  A i \ (Finset.univ.filter (fun j => j < i)).biUnion A

theorem mem_firstLanding {i : Fin n} {x : α} :
    x ∈ firstLanding A i ↔ x ∈ A i ∧ ∀ j : Fin n, j < i → x ∉ A j := by
  simp only [firstLanding, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]

/-- First-landing events are pairwise disjoint. -/
theorem firstLanding_pairwise_disjoint :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (firstLanding A) := by
  intro i _ j _ hij
  show Disjoint (firstLanding A i) (firstLanding A j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_firstLanding] at hxi hxj
  rcases lt_trichotomy i j with h | h | h
  · exact hxj.2 i h hxi.1
  · exact hij h
  · exact hxi.2 j h hxj.1

/-- The union of first-landing events is the union of the events. -/
theorem biUnion_firstLanding :
    Finset.univ.biUnion (firstLanding A) = Finset.univ.biUnion A := by
  apply Finset.Subset.antisymm
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, (mem_firstLanding A).mp hi |>.1⟩
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    -- take the least index whose event contains `x`
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun j => x ∈ A j)
    have hS : S.Nonempty := ⟨i, by simp [S, hi]⟩
    obtain ⟨m, hmS, hm⟩ := S.exists_min_image id hS
    refine ⟨m, ?_⟩
    rw [mem_firstLanding]
    have hmA : x ∈ A m := by
      have := hmS
      simp [S] at this
      exact this
    refine ⟨hmA, fun j hj hjA => ?_⟩
    have hjS : j ∈ S := by simp [S, hjA]
    have := hm j hjS
    simp only [id] at this
    exact absurd hj (not_lt.mpr this)

/-- Exact card identity: sum of first-landing cards = union card. -/
theorem sum_card_firstLanding :
    ∑ i, (firstLanding A i).card = (Finset.univ.biUnion A).card := by
  rw [← biUnion_firstLanding A,
    Finset.card_biUnion (firstLanding_pairwise_disjoint A)]

/-- Density identity: with density normalised by `N > 0`, the sum of
first-landing densities equals the union density. -/
theorem sum_density_firstLanding {N : ℕ} (_hN : 0 < N) :
    ∑ i, ((firstLanding A i).card : ℚ) / N =
      ((Finset.univ.biUnion A).card : ℚ) / N := by
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast sum_card_firstLanding A

end FirstLandingDisjointificationW8
