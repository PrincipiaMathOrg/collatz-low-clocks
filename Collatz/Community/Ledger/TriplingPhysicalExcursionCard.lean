import Mathlib

/-! A finite counting lemma for all-clock inverse payments. The endpoint map
and each source's first-drop time can be arbitrary. The counting does not
need disjoint windows, injective orbit segments, or bounded return times. -/
namespace CollatzConjecture.TriplingPhysicalExcursionCard
open Finset

variable {S A I : Type*} [DecidableEq A]

/-- The last t positions preceding a source-specific terminal time, with
duplicates among targets automatically discarded. -/
def window (atTime : S → ℕ → A) (finish : S → ℕ) (t : ℕ) (z : S) : Finset A :=
  (Finset.Ico (finish z - t) (finish z)).image (atTime z)

theorem window_card (atTime : S → ℕ → A) (finish : S → ℕ) (t : ℕ) (z : S) :
    (window atTime finish t z).card ≤ t := by
  unfold window
  apply (Finset.card_image_le).trans
  rw [Nat.card_Ico]
  omega

theorem mem_window {atTime : S → ℕ → A} {finish : S → ℕ} {t m : ℕ} {z : S} {u : A}
    (hit : atTime z m=u) (before : m < finish z) (after : finish z ≤ m + t) :
    u ∈ window atTime finish t z := by
  exact Finset.mem_image.mpr ⟨m,Finset.mem_Ico.mpr ⟨by omega,before⟩,hit⟩

theorem exceptional_card (atTime : S → ℕ → A) (finish : S → ℕ) (t : ℕ)
    (slowSources : Finset S) (slowTargets targets : Finset A)
    (charge : ∀ u∈targets, u∈slowTargets ∨
      ∃ z∈slowSources, ∃ m, atTime z m=u ∧ m < finish z ∧ finish z ≤ m + t) :
    targets.card ≤ slowTargets.card + t*slowSources.card := by
  have cover : targets ⊆ slowTargets ∪ slowSources.biUnion (window atTime finish t) := by
    intro u mem
    rcases charge u mem with slow|⟨z,zSlow,m,hit,before,after⟩
    · exact Finset.mem_union_left _ slow
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,zSlow,mem_window hit before after⟩)
  have sumBound : (∑ z ∈ slowSources, (window atTime finish t z).card) ≤ t*slowSources.card := by
    calc
      _ ≤ ∑ _z ∈ slowSources, t := Finset.sum_le_sum (fun z _ => window_card atTime finish t z)
      _ = _ := by simp [Nat.mul_comm]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le.trans sumBound) _))

theorem same_slow_card (atTime : A → ℕ → A) (finish : A → ℕ) (t : ℕ)
    (slow targets : Finset A)
    (charge : ∀ u∈targets, u∈slow ∨
      ∃ z∈slow, ∃ m, atTime z m=u ∧ m < finish z ∧ finish z ≤ m + t) :
    targets.card ≤ (t+1)*slow.card := by
  simpa [Nat.add_mul,Nat.add_comm] using exceptional_card atTime finish t slow slow targets charge

/-- An injective observable converts a bound on distinct physical targets
to a bound on the original parameter indices. -/
theorem parameter_card (endpoint : I → A) (injective : Function.Injective endpoint)
    (atTime : A → ℕ → A) (finish : A → ℕ) (t : ℕ) (ranks : Finset I) (slow : Finset A)
    (charge : ∀ k∈ranks, endpoint k∈slow ∨
      ∃ z∈slow, ∃ m, atTime z m=endpoint k ∧ m < finish z ∧ finish z ≤ m + t) :
    ranks.card ≤ (t+1)*slow.card := by
  have result := same_slow_card atTime finish t slow (ranks.image endpoint) (by
    intro u mem
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
    exact charge k hk)
  simpa [Finset.card_image_of_injective _ injective] using result

#print axioms window_card
#print axioms exceptional_card
#print axioms same_slow_card
#print axioms parameter_card
end CollatzConjecture.TriplingPhysicalExcursionCard
