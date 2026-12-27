import Mathlib

/-!
# Obstruction domination and disjoint packing (abstract set core)

Source: findings note n-f7bd6cb87d, Theorems 1–2.

For a finite type `E` and finite families `F G` of finite subsets of `E`:

* `domination_iff`: every set `S` meeting all members of `F` also meets all members of `G`
  iff every `C ∈ G` contains some `C' ∈ F`. In the reverse direction the counter-pool is
  `S = univ \ C`.
* `obstruction`: if some `C ∈ G` contains no member of `F`, then `univ \ C` hits every
  member of `F` and misses `C` (it names the obstruction).
* `packing_bound`: if `C₁, …, C_m` are pairwise disjoint and `S` meets each, then `m ≤ |S|`.

This is the abstract core for deciding when finite signed tests certify complete synchronous
coverage (ray 29). It discharges neither row-314 callback.
-/

namespace CollatzConjecture.ObstructionDomination

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Hitting: `S` meets every member of `F`. -/
def Hits (S : Finset E) (F : Finset (Finset E)) : Prop := ∀ C ∈ F, (S ∩ C).Nonempty

/-- If `C` contains no member of `F`, its complement hits `F` and misses `C`. -/
theorem obstruction {F : Finset (Finset E)} {C : Finset E} (h : ∀ C' ∈ F, ¬C' ⊆ C) :
    Hits (Finset.univ \ C) F ∧ ¬((Finset.univ \ C) ∩ C).Nonempty := by
  refine ⟨fun C' hC' => ?_, ?_⟩
  · obtain ⟨x, hx, hxC⟩ := Finset.not_subset.mp (h C' hC')
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩, hx⟩⟩
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_sdiff] at hx
    exact hx.1.2 hx.2

theorem domination_iff (F G : Finset (Finset E)) :
    (∀ S : Finset E, Hits S F → Hits S G) ↔ ∀ C ∈ G, ∃ C' ∈ F, C' ⊆ C := by
  constructor
  · intro h C hC
    by_contra hno
    push_neg at hno
    obtain ⟨hit, miss⟩ := obstruction (C := C) (F := F) hno
    exact miss (h _ hit C hC)
  · rintro h S hS C hC
    obtain ⟨C', hC', sub⟩ := h C hC
    obtain ⟨x, hx⟩ := hS C' hC'
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, sub hx.2⟩⟩

/-- Disjoint packing: `m` pairwise disjoint sets all met by `S` force `m ≤ |S|`. -/
theorem packing_bound {m : ℕ} (C : Fin m → Finset E) (disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (S : Finset E) (hit : ∀ i, (S ∩ C i).Nonempty) : m ≤ S.card := by
  classical
  choose f hf using hit
  have mem : ∀ i, f i ∈ S ∧ f i ∈ C i := fun i => Finset.mem_inter.mp (hf i)
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have := Finset.disjoint_left.mp (disj i j ne) (mem i).2
    exact this (e ▸ (mem j).2)
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ S.card := Finset.card_le_card (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact (mem i).1)

/-- Packing form with an indexed finite family of disjoint obstructions. -/
theorem packing_bound_finset {ι : Type*} (I : Finset ι) (C : ι → Finset E)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (S : Finset E) (hit : ∀ i ∈ I, (S ∩ C i).Nonempty) : I.card ≤ S.card := by
  classical
  have pick : ∀ i ∈ I, ∃ x, x ∈ S ∧ x ∈ C i := fun i hi => by
    obtain ⟨x, hx⟩ := hit i hi
    exact ⟨x, Finset.mem_inter.mp hx⟩
  rcases I.eq_empty_or_nonempty with hI | ⟨i0, hi0⟩
  · simp [hI]
  obtain ⟨x0, -⟩ := pick i0 hi0
  haveI : Nonempty E := ⟨x0⟩
  choose! f hf using pick
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    exact (hf i hi).1
  · intro i hi j hj e
    by_contra ne
    exact Finset.disjoint_left.mp (disj i hi j hj ne) (hf i hi).2 (e ▸ (hf j hj).2)

#print axioms domination_iff
#print axioms obstruction
#print axioms packing_bound
#print axioms packing_bound_finset

end CollatzConjecture.ObstructionDomination
