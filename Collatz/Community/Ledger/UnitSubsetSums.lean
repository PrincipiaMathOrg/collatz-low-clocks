import Mathlib

/-!
# Unit subset sums for finite local cycle residue prescriptions

The finite local-choice lemma used by cycle-gram-saturation.md.
No prime-modulus or distinct-weight hypothesis is needed.
-/

namespace CollatzConjecture.UnitSubsetSums

variable {q : ℕ}

/-- Sums of sublists, with the empty choice included. -/
def subsetSums : List (ZMod q) → Finset (ZMod q)
  | [] => {0}
  | a :: w => subsetSums w ∪ (subsetSums w).image (fun x => x + a)

@[simp] theorem zero_mem_subsetSums (w : List (ZMod q)) :
    0 ∈ subsetSums w := by
  induction w with
  | nil => simp [subsetSums]
  | cons a w ih => exact Finset.mem_union_left _ ih

theorem mem_subsetSums_iff (w : List (ZMod q)) (z : ZMod q) :
    z ∈ subsetSums w ↔ ∃ v : List (ZMod q), v.Sublist w ∧ v.sum = z := by
  induction w generalizing z with
  | nil => simp [subsetSums, eq_comm]
  | cons a w ih =>
      constructor
      · intro hz
        simp only [subsetSums, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with hz | ⟨x, hx, hxz⟩
        · obtain ⟨v, hv, hvz⟩ := (ih z).mp hz
          exact ⟨v, List.Sublist.cons a hv, hvz⟩
        · obtain ⟨v, hv, hvx⟩ := (ih x).mp hx
          refine ⟨a :: v, List.Sublist.cons_cons a hv, ?_⟩
          simpa [List.sum_cons, hvx, add_comm] using hxz
      · rintro ⟨v, hv, hvz⟩
        simp only [subsetSums, Finset.mem_union, Finset.mem_image]
        rcases List.sublist_cons_iff.mp hv with hv | ⟨u, rfl, hu⟩
        · exact Or.inl ((ih z).mpr ⟨v, hv, hvz⟩)
        · refine Or.inr ⟨u.sum, (ih u.sum).mpr ⟨u, hu, rfl⟩, ?_⟩
          simpa [List.sum_cons, add_comm] using hvz

section PositiveModulus

variable [NeZero q]

/-- A nonempty residue set closed under adding a unit is the whole ring. -/
theorem eq_univ_of_add_unit_closed (A : Finset (ZMod q))
    (hne : A.Nonempty) (a : ZMod q) (ha : IsUnit a)
    (hclosed : ∀ x ∈ A, x + a ∈ A) : A = Finset.univ := by
  rcases ha with ⟨u, rfl⟩
  obtain ⟨x, hx⟩ := hne
  have hi (n : ℕ) : x + (n : ZMod q) * (u : ZMod q) ∈ A := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
          using hclosed _ ih
  apply Finset.eq_univ_of_forall
  intro y
  have heq : x +
      ((((y - x) * (↑(u⁻¹) : ZMod q)).val : ℕ) : ZMod q) * (u : ZMod q) = y := by
    rw [ZMod.natCast_zmod_val]
    simp [mul_assoc]
  rw [← heq]
  exact hi _

/-- A unit translate adds a new point until a nonempty residue set is full. -/
theorem card_lt_union_add_unit (A : Finset (ZMod q))
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ)
    (a : ZMod q) (ha : IsUnit a) :
    A.card < (A ∪ A.image (fun x => x + a)).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro heq
  apply hproper
  apply eq_univ_of_add_unit_closed A hne a ha
  intro x hx
  rw [heq]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

/-- Each unit weight gains at least one residue until all q residues occur. -/
theorem card_subsetSums_lower (w : List (ZMod q))
    (hw : ∀ a ∈ w, IsUnit a) :
    min q (w.length + 1) ≤ (subsetSums w).card := by
  induction w with
  | nil => simp [subsetSums]
  | cons a w ih =>
      have ha : IsUnit a := hw a (List.mem_cons_self ..)
      have htail : ∀ b ∈ w, IsUnit b := fun b hb => hw b (List.mem_cons_of_mem a hb)
      have hprev := ih htail
      by_cases hfull : subsetSums w = Finset.univ
      · simp [subsetSums, hfull, ZMod.card]
      · have hlt := card_lt_union_add_unit (subsetSums w)
          ⟨0, zero_mem_subsetSums w⟩ hfull a ha
        have hcard : (subsetSums w).card < q := by
          have h := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hfull⟩)
          simpa [ZMod.card] using h
        simp only [subsetSums, List.length_cons]
        omega

/-- q-1 unit weights suffice to prescribe any residue, also for composite q. -/
theorem subsetSums_eq_univ (w : List (ZMod q))
    (hw : ∀ a ∈ w, IsUnit a) (hlen : q - 1 ≤ w.length) :
    subsetSums w = Finset.univ := by
  by_contra hproper
  have hcard : (subsetSums w).card < q := by
    have h := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hproper⟩)
    simpa [ZMod.card] using h
  have hlower := card_subsetSums_lower w hw
  have hq : 0 < q := NeZero.pos q
  omega

/-- The saturation conclusion comes with an actual sublist of the weights. -/
theorem exists_sublist_sum (w : List (ZMod q))
    (hw : ∀ a ∈ w, IsUnit a) (hlen : q - 1 ≤ w.length) (z : ZMod q) :
    ∃ v : List (ZMod q), v.Sublist w ∧ v.sum = z := by
  apply (mem_subsetSums_iff w z).mp
  rw [subsetSums_eq_univ w hw hlen]
  exact Finset.mem_univ z

/-- The numerator changes can be selected to reach any prescribed target. -/
theorem exists_sublist_sub_eq (w : List (ZMod q))
    (hw : ∀ a ∈ w, IsUnit a) (hlen : q - 1 ≤ w.length)
    (initial target : ZMod q) :
    ∃ v : List (ZMod q), v.Sublist w ∧ initial - v.sum = target := by
  obtain ⟨v, hv, hsum⟩ := exists_sublist_sum w hw hlen (initial - target)
  exact ⟨v, hv, by rw [hsum]; ring⟩

end PositiveModulus

end CollatzConjecture.UnitSubsetSums
