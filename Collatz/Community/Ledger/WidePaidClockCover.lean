import Mathlib
import Collatz.Community.Ledger.WidePaidLateVisitors
import Collatz.Community.Ledger.WidePaidShortPhysical

/-! Combine the physical short count and late envelope count over the same complete progression. -/
namespace CollatzConjecture.WidePaidClockCover
open Finset Function WidePaidProgression WidePaidEnumeration WidePaidDiophantine
open WidePaidLateVisitors WidePaidLongCount WidePaidShortPhysical

noncomputable def remaining (m : ℕ) : Finset ℕ :=
  range (count m) \ (accepts m ∪ (triples (1000*m)).biUnion (visitors m))

/-- More than 98% of the indices avoid both the actual short paths and the long envelope. -/
theorem remaining_count (cz : CZRational23) : ∃ m₀ : ℕ, ∀ m ≥ m₀,
    98*count m < 100*(remaining m).card := by
  obtain ⟨m₀,late⟩ := envelope_count cz
  refine ⟨max m₀ 4,?_⟩
  intro m hm
  have short := short_count ((Nat.le_max_right ..).trans hm)
  have long := late m ((Nat.le_max_left ..).trans hm)
  have union := card_union_le (accepts m) ((triples (1000*m)).biUnion (visitors m))
  have diff := le_card_sdiff (accepts m ∪ (triples (1000*m)).biUnion (visitors m)) (range (count m))
  rw [card_range] at diff
  unfold remaining
  omega

/-- The last-affordable-point and endpoint-envelope conclusions contradict membership
in the remaining index set, at any clock through the original allowance. -/
theorem no_last {m t y j : ℕ} (hm : 33 ≤ m) (good : t ∈ remaining m) :
    let B := parent m (term m t)
    0 < y → y ≤ B/196609 → j ≤ B.log2+1 → shortcutStep^[j] y = 9*B-1 →
    2*(B/196609)+1 ≤ 3*y → (∀ i, 0 < i → i ≤ j → B/196609 < shortcutStep^[i] y) →
    (j ≤ y → (∀ i ≤ j, y ≤ shortcutStep^[i] y) →
      ∃ a ≤ j, 3^a*y ≤ 2^j*shortcutStep^[j] y ∧
        2^j*shortcutStep^[j] y ≤ 3^a*(y+j)) → False := by
  classical
  intro B yp cheap clock hit band high envelope
  obtain ⟨inside,outside⟩ := mem_sdiff.mp good
  have ht := mem_range.mp inside
  have paid : 196609*y ≤ B := by omega
  by_cases short : j ≤ 100*m
  · exact outside (mem_union_left _ (mem_filter.mpr ⟨inside,y,j,yp,paid,short,hit⟩))
  have safe (i : ℕ) (hi : i ≤ j) : y ≤ shortcutStep^[i] y := by
    rcases i with _ | i
    · rfl
    · exact cheap.trans (high (i+1) (by omega) hi).le
  obtain ⟨wlo,_,phase⟩ := (member_iff (by omega : 4 ≤ m)).mpr ⟨t,ht,rfl⟩
  have wp : 0 < term m t := (by unfold firstBound; positivity : 0 < firstBound m).trans_le wlo
  have source := WidePaidResidues.last_source_large (by omega : 1 ≤ m) wp phase band
  have limit := clock.trans (clock_bound (by omega : 4 ≤ m) ht)
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+11 ≤ 200*m by omega)
  rw [pow_add,show (2:ℕ)^11=2048 by decide] at exp
  have self : m < 2^m := Nat.lt_two_pow_self
  have geom := envelope (by omega) safe
  rw [hit] at geom
  exact outside (mem_union_right _ (mem_of_envelope hm ht yp (by omega) paid band clock safe geom))

/-- Transfer the bound to a predicate on physical parents once each remaining index qualifies. -/
theorem count_parents {m : ℕ} (hm : 1 ≤ m) (P : ℕ → Prop) [DecidablePred P]
    (selected : ∀ t ∈ remaining m, P (parent m (term m t)))
    (bound : 98*count m < 100*(remaining m).card) :
    let pop := (range (count m)).image (fun t => parent m (term m t))
    pop.card = count m ∧ 98*pop.card < 100*(pop.filter P).card := by
  classical
  intro pop
  let f (t : ℕ) := parent m (term m t)
  have inj : Function.Injective f := distinct_parents hm
  have size : pop.card = count m := (Finset.card_image_of_injective _ inj).trans (card_range _)
  have inside : (remaining m).image f ⊆ pop.filter P := by
    intro B hB
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hB
    exact mem_filter.mpr ⟨mem_image.mpr ⟨t,(mem_sdiff.mp ht).1,rfl⟩,selected t ht⟩
  have card := Finset.card_le_card inside
  rw [Finset.card_image_of_injective _ inj] at card
  exact ⟨size,size.symm ▸ bound.trans_le (Nat.mul_le_mul_left 100 card)⟩

/-- A qualifying parent exists beyond each bound whenever all remaining indices qualify. -/
theorem cofinal_of_remaining (cz : CZRational23) (P : ℕ → Prop) {cut : ℕ}
    (selected : ∀ m ≥ cut, ∀ t ∈ remaining m, P (parent m (term m t))) :
    ∀ M : ℕ, ∃ B > M, P B := by
  intro M
  obtain ⟨m₀,large⟩ := remaining_count cz
  let m := max (max 1 M) (max cut m₀)
  have bounds : 1 ≤ m ∧ M ≤ m ∧ cut ≤ m ∧ m₀ ≤ m := by dsimp [m]; omega
  have count_bound := large m bounds.2.2.2
  have positive : 0 < (remaining m).card := by omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp positive
  exact ⟨parent m (term m t), bounds.2.1.trans_lt (parent_gt_parameter bounds.1 t),selected m bounds.2.2.1 t ht⟩

#print axioms remaining_count
#print axioms no_last
#print axioms count_parents
#print axioms cofinal_of_remaining

end CollatzConjecture.WidePaidClockCover
