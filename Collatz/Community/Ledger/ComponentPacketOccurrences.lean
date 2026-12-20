import Collatz.Community.Ledger.ComponentPacketOccurrencesA
import Collatz.Community.Ledger.ComponentPacketOccurrencesB

/-! # The 41 rays omitted by the component-join words occur once each in the paper table

Part lean-4b2b3034f18b, findings n-4eecf7740a. `ComponentPacketSourceRule.remaining` is
`DirectedPrefixSourceRule.remaining` with the 41 omitted rays of the 32 component-join words
filtered out. Each omitted ray passes every earlier filter (price, forward, mixed, directed
prefix), and the rows erased by the catalog number exactly 41 in the original packed table
`paperRequests` (per-group kernel counts over
`TriplingPaperOccupancyCensus.original_numeric_rows`, in `ComponentPacketOccurrencesA/B`).
Hence the filter removes exactly 41 entries:
`ComponentPacketSourceRule.remaining.length + 41 = DirectedPrefixSourceRule.remaining.length`.
-/

namespace CollatzConjecture.ComponentPacketOccurrences

open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy
open TriplingPaperOccupancyCensus
open DirectedPrefixSourceRule (Cut omittedRays erased trimmed)

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
set_option Elab.async false

/-- The four filters applied before the component-join words. -/
def earlierAll (r : RequestRay) : Bool :=
  SourcePriceReduction.keep r && !(ForwardSourceReduction.forwardTest 30 r) &&
    !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r) &&
    !(erased DirectedPrefixSourceRule.catalog r)

theorem omitted_earlier :
    (ComponentPacketSourceRule.catalog.flatMap omittedRays).all earlierAll = true := by
  decide +kernel

theorem hit_mem {r : RequestRay} (h : erased ComponentPacketSourceRule.catalog r = true) :
    r ∈ ComponentPacketSourceRule.catalog.flatMap omittedRays := by
  obtain ⟨c, hc, hr⟩ := List.any_eq_true.mp h
  exact List.mem_flatMap.mpr ⟨c, hc, List.contains_iff_mem.mp hr⟩

theorem hit_earlier {r : RequestRay} (h : erased ComponentPacketSourceRule.catalog r = true) :
    ((SourcePriceReduction.keep r = true ∧ (!(ForwardSourceReduction.forwardTest 30 r)) = true) ∧
      (!(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r)) = true) ∧
      (!(erased DirectedPrefixSourceRule.catalog r)) = true := by
  have e := List.all_eq_true.mp omitted_earlier r (hit_mem h)
  simpa only [earlierAll, Bool.and_eq_true] using e

/-- Filtering by a condition implied by `p` does not change the `p`-count. -/
theorem countP_filter_of_imp {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).countP p = l.countP p
  | [] => rfl
  | x :: l => by
    have ih := countP_filter_of_imp p q h l
    cases hq : q x <;> cases hp : p x
    · simp only [List.filter_cons, List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hq, hp, ih]
    · exact absurd (h x hp) (by simp [hq])
    · simp only [List.filter_cons, List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hq, hp, ih]
    · simp only [List.filter_cons, List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hq, hp, ih]

/-- Trimming removes exactly the erased entries. -/
theorem trimmed_length (cs : List Cut) :
    ∀ l : List RequestRay, (trimmed cs l).length + l.countP (erased cs) = l.length
  | [] => rfl
  | x :: l => by
    have ih := trimmed_length cs l
    unfold DirectedPrefixSourceRule.trimmed at ih ⊢
    cases h : erased cs x
    · simp only [List.filter_cons, List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, h, Bool.not_false, List.length_cons]
      omega
    · simp only [List.filter_cons, List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, h, Bool.not_true, List.length_cons]
      omega

theorem count_flatten (f : PackedChunk → List RequestRay) (p : RequestRay → Bool) :
    ∀ xs : List (List PackedChunk),
      (xs.flatten.flatMap f).countP p = (xs.map (fun g => (g.flatMap f).countP p)).sum
  | [] => rfl
  | a :: xs => by
    rw [List.flatten_cons, List.flatMap_append, List.countP_append, count_flatten f p xs]
    simp only [List.map_cons, List.sum_cons]

/-- The catalog erases exactly 41 rows of the original table (each omitted ray once). -/
theorem paper_count41 : paperRequests.countP (erased ComponentPacketSourceRule.catalog) = 41 := by
  rw [original_numeric_rows, List.countP_append, count_flatten]
  rewrite [show verifiedPackedGroups = [numericGroup00, numericGroup01, numericGroup02, numericGroup03, numericGroup04, numericGroup05, numericGroup06, numericGroup07, numericGroup08, numericGroup09, numericGroup10, numericGroup11, numericGroup12, numericGroup13, numericGroup14, numericGroup15, numericGroup16, numericGroup17, numericGroup18] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    count_initial, count00, count01, count02, count03, count04, count05, count06, count07, count08, count09, count10, count11, count12, count13, count14, count15, count16, count17, count18]
  decide

/-- The erased rows all survive the four earlier filters, so `DirectedPrefixSourceRule.remaining`
still contains exactly 41 of them. -/
theorem directed_count41 :
    DirectedPrefixSourceRule.remaining.countP (erased ComponentPacketSourceRule.catalog) = 41 := by
  show ((MixedAffineSourceRule.remaining).filter
      (fun q => !(erased DirectedPrefixSourceRule.catalog q))).countP (erased ComponentPacketSourceRule.catalog) = 41
  rewrite [countP_filter_of_imp _ (fun q => !(erased DirectedPrefixSourceRule.catalog q))
      (fun x hx => (hit_earlier hx).2)]
  show (MixedAffineSourceRule.prior.filter
      (fun q => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog q))).countP (erased ComponentPacketSourceRule.catalog) = 41
  rewrite [countP_filter_of_imp _
      (fun q => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog q))
      (fun x hx => (hit_earlier hx).1.2)]
  show (SourcePriceReduction.retained.filter
      (fun q => !(ForwardSourceReduction.forwardTest 30 q))).countP (erased ComponentPacketSourceRule.catalog) = 41
  rewrite [countP_filter_of_imp _ (fun q => !(ForwardSourceReduction.forwardTest 30 q))
      (fun x hx => (hit_earlier hx).1.1.2)]
  show (paperRequests.filter SourcePriceReduction.keep).countP (erased ComponentPacketSourceRule.catalog) = 41
  rewrite [countP_filter_of_imp _ SourcePriceReduction.keep (fun x hx => (hit_earlier hx).1.1.1)]
  exact paper_count41

/-- **The component-join words remove exactly 41 entries** from the directed-prefix residual. -/
theorem remaining_length :
    ComponentPacketSourceRule.remaining.length + 41 = DirectedPrefixSourceRule.remaining.length := by
  -- Work at the level of lists so that no `Nat` defeq check ever evaluates a table length.
  have e : ComponentPacketSourceRule.remaining =
      trimmed ComponentPacketSourceRule.catalog DirectedPrefixSourceRule.remaining := rfl
  have h := trimmed_length ComponentPacketSourceRule.catalog DirectedPrefixSourceRule.remaining
  rewrite [directed_count41] at h
  rewrite [e]
  exact h

#print axioms paper_count41
#print axioms remaining_length

end CollatzConjecture.ComponentPacketOccurrences
