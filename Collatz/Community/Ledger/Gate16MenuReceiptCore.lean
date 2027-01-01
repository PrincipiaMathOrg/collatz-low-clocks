import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.Gate16MenuReceiptCore

/- Abstract Gate16 menu receipt skeleton for lean-067b27e974f0
(Gate16 targeted 85% menu receipt formalisation skeleton).

Exact arithmetic verified independently (Python Fractions):
2163469/2545257 = 0.8500002160... > 85/100, while the current
menu win 2048401/2545257 = 0.8047914218... < 85/100; the gap
to the 85% threshold numerator is 2163469 - 2048401 = 115068.
Proved here: (1) those threshold comparisons; (2) disjoint
receipt classes have additive mass (cardinality of the union
is the sum of cardinalities); (3) if receipt masses sum to
at least the threshold numerator over the menu denominator,
the win fraction is at least 85%; (4) receipt-graph
reachability composes transitively.
NOT proved here / missing manifest data: the concrete B5000
menu edge list, nres1-top4000 targeted receipts, per-receipt
FloorTable.interior/direct Ticket instances from fd68
Low/Align/caps, and identification with depth-25 odd Shield
classes. Collatz is not proved. -/

theorem threshold_exceeds_85 :
    (85 : ℚ) / 100 ≤ 2163469 / 2545257 := by norm_num

theorem current_menu_below_85 :
    (2048401 : ℚ) / 2545257 < 85 / 100 := by norm_num

theorem threshold_gap : 2163469 - 2048401 = 115068 := by norm_num

theorem receipt_mass_additive {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (classes : ι → Finset α)
    (hdisj : (s : Set ι).PairwiseDisjoint classes) :
    (s.biUnion classes).card = ∑ i ∈ s, (classes i).card :=
  Finset.card_biUnion hdisj

theorem win_fraction_ge_85 {mass : ℕ}
    (h : 2163469 ≤ mass) :
    (85 : ℚ) / 100 ≤ mass / 2545257 := by
  have h' : (2163469 : ℚ) ≤ mass := by exact_mod_cast h
  have hpos : (0 : ℚ) < 2545257 := by norm_num
  calc (85 : ℚ) / 100 ≤ 2163469 / 2545257 := threshold_exceeds_85
    _ ≤ mass / 2545257 := by
        apply div_le_div_of_nonneg_right h' (le_of_lt hpos)

theorem receipt_reach_trans {α : Type*} {edge : α → α → Prop}
    {a b c : α} (hab : Relation.ReflTransGen edge a b)
    (hbc : Relation.ReflTransGen edge b c) :
    Relation.ReflTransGen edge a c :=
  Relation.ReflTransGen.trans hab hbc

end CollatzConjecture.Gate16MenuReceiptCore
