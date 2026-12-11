import Collatz.Community.Ledger.Row224HeightThreeDAG

namespace CollatzConjecture.Row224DAGPages

open Row224HeightThreeDAG

/-- Keep the shape and fee used by later references, discarding the checked edges. -/
def shadow (n : Node) : Node := {n with edges := []}

/-- A checked page extends a paid prefix by its compact node summaries. -/
theorem advance {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {prior : Array Node} {actual summary : List Node}
    (ok : checks prior actual = true) (same : actual.map shadow = summary)
    (paid : PaidPrefix P prior) : PaidPrefix P (prior ++ summary.toArray) := by
  subst summary
  have checked := checks_sound inv ok paid
  intro i n hit
  by_cases before : i < prior.size
  · exact paid i n (by simpa only [Array.getElem?_append_left before] using hit)
  · have after : prior.size ≤ i := Nat.le_of_not_gt before
    rw [Array.getElem?_append_right after, List.getElem?_toArray, List.getElem?_map] at hit
    cases origin : actual[i - prior.size]? with
    | none => simp [origin] at hit
    | some a =>
      have eq : shadow a = n := Option.some.inj (by simpa only [origin, Option.map_some] using hit)
      rw [← eq]
      change a.Paid P
      exact checked i a (by
        rw [Array.getElem?_append_right after, List.getElem?_toArray, origin])

#print axioms advance
end CollatzConjecture.Row224DAGPages
