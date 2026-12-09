import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

/-! # Counting adjacent choices in a capped shortcut word -/

namespace CollatzConjecture

/-- Enumerate the lift words of one eligible run by their first bit.
A true edge forbids the transition from false to true, and a false edge
forbids the transition from true to false. -/
def shortcutUpperLiftWords : List Bool → List (List Bool) × List (List Bool)
  | [] => ([[false]], [[true]])
  | true :: rest =>
      let prior := shortcutUpperLiftWords rest
      (prior.1.map (false :: ·), (prior.1 ++ prior.2).map (true :: ·))
  | false :: rest =>
      let prior := shortcutUpperLiftWords rest
      ((prior.1 ++ prior.2).map (false :: ·), prior.2.map (true :: ·))

private theorem shortcutUpperLiftWords_fib_pair (edges : List Bool) :
    let p := shortcutUpperLiftWords edges
    (p.1.length ≤ Nat.fib (edges.length + 1) ∨ p.2.length ≤ Nat.fib (edges.length + 1)) ∧
      p.1.length ≤ Nat.fib (edges.length + 2) ∧ p.2.length ≤ Nat.fib (edges.length + 2) := by
  induction edges with
  | nil => decide
  | cons b rest ih =>
    let p := shortcutUpperLiftWords rest
    obtain ⟨hmin, ha, hb⟩ := ih
    have hsum : p.1.length + p.2.length ≤ Nat.fib (rest.length + 3) := by
      rw [show rest.length + 3 = (rest.length + 1) + 2 by omega, Nat.fib_add_two]
      rcases hmin with hmin | hmin
      · exact Nat.add_le_add hmin hb
      · exact (Nat.add_comm _ _).le.trans (Nat.add_le_add hmin ha)
    cases b
    · change
        (((p.1 ++ p.2).map (false :: ·)).length ≤ Nat.fib (rest.length + 2) ∨
         (p.2.map (true :: ·)).length ≤ Nat.fib (rest.length + 2)) ∧
        ((p.1 ++ p.2).map (false :: ·)).length ≤ Nat.fib (rest.length + 3) ∧
        (p.2.map (true :: ·)).length ≤ Nat.fib (rest.length + 3)
      simp only [List.length_map, List.length_append]
      exact ⟨Or.inr hb, hsum, hb.trans Nat.fib_le_fib_succ⟩
    · change
        ((p.1.map (false :: ·)).length ≤ Nat.fib (rest.length + 2) ∨
         ((p.1 ++ p.2).map (true :: ·)).length ≤ Nat.fib (rest.length + 2)) ∧
        (p.1.map (false :: ·)).length ≤ Nat.fib (rest.length + 3) ∧
        ((p.1 ++ p.2).map (true :: ·)).length ≤ Nat.fib (rest.length + 3)
      simp only [List.length_map, List.length_append]
      exact ⟨Or.inl ha, ha.trans Nat.fib_le_fib_succ, hsum⟩

/-- With r eligible vertices and one forbidden directed transition on
each of the r - 1 edges, at most F_(r+2) words are enumerated. -/
theorem shortcutUpperLiftWords_length_le_fib (edges : List Bool) :
    let p := shortcutUpperLiftWords edges
    p.1.length + p.2.length ≤ Nat.fib (edges.length + 3) := by
  obtain ⟨hmin, ha, hb⟩ := shortcutUpperLiftWords_fib_pair edges
  rw [show edges.length + 3 = (edges.length + 1) + 2 by omega, Nat.fib_add_two]
  rcases hmin with hmin | hmin
  · exact Nat.add_le_add hmin hb
  · exact (Nat.add_comm _ _).le.trans (Nat.add_le_add hmin ha)

#print axioms shortcutUpperLiftWords_length_le_fib

end CollatzConjecture
