import Collatz.Community.Ledger.SuffixSafeBandGate
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! The paper's source rule supplies the augmented wallet's finite reachability
at cutoff `196609*n`. This reachability uses literal sparse gate edges. -/

namespace CollatzConjecture.SuffixSafeWallet

open TriplingOneFamilySparseRequests
open BandGate (join allBelow_join)

private def reached (n x : Nat) : Prop :=
  0 < x → ∃ p : Walk n x, p.allBelow (cutoff n)

private theorem reached_column (n : Nat) (c : Column) (afford : c.price < cutoff n) :
    reached n c.input ↔ reached n c.output := by
  constructor
  · intro reach _
    obtain ⟨p, hp⟩ := reach c.input_pos
    refine ⟨join p (.cons (.forward c) (.nil _)), (allBelow_join _ _ _).mpr ?_⟩
    exact ⟨hp, afford, trivial⟩
  · intro reach _
    obtain ⟨p, hp⟩ := reach c.output_pos
    refine ⟨join p (.cons (.backward c) (.nil _)), (allBelow_join _ _ _).mpr ?_⟩
    exact ⟨hp, afford, trivial⟩

private theorem reached_step {n : Nat} (positive : 0 < n) (x : Nat) :
    reached n x ↔ reached n (shortcutStep x) := by
  by_cases hx : 0 < x
  · apply reached_column n (.ordinary x hx)
    exact Nat.mul_pos (by decide : 0 < 196609) positive
  · have zero : x = 0 := by omega
    subst x
    have h0 : shortcutStep 0 = 0 := by decide
    rw [h0]

/-- Each source `n > 1` reaches a smaller positive vertex with every
gate strictly below `196609*n`. -/
theorem smaller_walk (n : Nat) (hn : 1 < n) :
    ∃ y, 0 < y ∧ y < n ∧ ∃ p : Walk n y, p.allBelow (cutoff n) := by
  have inv := reached_step (n := n) (by omega)
  have descent : ∃ y, 0 < y ∧ y < n ∧ (reached n n ↔ reached n y) := by
    cases test : drops n (Nat.size n) n with
    | true => exact drops_sound inv n _ _ test
    | false =>
      apply OneFamilyPaperSourceRule.sourceRule_paperRequests (reached n) inv n hn
      intro r mem t src
      obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
      obtain ⟨pos, profile, price⟩ := hb t
      rw [src] at price
      have sparse : TriplingMersenneSupport.S (parent r t) :=
        sparse_of_request (fuel := Nat.size) mem stride profile (by simpa only [src] using test)
      exact reached_column n (.gate (parent r t) pos sparse) price
  obtain ⟨y, py, lt, labels⟩ := descent
  exact ⟨y, py, lt, labels.mp (fun _ => ⟨.nil n, trivial⟩) py⟩

/-- Unconditional augmented reachability at the literal per-source cutoff. -/
theorem reachability_of_paper : Reachability := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro positive
    by_cases hn : n = 1
    · subst n
      exact ⟨.nil 1, trivial⟩
    · obtain ⟨y, py, ylt, p, hp⟩ := smaller_walk n (by omega)
      obtain ⟨q, hq⟩ := ih y ylt py
      exact ⟨join p q, (allBelow_join _ _ _).mpr
        ⟨hp, q.allBelow_mono (Nat.mul_le_mul_left _ (Nat.le_of_lt ylt)) hq⟩⟩

#print axioms smaller_walk
#print axioms reachability_of_paper

end CollatzConjecture.SuffixSafeWallet
