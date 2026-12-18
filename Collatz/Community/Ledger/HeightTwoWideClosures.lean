import Collatz.Community.Ledger.HeightTwoWideFrontier
import Collatz.Community.Ledger.HeightTwoWideStrict

namespace CollatzConjecture.HeightTwoWideClosures
open HeightTwoLiteralPrice (parent)
open HeightTwoWideFrontier (frontier)

set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

private def address (r : ℕ) : Bool := HeightTwoChainBook.accepts r ||
  HeightTwoWideBook.book.any (fun l => decide (l.seed = r ∧ l.period = 13122))

private theorem table : ∀ i : Fin 6, ([417, 975, 1209] : List ℕ).all
    (fun r => address (r + 2187 * i.val)) = true := by decide +kernel

/-- The three entire progressions include both old and newly purchased addresses. -/
theorem threeWhole (q : ℕ) (phase : q % 2187 ∈ ([417, 975, 1209] : List ℕ)) :
    frontier (parent q) = ∅ := by
  let i : Fin 6 := ⟨(q / 2187) % 6, Nat.mod_lt _ (by decide)⟩
  have split : q % 13122 = q % 2187 + 2187 * i.val := by dsimp [i]; omega
  have paid := List.all_eq_true.mp (table i) _ phase
  rw [← split] at paid
  rcases Bool.or_eq_true_iff.mp paid with left | right
  · have h := (HeightTwoChainBook.periodic q).symm.trans left
    simpa [HeightTwoChainFrontier.empty h] using HeightTwoWideFrontier.subset (parent q)
  · exact HeightTwoWideFrontier.empty (HeightTwoWideBook.acceptStrip right rfl)

/-- A former callback persists at arbitrarily large callers and is eliminated there. -/
theorem cofinalStrict (n : ℕ) : ∃ b ≥ n, ∃ w,
    w ∈ HeightTwoChainFrontier.frontier b ∧ frontier b = ∅ := by
  refine ⟨HeightTwoWideStrict.source n, HeightTwoWideStrict.cofinal n,
    HeightTwoWideStrict.witness n, HeightTwoWideStrict.witness_remains n, ?_⟩
  rw [HeightTwoWideStrict.parent_form]
  exact HeightTwoWideFrontier.empty
    (HeightTwoWideBook.accept340 _ (HeightTwoWideStrict.residues n).2.2.1)

#print axioms threeWhole
#print axioms cofinalStrict
end CollatzConjecture.HeightTwoWideClosures
