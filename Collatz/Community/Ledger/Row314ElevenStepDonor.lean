import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314ElevenStepDonor

open Row314AffineWordReplay (sound)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)

abbrev donor (j : ℕ) := 249650 + 524288*j
abbrev image (j : ℕ) := 9874 + 20736*j

theorem paths (j : ℕ) :
    Meets (donor j) (image j) ∧ Meets (9*donor j-1) (9*image j-1) := by
  constructor
  · exact ⟨19,8,(sound 19 249650 524288 3125 6561 (by decide +kernel) j).trans
      (sound 8 9874 20736 3125 6561 (by decide +kernel) j).symm⟩
  · refine ⟨19,8,?_⟩
    rw [show 9*donor j-1 = 2246849 + 4718592*j by dsimp [donor]; omega]
    rw [show 9*image j-1 = 88865 + 186624*j by dsimp [image]; omega]
    exact (sound 19 2246849 4718592 28118 59049 (by decide +kernel) j).trans
      (sound 8 88865 186624 28118 59049 (by decide +kernel) j).symm

private theorem common {a b c : ℕ} (ab : Meets a b) (cb : Meets c b) : Meets a c := by
  obtain ⟨i,j,h⟩ := ab
  obtain ⟨k,l,g⟩ := cb
  refine ⟨l+i,j+k,?_⟩
  calc
    shortcutStep^[l+i] a = shortcutStep^[l] (shortcutStep^[j] b) := by rw [Function.iterate_add_apply, h]
    _ = shortcutStep^[j] (shortcutStep^[l] b) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm l j]
    _ = shortcutStep^[j+k] c := by rw [Function.iterate_add_apply, g]

/-- The image may be used in either orientation at the original registered donor's price. -/
theorem reissue (s j : ℕ) (price : stock (donor (1+9*j)) < 2^65*s)
    (contact : (Meets s (image (1+9*j)) ∧ Meets (9*s-1) (9*image (1+9*j)-1)) ∨
      (Meets s (9*image (1+9*j)-1) ∧ Meets (9*s-1) (image (1+9*j)))) :
    Witness s := by
  have pair := paths (1+9*j)
  refine ⟨donor (1+9*j), by dsimp [donor]; omega, by dsimp [donor]; omega, price, ?_⟩
  rcases contact with ⟨left,right⟩ | ⟨left,right⟩
  · exact Or.inl ⟨common left pair.1,common right pair.2⟩
  · exact Or.inr ⟨common left pair.2,common right pair.1⟩

#print axioms paths
#print axioms reissue
end CollatzConjecture.Row314ElevenStepDonor
