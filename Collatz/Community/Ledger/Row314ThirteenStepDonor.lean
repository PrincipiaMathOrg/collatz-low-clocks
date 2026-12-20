import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314ThirteenStepDonor

open Row314AffineWordReplay (sound)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)

abbrev donor (j : ℕ) := 9010 + 131072*j
abbrev image (j : ℕ) := 802 + 11664*j

theorem paths (j : ℕ) :
    Meets (donor j) (image j) ∧ Meets (9*donor j-1) (9*image j-1) := by
  constructor
  · exact ⟨17,4,(sound 17 9010 131072 452 6561 (by decide +kernel) j).trans
      (sound 4 802 11664 452 6561 (by decide +kernel) j).symm⟩
  · refine ⟨13,0,?_⟩
    rw [show 9*donor j-1 = 81089 + 1179648*j by dsimp [donor]; omega]
    rw [show 9*image j-1 = 7217 + 104976*j by dsimp [image]; omega]
    exact sound 13 81089 1179648 7217 104976 (by decide +kernel) j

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
theorem reissue (s j : ℕ) (price : stock (donor (9*j)) < 2^65*s)
    (contact : (Meets s (image (9*j)) ∧ Meets (9*s-1) (9*image (9*j)-1)) ∨
      (Meets s (9*image (9*j)-1) ∧ Meets (9*s-1) (image (9*j)))) :
    Witness s := by
  have pair := paths (9*j)
  refine ⟨donor (9*j), by dsimp [donor]; omega, by dsimp [donor]; omega, price, ?_⟩
  rcases contact with ⟨left,right⟩ | ⟨left,right⟩
  · exact Or.inl ⟨common left pair.1,common right pair.2⟩
  · exact Or.inr ⟨common left pair.2,common right pair.1⟩

#print axioms paths
#print axioms reissue
end CollatzConjecture.Row314ThirteenStepDonor
