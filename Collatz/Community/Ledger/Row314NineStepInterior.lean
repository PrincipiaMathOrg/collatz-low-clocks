import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314NineStepInterior
open Row314AffineWordReplay (sound)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000

abbrev donor (j : ℕ) := 93701016370+38654705664*j
abbrev image (j : ℕ) := 1647088178+679477248*j

theorem wallet (j : ℕ) : stock (donor j)=donor j := by
  apply stock_floor (by dsimp [donor];omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor];omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_17586,.b41472_17586Path,Row314JointInterior.b41472_17586[8]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (93701016370+38654705664*j)%38654705664=93701016370%38654705664
  omega

theorem paths (j : ℕ) :
    Meets (donor j) (image j) ∧ Meets (9*donor j-1) (9*image j-1) := by
  constructor
  · refine ⟨21,12,?_⟩
    exact (sound 21 93701016370 38654705664 293146310 120932352 (by decide +kernel) j).trans
      (sound 12 1647088178 679477248 293146310 120932352 (by decide +kernel) j).symm
  · refine ⟨21,12,?_⟩
    rw [show 9*donor j-1=843309147329+347892350976*j by dsimp [donor];omega,show 9*image j-1=14823793601+6115295232*j by dsimp [image];omega]
    exact (sound 21 843309147329 347892350976 2638316782 1088391168 (by decide +kernel) j).trans
      (sound 12 14823793601 6115295232 2638316782 1088391168 (by decide +kernel) j).symm

private theorem common {a b c : ℕ} (ab : Meets a b) (cb : Meets c b) : Meets a c := by
  obtain ⟨i,j,h⟩ := ab
  obtain ⟨k,l,g⟩ := cb
  refine ⟨l+i,j+k,?_⟩
  calc
    shortcutStep^[l+i] a = shortcutStep^[l] (shortcutStep^[j] b) := by rw [Function.iterate_add_apply, h]
    _ = shortcutStep^[j] (shortcutStep^[l] b) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm l j]
    _ = shortcutStep^[j+k] c := by rw [Function.iterate_add_apply, g]

/-- Supply the original price and both meetings using a positive unit donor at this gate. -/
theorem reissue (s j : ℕ) (price : donor j < 2^65*s)
    (contact : (Meets s (image j) ∧ Meets (9*s-1) (9*image j-1)) ∨
      (Meets s (9*image j-1) ∧ Meets (9*s-1) (image j))) : Witness s := by
  have pair := paths j
  refine ⟨donor j, by dsimp [donor]; omega, by dsimp [donor]; omega, by rwa [wallet], ?_⟩
  rcases contact with ⟨left,right⟩ | ⟨left,right⟩
  · exact Or.inl ⟨common left pair.1,common right pair.2⟩
  · exact Or.inr ⟨common left pair.2,common right pair.1⟩

#print axioms paths
#print axioms wallet
#print axioms reissue
end CollatzConjecture.Row314NineStepInterior
