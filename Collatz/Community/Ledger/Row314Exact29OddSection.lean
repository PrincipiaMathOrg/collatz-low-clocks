import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Exact29OddSection
open Row314RunOneSourceOriginalClient (Witness)
open Row314RunOneSourceOriginal (stock)
open Row314AffineWordReplay (sound)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

abbrev t (n : ℕ) := 407 + 2916*n
abbrev source (n : ℕ) := 52888921183833900850 + 378642962217034579968*n
abbrev donor (n : ℕ) := 24899860916466517692553185586 + 178263365657094759585473888256*n
abbrev sourceIndex (n : ℕ) := 40296 + 131072*t n
abbrev tubeIndex (n : ℕ) := 321148848 + 1162261467*sourceIndex n

/-- Splitting n modulo 3 gives the three original ternary parents of this odd section. -/
theorem parent_addresses (j : ℕ) :
    t (3*j)%2187=407 ∧ t (3*j+1)%2187=1136 ∧ t (3*j+2)%2187=1865 := by
  dsimp [t]
  omega

theorem wallet (n : ℕ) : stock (donor n)=donor n := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[5]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (24899860916466517692553185586+178263365657094759585473888256*n)%309237645312=908794612018%309237645312
  omega

theorem witness (n : ℕ) : Witness (source n) := by
  refine ⟨donor n, by dsimp [donor]; omega, by dsimp [donor]; omega, ?_, Or.inr ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [source,donor]; omega
  · refine ⟨43,94,?_⟩
    rw [show 9*donor n-1=224098748248198659232978670273+1604370290913852836269264994304*n by dsimp [donor]; omega]
    exact (sound 43 52888921183833900850 378642962217034579968 62895741860817407 450283905890997363 (by decide +kernel) n).trans
      (sound 94 224098748248198659232978670273 1604370290913852836269264994304 62895741860817407 450283905890997363 (by decide +kernel) n).symm
  · refine ⟨43,94,?_⟩
    rw [show 9*source n-1=476000290654505107649+3407786659953311219712*n by dsimp [source]; omega]
    exact (sound 43 476000290654505107649 3407786659953311219712 566061676747356554 4052555153018976267 (by decide +kernel) n).trans
      (sound 94 24899860916466517692553185586 178263365657094759585473888256 566061676747356554 4052555153018976267 (by decide +kernel) n).symm

theorem original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(14923+16384*tubeIndex n))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*tubeIndex n)) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex n) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex n := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex n=source n := by
    dsimp [sourceIndex,t,source]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness n)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _

#print axioms parent_addresses
#print axioms wallet
#print axioms witness
#print axioms original
end CollatzConjecture.Row314Exact29OddSection
